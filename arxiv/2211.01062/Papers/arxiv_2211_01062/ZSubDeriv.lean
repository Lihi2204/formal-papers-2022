module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Hu, Dieter van Melkebeek, Andrew
   Morgan, "Polynomial Identity Testing via Evaluation of Rational Functions", arXiv:2211.01062,
   https://arxiv.org/abs/2211.01062, DOI: https://doi.org/10.4086/toc.2024.v020a001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01062.Membership

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recursive Zero-Substitution / Partial-Derivative Hitting Framework

This module formalizes Claim 16 (`claim.zsub-deriv-power` in `s.test.tex`):

- `zeroSubDrop`: evaluates variable `iStar` at `0` and drops it from `Fin (m + 1)` to `Fin m`.
- `pderivDrop`: differentiates with respect to `iStar` and drops it from `Fin (m + 1)` to `Fin m`.
- `scaleVars`: rescales each variable `X i` by a scalar `s i`.
- `rfe_hits_of_zsub_deriv_family` (`claim.zsub-deriv-power`):
  any family of multilinear polynomials closed under nonzero variable rescaling that admits
  either a zero substitution or a partial derivative step decreasing `k` or `l` down to a
  base case hit by `RFE^0_0` is symbolically hit by `RFE^k_l`.
-/

public section

open scoped Polynomial BigOperators

namespace Papers.arxiv_2211_01062

open Finset MvPolynomial

private theorem finsupp_degree_eq_weight {σ : Type*} (m : σ →₀ ℕ) :
    m.degree = Finsupp.weight 1 m := by
  simp [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum]

private theorem finsupp_degree_add {σ : Type*} (m₁ m₂ : σ →₀ ℕ) :
    (m₁ + m₂).degree = m₁.degree + m₂.degree := by
  simp [finsupp_degree_eq_weight, map_add]

private theorem succAbove_injective {m : ℕ} (i : Fin (m + 1)) :
    Function.Injective i.succAbove :=
  fun _ _ h => i.succAboveEmb.injective h

private theorem homogeneousComponent_monomial {σ F : Type*} [CommSemiring F] (d : ℕ)
    (e : σ →₀ ℕ) (c : F) :
    MvPolynomial.homogeneousComponent d (monomial e c) =
      if e.degree = d then monomial e c else 0 := by
  classical
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_monomial]
  by_cases h1 : e.degree = d
  · rw [ite_eq_left h1, MvPolynomial.coeff_monomial]
    by_cases h2 : e = m
    · subst h2; rw [ite_eq_left h1, ite_eq_left rfl]
    · rw [ite_eq_right h2]; split_ifs <;> rfl
  · rw [ite_eq_right h1, mvCoeff_zero]
    by_cases h2 : e = m
    · subst h2; rw [ite_eq_right h1]
    · rw [ite_eq_right h2]; split_ifs <;> rfl

section ZSubDerivFramework

variable {F : Type*} [Field F]

/-- Evaluate variable `iStar` at `0` and drop it, mapping `F[x_0,…,x_m]` to `F[x_0,…,x_{m-1}]`. -/
@[expose] noncomputable def zeroSubDrop {m : ℕ} (iStar : Fin (m + 1)) :
    MvPolynomial (Fin (m + 1)) F →ₐ[F] MvPolynomial (Fin m) F :=
  MvPolynomial.aeval (Fin.insertNth iStar 0 X)

/-- Evaluation formula for `zeroSubDrop` as an algebra homomorphism. -/
theorem zeroSubDrop_apply {m : ℕ} (iStar : Fin (m + 1)) (p : MvPolynomial (Fin (m + 1)) F) :
    zeroSubDrop iStar p = MvPolynomial.aeval (Fin.insertNth iStar 0 X) p := rfl

/-- `zeroSubDrop iStar` sends the dropped variable `X iStar` to `0`. -/
@[simp]
theorem zeroSubDrop_X_same {m : ℕ} (iStar : Fin (m + 1)) :
    zeroSubDrop iStar (X iStar : MvPolynomial (Fin (m + 1)) F) = 0 := by
  simp [zeroSubDrop]

/-- `zeroSubDrop iStar` maps `X (iStar.succAbove j)` to `X j`. -/
@[simp]
theorem zeroSubDrop_X_succAbove {m : ℕ} (iStar : Fin (m + 1)) (j : Fin m) :
    zeroSubDrop iStar (X (iStar.succAbove j) : MvPolynomial (Fin (m + 1)) F) = X j := by
  simp [zeroSubDrop]

/-- Differentiate with respect to `iStar` and drop `iStar`, mapping `F[x_0,…,x_m]` to
`F[x_0,…,x_{m-1}]`. -/
@[expose] noncomputable def pderivDrop {m : ℕ} (iStar : Fin (m + 1)) :
    MvPolynomial (Fin (m + 1)) F →ₗ[F] MvPolynomial (Fin m) F :=
  (zeroSubDrop iStar).toLinearMap.comp (MvPolynomial.pderiv iStar).toLinearMap

/-- Evaluation formula for `pderivDrop`. -/
theorem pderivDrop_apply {m : ℕ} (iStar : Fin (m + 1)) (p : MvPolynomial (Fin (m + 1)) F) :
    pderivDrop iStar p = zeroSubDrop iStar (MvPolynomial.pderiv iStar p) := rfl

/-- Rescale each variable `X i` by a scalar `s i`. -/
@[expose] noncomputable def scaleVars {m : ℕ} (s : Fin m → F) :
    MvPolynomial (Fin m) F →ₐ[F] MvPolynomial (Fin m) F :=
  MvPolynomial.aeval (fun i => C (s i) * X i)

/-- Evaluation formula for `scaleVars` as an algebra homomorphism. -/
theorem scaleVars_apply {m : ℕ} (s : Fin m → F) (p : MvPolynomial (Fin m) F) :
    scaleVars s p = MvPolynomial.aeval (fun i => C (s i) * X i) p := rfl

private theorem disjoint_map_succAbove {m : ℕ} (iStar : Fin (m + 1)) {K L : Finset (Fin m)}
    (hKL : Disjoint K L) :
    Disjoint (K.map iStar.succAboveEmb) (L.map iStar.succAboveEmb) := by
  rw [Finset.disjoint_left]
  intro x hxK hxL
  obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_map.mp hxK
  obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_map.mp hxL
  exact Finset.disjoint_left.mp hKL hj₁ ((succAbove_injective iStar) heq ▸ hj₂)

private theorem patternCoeff_monomial {σ : Type*} [DecidableEq σ] (J : Finset σ)
    (d : DegreePattern J) (m₀ : σ →₀ ℕ) (c₀ : F) [Decidable (matchesPattern d m₀)] :
    patternCoeff d (monomial m₀ c₀) =
      if matchesPattern d m₀ then monomial (m₀.filter (· ∉ J)) c₀ else 0 := by
  classical
  ext m₁
  rw [coeff_patternCoeff]
  by_cases hm : matchesPattern d m₀
  · rw [ite_eq_left hm, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases hzero : ∀ j ∈ J, m₁ j = 0
    · rw [ite_eq_left hzero]
      have hiff : m₀.filter (· ∉ J) = m₁ ↔
          m₀ = m₁ + ∑ j : ↥J, Finsupp.single j.1 (d j) := by
        constructor
        · rintro rfl
          ext x
          rw [Finsupp.add_apply, Finsupp.filter_apply, finsupp_finset_sum_apply]
          by_cases hx : x ∈ J
          · rw [ite_eq_right (by simp [hx]), zero_add, Finset.sum_eq_single ⟨x, hx⟩]
            · simp [hm ⟨x, hx⟩]
            · intro j _ hj
              have hne : j.1 ≠ x := fun h => hj (Subtype.ext h)
              simp [hne]
            · intro hn; exact absurd (Finset.mem_univ _) hn
          · rw [ite_eq_left hx]
            have h0 : ∑ j : ↥J, (Finsupp.single j.1 (d j)) x = 0 :=
              Finset.sum_eq_zero fun j _ => by
                have hne : j.1 ≠ x := fun h => hx (h ▸ j.2)
                simp [hne]
            rw [h0, add_zero]
        · rintro rfl
          ext x
          rw [Finsupp.filter_apply, Finsupp.add_apply, finsupp_finset_sum_apply]
          by_cases hx : x ∈ J
          · simp [hx, hzero x hx]
          · rw [ite_eq_left hx]
            have h0 : ∑ j : ↥J, (Finsupp.single j.1 (d j)) x = 0 :=
              Finset.sum_eq_zero fun j _ => by
                have hne : j.1 ≠ x := fun h => hx (h ▸ j.2)
                simp [hne]
            rw [h0, add_zero]
      by_cases heq : m₀.filter (· ∉ J) = m₁
      · rw [ite_eq_left (hiff.mp heq), ite_eq_left heq]
      · rw [ite_eq_right (mt hiff.mpr heq), ite_eq_right heq]
    · rw [ite_eq_right hzero, ite_eq_right]
      rintro rfl
      exact hzero fun j hj => by simp [hj]
  · rw [ite_eq_right hm, mvCoeff_zero]
    split_ifs with hzero
    · rw [MvPolynomial.coeff_monomial, ite_eq_right]
      rintro rfl
      apply hm
      intro j
      rw [Finsupp.add_apply, hzero j.1 j.2, zero_add, finsupp_finset_sum_apply,
        Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        have hne : j'.1 ≠ j.1 := fun h => hj' (Subtype.ext h)
        simp [hne]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · rfl

private theorem zeroSubDrop_homog {m : ℕ} (iStar : Fin (m + 1)) (d : ℕ)
    (p : MvPolynomial (Fin (m + 1)) F) :
    MvPolynomial.homogeneousComponent d (zeroSubDrop iStar p) =
      zeroSubDrop iStar (MvPolynomial.homogeneousComponent d p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [homogeneousComponent_monomial, zeroSubDrop, aeval_monomial, algebraMap_eq]
    by_cases he : e iStar = 0
    · have hprod :
          (e.prod fun i k =>
            (Fin.insertNth (α := fun _ => MvPolynomial (Fin m) F) iStar 0 X i) ^ k) =
          monomial (e.comapDomain iStar.succAbove (succAbove_injective iStar).injOn)
            (1 : F) := by
        rw [Finsupp.prod, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
        symm
        refine Finset.prod_bij (fun j _ => iStar.succAbove j) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at hj
          exact Finsupp.mem_support_iff.mpr hj
        · intro _ _ _ _ h; exact succAbove_injective iStar h
        · intro i hi
          have hne : i ≠ iStar := fun h => (Finsupp.mem_support_iff.mp hi) (h ▸ he)
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
          refine ⟨j, ?_, rfl⟩
          rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
          exact Finsupp.mem_support_iff.mp hi
        · intro j _
          rw [Fin.insertNth_apply_succAbove, Finsupp.comapDomain_apply]
      have hdeg_eq : (e.comapDomain iStar.succAbove (succAbove_injective iStar).injOn).degree =
          e.degree := by
        rw [Finsupp.degree_apply, Finsupp.degree_apply]
        refine Finset.sum_bij (fun j _ => iStar.succAbove j) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at hj
          exact Finsupp.mem_support_iff.mpr hj
        · intro _ _ _ _ h; exact succAbove_injective iStar h
        · intro i hi
          have hne : i ≠ iStar := fun h => (Finsupp.mem_support_iff.mp hi) (h ▸ he)
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
          refine ⟨j, ?_, rfl⟩
          rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
          exact Finsupp.mem_support_iff.mp hi
        · intro j _; exact Finsupp.comapDomain_apply _ _ _ _
      rw [hprod, C_mul_monomial, mul_one, homogeneousComponent_monomial, hdeg_eq]
      split_ifs with h
      · rw [aeval_monomial, algebraMap_eq, hprod, C_mul_monomial, mul_one]
      · simp
    · have h0 :
          (e.prod fun i k =>
            (Fin.insertNth (α := fun _ => MvPolynomial (Fin m) F) iStar 0 X i) ^ k) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr he) ?_
        rw [Fin.insertNth_apply_same, zero_pow he]
      rw [h0, mul_zero, map_zero]
      split_ifs with h
      · rw [aeval_monomial, algebraMap_eq, h0, mul_zero]
      · simp
  | add p q hp hq => simp [map_add, hp, hq]

private theorem scaleVars_homog {m : ℕ} (s : Fin m → F) (d : ℕ) (p : MvPolynomial (Fin m) F) :
    MvPolynomial.homogeneousComponent d (scaleVars s p) =
      scaleVars s (MvPolynomial.homogeneousComponent d p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [homogeneousComponent_monomial, scaleVars, aeval_monomial, algebraMap_eq]
    have hprod : (e.prod fun i k => (C (s i) * X i : MvPolynomial (Fin m) F) ^ k) =
        monomial e (e.prod fun i k => s i ^ k) := by
      simp_rw [mul_pow, ← map_pow, Finsupp.prod, Finset.prod_mul_distrib, ← map_prod]
      rw [MvPolynomial.monomial_eq, Finsupp.prod]
    rw [hprod, C_mul_monomial, homogeneousComponent_monomial]
    split_ifs with h
    · rw [aeval_monomial, algebraMap_eq, hprod, C_mul_monomial]
    · simp
  | add p q hp hq => simp [map_add, hp, hq]

private theorem pderivDrop_homog {m : ℕ} (iStar : Fin (m + 1)) (d : ℕ)
    (p : MvPolynomial (Fin (m + 1)) F) :
    MvPolynomial.homogeneousComponent d (pderivDrop iStar p) =
      pderivDrop iStar (MvPolynomial.homogeneousComponent (d + 1) p) := by
  have hpderiv_hom : ∀ (q : MvPolynomial (Fin (m + 1)) F),
      MvPolynomial.homogeneousComponent d (MvPolynomial.pderiv iStar q) =
        MvPolynomial.pderiv iStar (MvPolynomial.homogeneousComponent (d + 1) q) := fun q => by
    ext e
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_pderiv,
      MvPolynomial.coeff_pderiv, MvPolynomial.coeff_homogeneousComponent,
      finsupp_degree_add, Finsupp.degree_single]
    by_cases h : e.degree = d
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega), zero_mul]
  rw [pderivDrop, LinearMap.coe_comp, Function.comp_apply, AlgHom.coe_toLinearMap,
    Derivation.coeFn_coe, zeroSubDrop_homog, hpderiv_hom]
  rfl

private theorem eval_partialZero_zeroSubDrop_scale {m : ℕ} {a : Fin (m + 1) → F}
    (iStar : Fin (m + 1)) {K L : Finset (Fin m)} (hKL : Disjoint K L)
    {p : MvPolynomial (Fin (m + 1)) F} (hp : IsMultilinear p) :
    let s : Fin m → F := fun j => a (iStar.succAbove j) - a iStar
    eval (rfeTestPoint (a ∘ iStar.succAbove) K L)
        (partialZero L K (scaleVars s (zeroSubDrop iStar p))) =
      (∏ j ∈ L, s j) *
      eval (rfeTestPoint a (insert iStar (K.map iStar.succAboveEmb)) (L.map iStar.succAboveEmb))
        (partialZero (L.map iStar.succAboveEmb) (insert iStar (K.map iStar.succAboveEmb)) p) := by
  classical
  intro s
  let K' := insert iStar (K.map iStar.succAboveEmb)
  let L' := L.map iStar.succAboveEmb
  have hKL' : Disjoint K' L' := by
    rw [Finset.disjoint_insert_left]
    exact ⟨by simp [L', Fin.succAbove_ne], disjoint_map_succAbove iStar hKL⟩
  have hpt : ∀ j : Fin m,
      s j * rfeTestPoint (a ∘ iStar.succAbove) K L j =
        rfeTestPoint a K' L' (iStar.succAbove j) := by
    intro j
    simp only [rfeTestPoint_apply, K', L', s]
    have hKdiff : K' \ L' = insert iStar ((K \ L).map iStar.succAboveEmb) := by
      ext x
      simp only [K', L', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_map]
      refine Fin.succAboveCases iStar ?_ ?_ x
      · simp [Fin.succAbove_ne]
      · intro u
        constructor
        · rintro ⟨h1 | ⟨v, hv, heq⟩, hnot⟩
          · exact absurd h1 (Fin.succAbove_ne iStar u)
          · have hvu : v = u := (succAbove_injective iStar) heq
            subst hvu
            exact Or.inr ⟨v, ⟨hv, fun hvL => hnot ⟨v, hvL, rfl⟩⟩, rfl⟩
        · rintro (h1 | ⟨v, hv, heq⟩)
          · exact absurd h1 (Fin.succAbove_ne iStar u)
          · have hvu : v = u := (succAbove_injective iStar) heq
            subst hvu
            have ⟨hvK, hvL⟩ := hv
            exact ⟨Or.inr ⟨v, hvK, rfl⟩,
              fun ⟨w, hwL, heqw⟩ => hvL ((succAbove_injective iStar) heqw ▸ hwL)⟩
    have hLdiff : L' \ K' = (L \ K).map iStar.succAboveEmb := by
      ext x
      simp only [K', L', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_map]
      refine Fin.succAboveCases iStar ?_ ?_ x
      · simp [Fin.succAbove_ne]
      · intro u
        constructor
        · rintro ⟨⟨v, hv, heq⟩, hnot⟩
          have hvu : v = u := (succAbove_injective iStar) heq
          subst hvu
          exact ⟨v, ⟨hv, fun hvK => hnot (Or.inr ⟨v, hvK, rfl⟩)⟩, rfl⟩
        · rintro ⟨v, hv, heq⟩
          have hvu : v = u := (succAbove_injective iStar) heq
          subst hvu
          have ⟨hvL, hvK⟩ := hv
          refine ⟨⟨v, hvL, rfl⟩, fun h => ?_⟩
          rcases h with h1 | ⟨w, hwK, heqw⟩
          · exact Fin.succAbove_ne iStar v h1
          · exact hvK ((succAbove_injective iStar) heqw ▸ hwK)
    rw [hKdiff, hLdiff, Finset.prod_insert (by simp [Fin.succAbove_ne]),
      Finset.prod_map, Finset.prod_map, mul_div_assoc]
    rfl
  conv_lhs => rw [p.as_sum, map_sum, map_sum, map_sum, map_sum]
  conv_rhs => rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have he_mul : ∀ i, e i ≤ 1 := isMultilinear_iff_support.mp hp e he
  have hmon_mul : IsMultilinear (monomial e (p.coeff e)) :=
    isMultilinear_iff_support.mpr fun e' he' i =>
      (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he')) ▸ he_mul i
  have hleft_mon :
      scaleVars s (zeroSubDrop iStar (monomial e (p.coeff e))) =
        if e iStar = 0 then
          monomial (e.comapDomain iStar.succAbove (succAbove_injective iStar).injOn)
            (p.coeff e * (e.comapDomain iStar.succAbove (succAbove_injective iStar).injOn).prod
              fun j k => s j ^ k)
        else 0 := by
    have hcomp : (scaleVars s).comp (zeroSubDrop iStar) =
        MvPolynomial.aeval
          (Fin.insertNth iStar (0 : MvPolynomial (Fin m) F) fun j => C (s j) * X j) := by
      apply MvPolynomial.algHom_ext
      intro x
      refine Fin.succAboveCases iStar ?_ ?_ x
      · simp [scaleVars, zeroSubDrop]
      · intro j; simp [scaleVars, zeroSubDrop]
    change (scaleVars s).comp (zeroSubDrop iStar) (monomial e (p.coeff e)) = _
    rw [hcomp, aeval_monomial, algebraMap_eq]
    by_cases hei : e iStar = 0
    · rw [ite_eq_left hei]
      have hprod :
          (e.prod fun i k =>
            (Fin.insertNth (α := fun _ => MvPolynomial (Fin m) F) iStar 0
              (fun j => C (s j) * X j) i) ^ k) =
          monomial (e.comapDomain iStar.succAbove (succAbove_injective iStar).injOn)
            ((e.comapDomain iStar.succAbove (succAbove_injective iStar).injOn).prod
              fun j k => s j ^ k) := by
        rw [Finsupp.prod, MvPolynomial.monomial_eq, Finsupp.prod, Finsupp.prod, map_prod,
          ← Finset.prod_mul_distrib]
        symm
        refine Finset.prod_bij (fun j _ => iStar.succAbove j) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at hj
          exact Finsupp.mem_support_iff.mpr hj
        · intro _ _ _ _ h; exact succAbove_injective iStar h
        · intro i hi
          have hne : i ≠ iStar := fun h => (Finsupp.mem_support_iff.mp hi) (h ▸ hei)
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
          refine ⟨j, ?_, rfl⟩
          rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
          exact Finsupp.mem_support_iff.mp hi
        · intro j _
          rw [Fin.insertNth_apply_succAbove, Finsupp.comapDomain_apply, mul_pow, map_pow]
      rw [hprod, C_mul_monomial]
    · rw [ite_eq_right hei, Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hei)
        (by rw [Fin.insertNth_apply_same, zero_pow hei]), mul_zero]
  rw [hleft_mon]
  by_cases hei : e iStar = 0
  · rw [ite_eq_left hei]
    let e' := e.comapDomain iStar.succAbove (succAbove_injective iStar).injOn
    have he'_mul : IsMultilinear (monomial e' (p.coeff e * e'.prod fun j k => s j ^ k)) :=
      isMultilinear_iff_support.mpr fun d hd j => by
        have hde := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
        subst hde
        simpa [e', Finsupp.comapDomain_apply] using he_mul (iStar.succAbove j)
    rw [partialZero_eq_patternCoeff hKL he'_mul, partialZero_eq_patternCoeff hKL' hmon_mul,
      patternCoeff_monomial, patternCoeff_monomial]
    have hmatch_iff :
        matchesPattern (J := K ∪ L) (fun j => if j.1 ∈ L then 1 else 0) e' ↔
          matchesPattern (J := K' ∪ L') (fun x => if x.1 ∈ L' then 1 else 0) e := by
      constructor
      · intro h ⟨x, hx⟩
        refine Fin.succAboveCases iStar ?_ ?_ x hx
        · intro _; simp [L', Fin.succAbove_ne, hei]
        · intro j hj
          have hjKL : j ∈ K ∪ L := by
            rcases Finset.mem_union.mp hj with h1 | h2
            · rcases Finset.mem_insert.mp h1 with h1' | h1'
              · exact absurd h1' (Fin.succAbove_ne iStar j)
              · obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp h1'
                exact Finset.mem_union_left L ((succAbove_injective iStar) heq ▸ hv)
            · obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp h2
              exact Finset.mem_union_right K ((succAbove_injective iStar) heq ▸ hv)
          have hmemL : iStar.succAbove j ∈ L' ↔ j ∈ L := by simp [L', Finset.mem_map]
          simpa [e', Finsupp.comapDomain_apply, hmemL] using h ⟨j, hjKL⟩
      · intro h ⟨j, hj⟩
        have hj' : iStar.succAbove j ∈ K' ∪ L' := by
          rcases Finset.mem_union.mp hj with h1 | h2
          · exact Finset.mem_union_left L' (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ h1))
          · exact Finset.mem_union_right K' (Finset.mem_map_of_mem _ h2)
        have hmemL : iStar.succAbove j ∈ L' ↔ j ∈ L := by simp [L', Finset.mem_map]
        simpa [e', Finsupp.comapDomain_apply, hmemL] using h ⟨iStar.succAbove j, hj'⟩
    by_cases hm : matchesPattern (J := K ∪ L) (fun j => if j.1 ∈ L then 1 else 0) e'
    · rw [ite_eq_left hm, ite_eq_left (hmatch_iff.mp hm), MvPolynomial.eval_monomial,
        MvPolynomial.eval_monomial]
      have he'_prod :
          (e'.prod fun j k => s j ^ k) =
            (∏ j ∈ L, s j) * ((e'.filter (· ∉ K ∪ L)).prod fun j k => s j ^ k) := by
        rw [Finsupp.prod, Finsupp.prod]
        have hLsub : L ⊆ e'.support := fun j hjL => by
          rw [Finsupp.mem_support_iff]
          have h1 := hm ⟨j, Finset.mem_union_right K hjL⟩
          simp [hjL] at h1
          omega
        have hsdiff_eq : e'.support \ L = (e'.filter (· ∉ K ∪ L)).support := by
          ext j
          simp only [Finset.mem_sdiff, Finsupp.mem_support_iff, Finsupp.filter_apply]
          constructor
          · rintro ⟨hj, hjnotL⟩
            have hjnotK : j ∉ K := fun hjK => by
              have h0 := hm ⟨j, Finset.mem_union_left L hjK⟩
              simp only [ite_eq_right hjnotL] at h0
              exact hj h0
            simp [Finset.mem_union, hjnotK, hjnotL, hj]
          · intro h
            by_cases hnot : j ∉ K ∪ L
            · rw [ite_eq_left hnot] at h
              exact ⟨h, fun hjL => hnot (Finset.mem_union_right K hjL)⟩
            · rw [ite_eq_right hnot] at h; exact absurd rfl h
        rw [← Finset.prod_sdiff hLsub, mul_comm, hsdiff_eq]
        congr 1
        · refine Finset.prod_congr rfl fun j hjL => ?_
          have h1 := hm ⟨j, Finset.mem_union_right K hjL⟩
          simp only [ite_eq_left hjL] at h1
          rw [h1, pow_one]
        · refine Finset.prod_congr rfl fun j hj => ?_
          rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hj
          by_cases hnot : j ∉ K ∪ L
          · rw [Finsupp.filter_apply, ite_eq_left hnot]
          · rw [ite_eq_right hnot] at hj; exact absurd rfl hj
      have hprod_eval :
          ((e'.filter (· ∉ K ∪ L)).prod fun j k => s j ^ k) *
              ((e'.filter (· ∉ K ∪ L)).prod fun j k =>
                rfeTestPoint (a ∘ iStar.succAbove) K L j ^ k) =
            ((e.filter (· ∉ K' ∪ L')).prod fun x k => rfeTestPoint a K' L' x ^ k) := by
        rw [Finsupp.prod, Finsupp.prod, Finsupp.prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_bij (fun j _ => iStar.succAbove j) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hj ⊢
          by_cases hnot : j ∉ K ∪ L
          · rw [ite_eq_left hnot] at hj
            have hnot' : iStar.succAbove j ∉ K' ∪ L' := by
              intro hmem
              rcases Finset.mem_union.mp hmem with h1 | h2
              · rcases Finset.mem_insert.mp h1 with h1' | h1'
                · exact Fin.succAbove_ne iStar j h1'
                · obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp h1'
                  exact hnot (Finset.mem_union_left L ((succAbove_injective iStar) heq ▸ hv))
              · obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp h2
                exact hnot (Finset.mem_union_right K ((succAbove_injective iStar) heq ▸ hv))
            rw [ite_eq_left hnot']
            simpa [e', Finsupp.comapDomain_apply] using hj
          · rw [ite_eq_right hnot] at hj; exact absurd rfl hj
        · intro _ _ _ _ h; exact (succAbove_injective iStar) h
        · intro x hx
          rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hx
          by_cases hnot' : x ∉ K' ∪ L'
          · rw [ite_eq_left hnot'] at hx
            have hne : x ≠ iStar := fun h => hnot' (Finset.mem_union_left L'
              (h ▸ Finset.mem_insert_self iStar _))
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
            refine ⟨j, ?_, rfl⟩
            rw [Finsupp.mem_support_iff, Finsupp.filter_apply]
            have hnot : j ∉ K ∪ L := by
              intro hmem
              apply hnot'
              rcases Finset.mem_union.mp hmem with h | h
              · exact Finset.mem_union_left L'
                  (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ h))
              · exact Finset.mem_union_right K' (Finset.mem_map_of_mem _ h)
            rw [ite_eq_left hnot]
            simpa [e', Finsupp.comapDomain_apply] using hx
          · rw [ite_eq_right hnot'] at hx; exact absurd rfl hx
        · intro j hj
          rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hj
          by_cases hnot : j ∉ K ∪ L
          · have hnot' : iStar.succAbove j ∉ K' ∪ L' := by
              intro hmem
              rcases Finset.mem_union.mp hmem with h1 | h2
              · rcases Finset.mem_insert.mp h1 with h1' | h1'
                · exact Fin.succAbove_ne iStar j h1'
                · obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp h1'
                  exact hnot (Finset.mem_union_left L ((succAbove_injective iStar) heq ▸ hv))
              · obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp h2
                exact hnot (Finset.mem_union_right K ((succAbove_injective iStar) heq ▸ hv))
            simp only [Finsupp.filter_apply, ite_eq_left hnot, ite_eq_left hnot', e',
              Finsupp.comapDomain_apply, ← mul_pow, hpt j]
          · rw [ite_eq_right hnot] at hj; exact absurd rfl hj
      rw [he'_prod, ← hprod_eval]
      ring
    · rw [ite_eq_right hm, ite_eq_right (mt hmatch_iff.mpr hm), map_zero, map_zero, mul_zero]
  · rw [ite_eq_right hei, partialZero_zero, map_zero, partialZero_eq_patternCoeff hKL' hmon_mul,
      patternCoeff_monomial]
    have hnotmatch : ¬ matchesPattern (J := K' ∪ L') (fun x => if x.1 ∈ L' then 1 else 0) e := by
      intro h
      have hiK' : iStar ∈ K' ∪ L' := Finset.mem_union_left L' (Finset.mem_insert_self iStar _)
      have hiL' : iStar ∉ L' := by simp [L', Fin.succAbove_ne]
      have h0 := h ⟨iStar, hiK'⟩
      simp only [ite_eq_right hiL'] at h0
      exact hei h0
    rw [ite_eq_right hnotmatch, map_zero, mul_zero]

private theorem eval_partialZero_pderivDrop_scale {m : ℕ} {a : Fin (m + 1) → F}
    (ha : Function.Injective a) (iStar : Fin (m + 1)) {K L : Finset (Fin m)} (hKL : Disjoint K L)
    {p : MvPolynomial (Fin (m + 1)) F} (hp : IsMultilinear p) :
    let s : Fin m → F := fun j => (a (iStar.succAbove j) - a iStar)⁻¹
    eval (rfeTestPoint (a ∘ iStar.succAbove) K L)
        (partialZero L K (scaleVars s (pderivDrop iStar p))) =
      (∏ j ∈ L, s j) *
      eval (rfeTestPoint a (K.map iStar.succAboveEmb) (insert iStar (L.map iStar.succAboveEmb)))
        (partialZero (insert iStar (L.map iStar.succAboveEmb))
          (K.map iStar.succAboveEmb) p) := by
  classical
  intro s
  let K' := K.map iStar.succAboveEmb
  let L' := insert iStar (L.map iStar.succAboveEmb)
  have hKL' : Disjoint K' L' := by
    rw [Finset.disjoint_insert_right]
    exact ⟨by simp [K', Fin.succAbove_ne], disjoint_map_succAbove iStar hKL⟩
  have hpt : ∀ j : Fin m,
      s j * rfeTestPoint (a ∘ iStar.succAbove) K L j =
        rfeTestPoint a K' L' (iStar.succAbove j) := by
    intro j
    simp only [rfeTestPoint_apply, K', L', s]
    have hKdiff : K' \ L' = (K \ L).map iStar.succAboveEmb := by
      ext x
      simp only [K', L', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_map]
      refine Fin.succAboveCases iStar ?_ ?_ x
      · simp [Fin.succAbove_ne]
      · intro u
        constructor
        · rintro ⟨⟨v, hv, heq⟩, hnot⟩
          have hvu : v = u := (succAbove_injective iStar) heq
          subst hvu
          exact ⟨v, ⟨hv, fun hvL => hnot (Or.inr ⟨v, hvL, rfl⟩)⟩, rfl⟩
        · rintro ⟨v, hv, heq⟩
          have hvu : v = u := (succAbove_injective iStar) heq
          subst hvu
          have ⟨hvK, hvL⟩ := hv
          refine ⟨⟨v, hvK, rfl⟩, fun h => ?_⟩
          rcases h with h1 | ⟨w, hwL, heqw⟩
          · exact Fin.succAbove_ne iStar v h1
          · exact hvL ((succAbove_injective iStar) heqw ▸ hwL)
    have hLdiff : L' \ K' = insert iStar ((L \ K).map iStar.succAboveEmb) := by
      ext x
      simp only [K', L', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_map]
      refine Fin.succAboveCases iStar ?_ ?_ x
      · simp [Fin.succAbove_ne]
      · intro u
        constructor
        · rintro ⟨h1 | ⟨v, hv, heq⟩, hnot⟩
          · exact absurd h1 (Fin.succAbove_ne iStar u)
          · have hvu : v = u := (succAbove_injective iStar) heq
            subst hvu
            exact Or.inr ⟨v, ⟨hv, fun hvK => hnot ⟨v, hvK, rfl⟩⟩, rfl⟩
        · rintro (h1 | ⟨v, hv, heq⟩)
          · exact absurd h1 (Fin.succAbove_ne iStar u)
          · have hvu : v = u := (succAbove_injective iStar) heq
            subst hvu
            have ⟨hvL, hvK⟩ := hv
            exact ⟨Or.inr ⟨v, hvL, rfl⟩,
              fun ⟨w, hwK, heqw⟩ => hvK ((succAbove_injective iStar) heqw ▸ hwK)⟩
    rw [hKdiff, hLdiff, Finset.prod_insert (by simp [Fin.succAbove_ne]),
      Finset.prod_map, Finset.prod_map]
    have hne : a (iStar.succAbove j) - a iStar ≠ 0 :=
      sub_ne_zero.mpr fun h => Fin.succAbove_ne iStar j (ha h)
    field_simp [hne]
    rfl
  conv_lhs => rw [p.as_sum, map_sum, map_sum, map_sum, map_sum]
  conv_rhs => rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have he_mul : ∀ i, e i ≤ 1 := isMultilinear_iff_support.mp hp e he
  have hmon_mul : IsMultilinear (monomial e (p.coeff e)) :=
    isMultilinear_iff_support.mpr fun e' he' i =>
      (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he')) ▸ he_mul i
  have hpderiv_mon :
      MvPolynomial.pderiv iStar (monomial e (p.coeff e)) =
        if e iStar = 1 then monomial (e.erase iStar) (p.coeff e) else 0 := by
    ext d
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial]
    by_cases he1 : e iStar = 1
    · rw [ite_eq_left he1, MvPolynomial.coeff_monomial]
      have hiff : e = d + Finsupp.single iStar 1 ↔ e.erase iStar = d := by
        constructor
        · intro h
          ext x
          by_cases hx : x = iStar
          · subst x
            have h1 := congrArg (fun f : Fin (m + 1) →₀ ℕ => f iStar) h
            rw [he1, Finsupp.add_apply, Finsupp.single_eq_same] at h1
            simp [Finsupp.erase_same]; omega
          · have h1 := congrArg (fun f : Fin (m + 1) →₀ ℕ => f x) h
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hx, add_zero] at h1
            rw [Finsupp.erase_ne hx, h1]
        · rintro rfl
          ext x
          by_cases hx : x = iStar
          · subst x; simp [he1]
          · simp [Finsupp.erase_ne hx, Finsupp.single_eq_of_ne hx]
      by_cases h : e = d + Finsupp.single iStar 1
      · have hd0 : d iStar = 0 := by
          have h1 := congrArg (fun f : Fin (m + 1) →₀ ℕ => f iStar) h
          rw [he1, Finsupp.add_apply, Finsupp.single_eq_same] at h1; omega
        rw [ite_eq_left h, ite_eq_left (hiff.mp h), hd0, Nat.cast_zero, zero_add, mul_one]
      · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h), zero_mul]
    · have he0 : e iStar = 0 := by have := he_mul iStar; omega
      rw [ite_eq_right he1, mvCoeff_zero, ite_eq_right, zero_mul]
      intro h
      have h1 := congrArg (fun f : Fin (m + 1) →₀ ℕ => f iStar) h
      rw [he0, Finsupp.add_apply, Finsupp.single_eq_same] at h1; omega
  by_cases he1 : e iStar = 1
  · have hpdrop :
        scaleVars s (pderivDrop iStar (monomial e (p.coeff e))) =
          monomial (e.comapDomain iStar.succAbove (succAbove_injective iStar).injOn)
            (p.coeff e * (e.comapDomain iStar.succAbove (succAbove_injective iStar).injOn).prod
              fun j k => s j ^ k) := by
      rw [pderivDrop, LinearMap.coe_comp, Function.comp_apply, AlgHom.coe_toLinearMap,
        Derivation.coeFn_coe, hpderiv_mon, ite_eq_left he1]
      have hcomp : (scaleVars s).comp (zeroSubDrop iStar) =
          MvPolynomial.aeval
            (Fin.insertNth iStar (0 : MvPolynomial (Fin m) F) fun j => C (s j) * X j) := by
        apply MvPolynomial.algHom_ext
        intro x
        refine Fin.succAboveCases iStar ?_ ?_ x
        · simp [scaleVars, zeroSubDrop]
        · intro j; simp [scaleVars, zeroSubDrop]
      change (scaleVars s).comp (zeroSubDrop iStar) (monomial (e.erase iStar) (p.coeff e)) = _
      rw [hcomp, aeval_monomial, algebraMap_eq]
      have hprod :
          ((e.erase iStar).prod fun i k =>
            (Fin.insertNth (α := fun _ => MvPolynomial (Fin m) F) iStar 0
              (fun j => C (s j) * X j) i) ^ k) =
          monomial (e.comapDomain iStar.succAbove (succAbove_injective iStar).injOn)
            ((e.comapDomain iStar.succAbove (succAbove_injective iStar).injOn).prod
              fun j k => s j ^ k) := by
        rw [Finsupp.prod, MvPolynomial.monomial_eq, Finsupp.prod, Finsupp.prod, map_prod,
          ← Finset.prod_mul_distrib]
        symm
        refine Finset.prod_bij (fun j _ => iStar.succAbove j) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at hj
          rw [Finsupp.mem_support_iff, Finsupp.erase_ne (Fin.succAbove_ne iStar j)]
          exact hj
        · intro _ _ _ _ h; exact succAbove_injective iStar h
        · intro i hi
          have hne : i ≠ iStar := fun h => by
            rw [Finsupp.mem_support_iff, h, Finsupp.erase_same] at hi; exact hi rfl
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
          refine ⟨j, ?_, rfl⟩
          rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
          simpa [Finsupp.erase_ne (Fin.succAbove_ne iStar j)] using Finsupp.mem_support_iff.mp hi
        · intro j _
          rw [Fin.insertNth_apply_succAbove, Finsupp.comapDomain_apply,
            Finsupp.erase_ne (Fin.succAbove_ne iStar j), mul_pow, map_pow]
      rw [hprod, C_mul_monomial]
    rw [hpdrop]
    let e' := e.comapDomain iStar.succAbove (succAbove_injective iStar).injOn
    have he'_mul : IsMultilinear (monomial e' (p.coeff e * e'.prod fun j k => s j ^ k)) :=
      isMultilinear_iff_support.mpr fun d hd j => by
        have hde := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
        subst hde
        simpa [e', Finsupp.comapDomain_apply] using he_mul (iStar.succAbove j)
    rw [partialZero_eq_patternCoeff hKL he'_mul, partialZero_eq_patternCoeff hKL' hmon_mul,
      patternCoeff_monomial, patternCoeff_monomial]
    have hmatch_iff :
        matchesPattern (J := K ∪ L) (fun j => if j.1 ∈ L then 1 else 0) e' ↔
          matchesPattern (J := K' ∪ L') (fun x => if x.1 ∈ L' then 1 else 0) e := by
      constructor
      · intro h ⟨x, hx⟩
        refine Fin.succAboveCases iStar ?_ ?_ x hx
        · intro _; simp [L', he1]
        · intro j hj
          have hjKL : j ∈ K ∪ L := by
            rcases Finset.mem_union.mp hj with h1 | h2
            · obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp h1
              exact Finset.mem_union_left L ((succAbove_injective iStar) heq ▸ hv)
            · rcases Finset.mem_insert.mp h2 with h2' | h2'
              · exact absurd h2' (Fin.succAbove_ne iStar j)
              · obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp h2'
                exact Finset.mem_union_right K ((succAbove_injective iStar) heq ▸ hv)
          have hmemL : iStar.succAbove j ∈ L' ↔ j ∈ L := by
            simp [L', Finset.mem_insert, Finset.mem_map, Fin.succAbove_ne]
          simpa [e', Finsupp.comapDomain_apply, hmemL] using h ⟨j, hjKL⟩
      · intro h ⟨j, hj⟩
        have hj' : iStar.succAbove j ∈ K' ∪ L' := by
          rcases Finset.mem_union.mp hj with h1 | h2
          · exact Finset.mem_union_left L' (Finset.mem_map_of_mem _ h1)
          · exact Finset.mem_union_right K'
              (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ h2))
        have hmemL : iStar.succAbove j ∈ L' ↔ j ∈ L := by
          simp [L', Finset.mem_insert, Finset.mem_map, Fin.succAbove_ne]
        simpa [e', Finsupp.comapDomain_apply, hmemL] using h ⟨iStar.succAbove j, hj'⟩
    by_cases hm : matchesPattern (J := K ∪ L) (fun j => if j.1 ∈ L then 1 else 0) e'
    · rw [ite_eq_left hm, ite_eq_left (hmatch_iff.mp hm), MvPolynomial.eval_monomial,
        MvPolynomial.eval_monomial]
      have he'_prod :
          (e'.prod fun j k => s j ^ k) =
            (∏ j ∈ L, s j) * ((e'.filter (· ∉ K ∪ L)).prod fun j k => s j ^ k) := by
        rw [Finsupp.prod, Finsupp.prod]
        have hLsub : L ⊆ e'.support := fun j hjL => by
          rw [Finsupp.mem_support_iff]
          have h1 := hm ⟨j, Finset.mem_union_right K hjL⟩
          simp [hjL] at h1; omega
        have hsdiff_eq : e'.support \ L = (e'.filter (· ∉ K ∪ L)).support := by
          ext j
          simp only [Finset.mem_sdiff, Finsupp.mem_support_iff, Finsupp.filter_apply]
          constructor
          · rintro ⟨hj, hjnotL⟩
            have hjnotK : j ∉ K := fun hjK => by
              have h0 := hm ⟨j, Finset.mem_union_left L hjK⟩
              simp only [ite_eq_right hjnotL] at h0; exact hj h0
            simp [Finset.mem_union, hjnotK, hjnotL, hj]
          · intro h
            by_cases hnot : j ∉ K ∪ L
            · rw [ite_eq_left hnot] at h
              exact ⟨h, fun hjL => hnot (Finset.mem_union_right K hjL)⟩
            · rw [ite_eq_right hnot] at h; exact absurd rfl h
        rw [← Finset.prod_sdiff hLsub, mul_comm, hsdiff_eq]
        congr 1
        · refine Finset.prod_congr rfl fun j hjL => ?_
          have h1 := hm ⟨j, Finset.mem_union_right K hjL⟩
          simp only [ite_eq_left hjL] at h1; rw [h1, pow_one]
        · refine Finset.prod_congr rfl fun j hj => ?_
          rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hj
          by_cases hnot : j ∉ K ∪ L
          · rw [Finsupp.filter_apply, ite_eq_left hnot]
          · rw [ite_eq_right hnot] at hj; exact absurd rfl hj
      have hprod_eval :
          ((e'.filter (· ∉ K ∪ L)).prod fun j k => s j ^ k) *
              ((e'.filter (· ∉ K ∪ L)).prod fun j k =>
                rfeTestPoint (a ∘ iStar.succAbove) K L j ^ k) =
            ((e.filter (· ∉ K' ∪ L')).prod fun x k => rfeTestPoint a K' L' x ^ k) := by
        rw [Finsupp.prod, Finsupp.prod, Finsupp.prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_bij (fun j _ => iStar.succAbove j) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hj ⊢
          by_cases hnot : j ∉ K ∪ L
          · rw [ite_eq_left hnot] at hj
            have hnot' : iStar.succAbove j ∉ K' ∪ L' := by
              intro hmem
              rcases Finset.mem_union.mp hmem with h1 | h2
              · obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp h1
                exact hnot (Finset.mem_union_left L ((succAbove_injective iStar) heq ▸ hv))
              · rcases Finset.mem_insert.mp h2 with h2' | h2'
                · exact Fin.succAbove_ne iStar j h2'
                · obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp h2'
                  exact hnot (Finset.mem_union_right K ((succAbove_injective iStar) heq ▸ hv))
            rw [ite_eq_left hnot']
            simpa [e', Finsupp.comapDomain_apply] using hj
          · rw [ite_eq_right hnot] at hj; exact absurd rfl hj
        · intro _ _ _ _ h; exact (succAbove_injective iStar) h
        · intro x hx
          rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hx
          by_cases hnot' : x ∉ K' ∪ L'
          · rw [ite_eq_left hnot'] at hx
            have hne : x ≠ iStar := fun h => hnot' (Finset.mem_union_right K'
              (h ▸ Finset.mem_insert_self iStar _))
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
            refine ⟨j, ?_, rfl⟩
            rw [Finsupp.mem_support_iff, Finsupp.filter_apply]
            have hnot : j ∉ K ∪ L := by
              intro hmem
              apply hnot'
              rcases Finset.mem_union.mp hmem with h | h
              · exact Finset.mem_union_left L' (Finset.mem_map_of_mem _ h)
              · exact Finset.mem_union_right K'
                  (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ h))
            rw [ite_eq_left hnot]
            simpa [e', Finsupp.comapDomain_apply] using hx
          · rw [ite_eq_right hnot'] at hx; exact absurd rfl hx
        · intro j hj
          rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hj
          by_cases hnot : j ∉ K ∪ L
          · have hnot' : iStar.succAbove j ∉ K' ∪ L' := by
              intro hmem
              rcases Finset.mem_union.mp hmem with h1 | h2
              · obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp h1
                exact hnot (Finset.mem_union_left L ((succAbove_injective iStar) heq ▸ hv))
              · rcases Finset.mem_insert.mp h2 with h2' | h2'
                · exact Fin.succAbove_ne iStar j h2'
                · obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp h2'
                  exact hnot (Finset.mem_union_right K ((succAbove_injective iStar) heq ▸ hv))
            simp only [Finsupp.filter_apply, ite_eq_left hnot, ite_eq_left hnot', e',
              Finsupp.comapDomain_apply, ← mul_pow, hpt j]
          · rw [ite_eq_right hnot] at hj; exact absurd rfl hj
      rw [he'_prod, ← hprod_eval]
      ring
    · rw [ite_eq_right hm, ite_eq_right (mt hmatch_iff.mpr hm), map_zero, map_zero, mul_zero]
  · rw [pderivDrop, LinearMap.coe_comp, Function.comp_apply, AlgHom.coe_toLinearMap,
      Derivation.coeFn_coe, hpderiv_mon, ite_eq_right he1, map_zero, map_zero, partialZero_zero,
      map_zero, partialZero_eq_patternCoeff hKL' hmon_mul, patternCoeff_monomial]
    have hnotmatch : ¬ matchesPattern (J := K' ∪ L') (fun x => if x.1 ∈ L' then 1 else 0) e := by
      intro h
      have hiL' : iStar ∈ L' := Finset.mem_insert_self iStar _
      have hiKL' : iStar ∈ K' ∪ L' := Finset.mem_union_right K' hiL'
      have h1 := h ⟨iStar, hiKL'⟩
      simp only [ite_eq_left hiL'] at h1
      exact he1 h1
    rw [ite_eq_right hnotmatch, map_zero, mul_zero]

/-- **Recursive zero-substitution / partial-derivative hitting framework** (`s.test.tex`, Claim
`claim.zsub-deriv-power`):
let `𝒞 n k l` be a family of multilinear polynomials in `n` variables closed under nonzero
variable rescaling such that every nonzero `p ∈ 𝒞 n k l` either:
- has `k = 0, l = 0` and is hit by `RFE^0_0` for every injective abscissa tuple, or
- has `k > 0` and `n = m + 1` with some zero substitution `zeroSubDrop i* p ≠ 0` in `𝒞 m (k-1) l`,
- or has `l > 0` and `n = m + 1` with some derivative `pderivDrop i* p ≠ 0` in `𝒞 m k (l-1)`.
Then `RFE^k_l` symbolically hits every nonzero polynomial in `𝒞 n k l`. -/
theorem rfe_hits_of_zsub_deriv_family
    (𝒞 : ∀ (n : ℕ), ℕ → ℕ → Set (MvPolynomial (Fin n) F))
    (hmul : ∀ n k l, ∀ p ∈ 𝒞 n k l, IsMultilinear p)
    (hscale : ∀ n k l (s : Fin n → F), (∀ i, s i ≠ 0) →
      ∀ p ∈ 𝒞 n k l, scaleVars s p ∈ 𝒞 n k l)
    (hstep : ∀ n k l, ∀ p ∈ 𝒞 n k l, p ≠ 0 →
      (k = 0 ∧ l = 0 ∧ ∀ (a : Fin n → F), Function.Injective a → RFESymbolicHits a 0 0 p) ∨
      (0 < k ∧ ∃ (m : ℕ) (hn : n = m + 1) (iStar : Fin (m + 1)),
        zeroSubDrop iStar (hn ▸ p) ≠ 0 ∧ zeroSubDrop iStar (hn ▸ p) ∈ 𝒞 m (k - 1) l) ∨
      (0 < l ∧ ∃ (m : ℕ) (hn : n = m + 1) (iStar : Fin (m + 1)),
        pderivDrop iStar (hn ▸ p) ≠ 0 ∧ pderivDrop iStar (hn ▸ p) ∈ 𝒞 m k (l - 1))) :
    ∀ (N : ℕ) (n k l : ℕ), k + l = N → ∀ (a : Fin n → F), Function.Injective a →
      ∀ p ∈ 𝒞 n k l, p ≠ 0 → RFESymbolicHits a k l p := by
  intro N
  induction N with
  | zero =>
    intro n k l hkl a ha p hp hp0
    have hk0 : k = 0 := by omega
    have hl0 : l = 0 := by omega
    subst hk0 hl0
    rcases hstep n 0 0 p hp hp0 with ⟨_, _, hbase⟩ | ⟨hk, _⟩ | ⟨hl, _⟩
    · exact hbase a ha
    · omega
    · omega
  | succ N ih =>
    intro n k l hkl a ha p hp hp0
    rcases hstep n k l p hp hp0 with
      ⟨hk0, hl0, _⟩ | ⟨hk, m, hn, iStar, hne, hmem⟩ | ⟨hl, m, hn, iStar, hne, hmem⟩
    · omega
    · subst hn
      let s : Fin m → F := fun j => a (iStar.succAbove j) - a iStar
      have hs : ∀ j, s j ≠ 0 := fun j =>
        sub_ne_zero.mpr fun h => Fin.succAbove_ne iStar j (ha h)
      let p' : MvPolynomial (Fin m) F := scaleVars s (zeroSubDrop iStar p)
      have hp'_mem : p' ∈ 𝒞 m (k - 1) l := hscale m (k - 1) l s hs _ hmem
      have hp'_ne : p' ≠ 0 := by
        intro h0
        apply hne
        have hinv : scaleVars (fun j => (s j)⁻¹) p' = zeroSubDrop iStar p := by
          have hcomp : (scaleVars (fun j => (s j)⁻¹)).comp (scaleVars s) = AlgHom.id F _ := by
            apply MvPolynomial.algHom_ext
            intro j
            simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, scaleVars,
              aeval_X, map_mul, aeval_C, algebraMap_eq]
            rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hs j), map_one, one_mul]
          exact congrFun (congrArg DFunLike.coe hcomp) (zeroSubDrop iStar p)
        rw [← hinv, h0, map_zero]
      have hhit' := ih m (k - 1) l (by omega) (a ∘ iStar.succAbove)
        (ha.comp (succAbove_injective iStar)) p' hp'_mem hp'_ne
      have hex_d : ∃ d : ℕ, RFESymbolicHits (a ∘ iStar.succAbove) (k - 1) l
          (MvPolynomial.homogeneousComponent d p') := by
        by_contra hall
        push Not at hall
        simp only [rfeSymbolicHits_iff, not_not] at hall
        exact hhit' (rfe_homog_iff_symbolic.mpr hall)
      obtain ⟨d, hd_hit⟩ := hex_d
      have hpd'_ne : MvPolynomial.homogeneousComponent d p' ≠ 0 := fun h0 =>
        hd_hit (h0.symm ▸ Submodule.zero_mem _)
      have hpd'_eq : MvPolynomial.homogeneousComponent d p' =
          scaleVars s (zeroSubDrop iStar (MvPolynomial.homogeneousComponent d p)) := by
        simp only [p', scaleVars_homog, zeroSubDrop_homog]
      have hpd_ne : MvPolynomial.homogeneousComponent d p ≠ 0 := by
        intro h0; rw [h0, map_zero, map_zero] at hpd'_eq; exact hpd'_ne hpd'_eq
      intro hp_ideal
      have hpd_ideal := rfe_homog_iff_symbolic.mp hp_ideal d
      have htest := (membership_test_homog_symbolic ha hpd_ne
        ((hmul _ _ _ p hp).homogeneousComponent d)
        (MvPolynomial.homogeneousComponent_isHomogeneous d p)).mp hpd_ideal
      apply hd_hit
      rw [membership_test_homog_symbolic (ha.comp (succAbove_injective iStar)) hpd'_ne
        ((hmul _ _ _ p' hp'_mem).homogeneousComponent d)
        (MvPolynomial.homogeneousComponent_isHomogeneous d p')]
      refine ⟨⟨htest.1.1, by omega⟩, fun K L hKL hK hL => ?_⟩
      rw [hpd'_eq, eval_partialZero_zeroSubDrop_scale iStar hKL
        ((hmul _ _ _ p hp).homogeneousComponent d)]
      let K' := insert iStar (K.map iStar.succAboveEmb)
      let L' := L.map iStar.succAboveEmb
      have hKL' : Disjoint K' L' := by
        rw [Finset.disjoint_insert_left]
        exact ⟨by simp [L', Fin.succAbove_ne], disjoint_map_succAbove iStar hKL⟩
      have hK' : K'.card = k := by
        rw [Finset.card_insert_of_notMem (by simp [Fin.succAbove_ne]), Finset.card_map, hK]; omega
      have hL' : L'.card = l := by rw [Finset.card_map, hL]
      rw [htest.2 K' L' hKL' hK' hL', mul_zero]
    · subst hn
      let s : Fin m → F := fun j => (a (iStar.succAbove j) - a iStar)⁻¹
      have hs : ∀ j, s j ≠ 0 := fun j => inv_ne_zero (sub_ne_zero.mpr fun h =>
        Fin.succAbove_ne iStar j (ha h))
      let p' : MvPolynomial (Fin m) F := scaleVars s (pderivDrop iStar p)
      have hp'_mem : p' ∈ 𝒞 m k (l - 1) := hscale m k (l - 1) s hs _ hmem
      have hp'_ne : p' ≠ 0 := by
        intro h0
        apply hne
        have hinv : scaleVars (fun j => (s j)⁻¹) p' = pderivDrop iStar p := by
          have hcomp : (scaleVars (fun j => (s j)⁻¹)).comp (scaleVars s) = AlgHom.id F _ := by
            apply MvPolynomial.algHom_ext
            intro j
            simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, scaleVars,
              aeval_X, map_mul, aeval_C, algebraMap_eq]
            rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hs j), map_one, one_mul]
          exact congrFun (congrArg DFunLike.coe hcomp) (pderivDrop iStar p)
        rw [← hinv, h0, map_zero]
      have hhit' := ih m k (l - 1) (by omega) (a ∘ iStar.succAbove)
        (ha.comp (succAbove_injective iStar)) p' hp'_mem hp'_ne
      have hex_d : ∃ d : ℕ, RFESymbolicHits (a ∘ iStar.succAbove) k (l - 1)
          (MvPolynomial.homogeneousComponent d p') := by
        by_contra hall
        push Not at hall
        simp only [rfeSymbolicHits_iff, not_not] at hall
        exact hhit' (rfe_homog_iff_symbolic.mpr hall)
      obtain ⟨d, hd_hit⟩ := hex_d
      have hpd'_ne : MvPolynomial.homogeneousComponent d p' ≠ 0 := fun h0 =>
        hd_hit (h0.symm ▸ Submodule.zero_mem _)
      have hpd'_eq : MvPolynomial.homogeneousComponent d p' =
          scaleVars s (pderivDrop iStar (MvPolynomial.homogeneousComponent (d + 1) p)) := by
        simp only [p', scaleVars_homog, pderivDrop_homog]
      have hpd_ne : MvPolynomial.homogeneousComponent (d + 1) p ≠ 0 := by
        intro h0; rw [h0, map_zero, map_zero] at hpd'_eq; exact hpd'_ne hpd'_eq
      intro hp_ideal
      have hpd_ideal := rfe_homog_iff_symbolic.mp hp_ideal (d + 1)
      have htest := (membership_test_homog_symbolic ha hpd_ne
        ((hmul _ _ _ p hp).homogeneousComponent (d + 1))
        (MvPolynomial.homogeneousComponent_isHomogeneous (d + 1) p)).mp hpd_ideal
      apply hd_hit
      rw [membership_test_homog_symbolic (ha.comp (succAbove_injective iStar)) hpd'_ne
        ((hmul _ _ _ p' hp'_mem).homogeneousComponent d)
        (MvPolynomial.homogeneousComponent_isHomogeneous d p')]
      refine ⟨⟨by omega, by omega⟩, fun K L hKL hK hL => ?_⟩
      rw [hpd'_eq, eval_partialZero_pderivDrop_scale ha iStar hKL
        ((hmul _ _ _ p hp).homogeneousComponent (d + 1))]
      let K' := K.map iStar.succAboveEmb
      let L' := insert iStar (L.map iStar.succAboveEmb)
      have hKL' : Disjoint K' L' := by
        rw [Finset.disjoint_insert_right]
        exact ⟨by simp [K', Fin.succAbove_ne], disjoint_map_succAbove iStar hKL⟩
      have hK' : K'.card = k := by rw [Finset.card_map, hK]
      have hL' : L'.card = l := by
        rw [Finset.card_insert_of_notMem (by simp [Fin.succAbove_ne]), Finset.card_map, hL]; omega
      rw [htest.2 K' L' hKL' hK' hL', mul_zero]

end ZSubDerivFramework

end Papers.arxiv_2211_01062
