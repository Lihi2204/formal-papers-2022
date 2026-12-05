module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dieter van Melkebeek and Andrew Morgan,
   "Polynomial Identity Testing via Evaluation of Rational Functions", lipics-itcs-2022-119, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.119. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2022_119.Defs
public import Papers.lipics_itcs_2022_119.ZoomLemma
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Papers.lipics_itcs_2022_119.Appendix
import Papers.lipics_itcs_2022_119.GeneratingSet
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Nat.Choose.Basic

/-!
# Section 1 Corollaries: Degree, Support, Fournier–Korwar, and Sparseness

This module formalizes the tight structural corollaries of Theorem 2 stated in Section 1:

* Minimum monomial support `l + 1` for every polynomial in `Van[RFE_l^k]`
  (`rfeVanishingIdeal_min_monomial_support`) and tightness of minimum degree `l + 1`.
* Resolution of the Fournier–Korwar conjecture (`fournier_korwar_conjecture`): for every `l ≥ 1`,
  there exists a nonzero homogeneous multilinear polynomial of degree `l + 1` in `2 * l + 1`
  variables that `SV^l` fails to hit.
* Minimum sparseness (`rfeVanishingIdeal_min_sparseness`): every nonzero polynomial in
  `Van[RFE_l^k]` has at least `Nat.choose (k + l + 2) (l + 1)` monomials, achieved tightly by
  `evc` (`evc_support_card`).
-/

public section

namespace Papers.lipics_itcs_2022_119

open scoped Polynomial

section MinSupportAndFK

variable {F : Type*} [Field F] {n : ℕ}

/-- Every monomial appearing in a polynomial of `Van[RFE_l^k]` has support of size at least
`l + 1`. -/
theorem rfeVanishingIdeal_min_monomial_support {a : Fin n → F} (ha : Function.Injective a)
    {k l : ℕ} {p : MvPolynomial (Fin n) F} (hp : p ∈ rfeVanishingIdeal a k l) :
    ∀ d ∈ p.support, l + 1 ≤ d.support.card := by
  rw [← theorem2_evcIdeal_eq ha k l, evcIdeal_eq_span] at hp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨idx, rfl⟩ d hd
    by_cases hidx : Function.Injective idx
    · have hhom := prop6_evc_isHomogeneous a k l idx (MvPolynomial.mem_support_iff.mp hd)
      have hml := prop6_evc_isMultilinear (a := a) (k := k) (l := l) hidx
      have hsum : ∑ i ∈ d.support, d i = l + 1 := by
        simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one]
          using hhom
      have hcard : d.support.card = ∑ i ∈ d.support, d i := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hpos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        have hle : d i ≤ 1 := (MvPolynomial.degreeOf_le_iff.mp (hml i)) d hd
        omega
      omega
    · rw [evc_eq_zero_of_not_injective a k l hidx, MvPolynomial.support_zero] at hd
      exact absurd hd (Finset.notMem_empty _)
  · intro d hd
    rw [MvPolynomial.support_zero] at hd
    exact absurd hd (Finset.notMem_empty _)
  · intro x y _ _ ihx ihy d hd
    rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hdx | hdy
    · exact ihx d hdx
    · exact ihy d hdy
  · intro r x _ ihx d hd
    rw [smul_eq_mul, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
    have hex : ∃ y ∈ Finset.antidiagonal d, r.coeff y.1 * x.coeff y.2 ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hd (Finset.sum_eq_zero hnone)
    rcases hex with ⟨⟨u, v⟩, huv, hne⟩
    have hv_supp : v ∈ x.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
    have hdv : u + v = d := Finset.mem_antidiagonal.mp huv
    have hsub : v.support ⊆ d.support := fun i hi => by
      rw [Finsupp.mem_support_iff, ← hdv, Finsupp.add_apply]
      have := Finsupp.mem_support_iff.mp hi
      omega
    exact le_trans (ihx v hv_supp) (Finset.card_le_card hsub)

/-- `RFE_l^k` hits every polynomial containing a monomial of support at most `l`. -/
theorem rfeHits_of_exists_low_support {a : Fin n → F} (ha : Function.Injective a) {k l : ℕ}
    {p : MvPolynomial (Fin n) F} (hex : ∃ d ∈ p.support, d.support.card ≤ l) :
    rfeHits a k l p := by
  intro hp_van
  rcases hex with ⟨d, hd, hle⟩
  have hge := rfeVanishingIdeal_min_monomial_support ha hp_van d hd
  omega

/-- Every nonzero polynomial in `Van[RFE_l^k]` has total degree at least `l + 1`. -/
theorem rfeVanishingIdeal_le_totalDegree {a : Fin n → F} (ha : Function.Injective a) {k l : ℕ}
    {p : MvPolynomial (Fin n) F} (hp_ne : p ≠ 0) (hp : p ∈ rfeVanishingIdeal a k l) :
    l + 1 ≤ p.totalDegree := by
  rcases MvPolynomial.support_nonempty.mpr hp_ne with ⟨d, hd⟩
  have hge := rfeVanishingIdeal_min_totalDegree ha hp d hd
  have hle : ∑ i ∈ d.support, d i ≤ p.totalDegree :=
    Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ c => c) hd
  omega

/-- An injective instantiation of `evc` is nonzero, homogeneous of degree `l + 1`, and has exact
total degree `l + 1`. -/
theorem evc_ne_zero_of_injective {a : Fin n → F} (ha : Function.Injective a) {k l : ℕ}
    {idx : Fin (k + l + 2) → Fin n} (hidx : Function.Injective idx) :
    evc a k l idx ≠ 0 := by
  intro h0
  have hne := prop6_evc_coeff_initial_ne_zero ha hidx
  rw [h0] at hne
  exact hne (by simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply])

/-- An injective instantiation of `evc` has total degree exactly `l + 1`. -/
theorem evc_totalDegree {a : Fin n → F} (ha : Function.Injective a) {k l : ℕ}
    {idx : Fin (k + l + 2) → Fin n} (hidx : Function.Injective idx) :
    (evc a k l idx).totalDegree = l + 1 := by
  apply le_antisymm
  · exact (prop6_evc_isHomogeneous a k l idx).totalDegree_le
  · exact rfeVanishingIdeal_le_totalDegree ha (evc_ne_zero_of_injective ha hidx)
      (claim5_evc_mem_rfeVanishingIdeal a k l idx)

/-- Exact support cardinality of `evc`: an injective instantiation of `evc a k l idx` contains
exactly `Nat.choose (k + l + 2) (l + 1)` monomials. -/
theorem evc_support_card {a : Fin n → F} (ha : Function.Injective a) {k l : ℕ}
    {idx : Fin (k + l + 2) → Fin n} (hidx : Function.Injective idx) :
    (evc a k l idx).support.card = Nat.choose (k + l + 2) (l + 1) := by
  classical
  let P : Finset (Finset (Fin (k + l + 2))) := Finset.univ.powersetCard (l + 1)
  have hcardP : P.card = Nat.choose (k + l + 2) (l + 1) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcardP]
  refine Finset.card_bij (fun (T : Finset (Fin (k + l + 2))) _ =>
      ∑ j ∈ T, Finsupp.single (idx j) 1) ?_ ?_ ?_ |>.symm
  · intro T hT
    have hTcard : T.card = l + 1 := (Finset.mem_powersetCard.mp hT).2
    have hsum_img : (∑ j ∈ T, Finsupp.single (idx j) (1 : ℕ)) =
        ∑ i ∈ T.image idx, Finsupp.single i 1 := by
      symm
      exact Finset.sum_image fun _ _ _ _ h => hidx h
    rw [hsum_img]
    have hsub_img : T.image idx ⊆ Finset.univ.image idx :=
      Finset.image_subset_image (Finset.subset_univ T)
    have hcard_img : (T.image idx).card = l + 1 := by
      rw [Finset.card_image_of_injective _ hidx, hTcard]
    exact MvPolynomial.mem_support_iff.mpr
      (prop6_evc_coeff_subset_ne_zero ha hidx hsub_img hcard_img)
  · intro T₁ _ T₂ _ heq
    ext j
    have happly : ∀ T : Finset (Fin (k + l + 2)),
        (∑ r ∈ T, Finsupp.single (idx r) (1 : ℕ)) (idx j) = if j ∈ T then 1 else 0 := by
      intro T
      rw [Finsupp.finsetSum_apply]
      by_cases hj : j ∈ T
      · rw [ite_eq_left hj, Finset.sum_eq_single j]
        · exact Finsupp.single_eq_same
        · intro r _ hr
          exact Finsupp.single_eq_of_ne (fun h => hr (hidx h.symm))
        · intro hnot; exact absurd hj hnot
      · rw [ite_eq_right hj]
        exact Finset.sum_eq_zero fun r hr =>
          Finsupp.single_eq_of_ne (fun h => hj (hidx h.symm ▸ hr))
    have hval := congrArg (fun f : Fin n →₀ ℕ => f (idx j)) heq
    rw [happly T₁, happly T₂] at hval
    by_cases h1 : j ∈ T₁ <;> by_cases h2 : j ∈ T₂ <;> simp_all
  · intro d hd
    have hsub := (prop6_evc_support_subset (a := a) (k := k) (l := l) hidx d hd).2.1
    have hhom := prop6_evc_isHomogeneous a k l idx (MvPolynomial.mem_support_iff.mp hd)
    have hml := prop6_evc_isMultilinear (a := a) (k := k) (l := l) hidx
    let T : Finset (Fin (k + l + 2)) := Finset.univ.filter fun j => idx j ∈ d.support
    have himage : T.image idx = d.support := by
      ext i
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, T]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hi
        rcases Finset.mem_image.mp (hsub hi) with ⟨j, _, rfl⟩
        exact ⟨j, hi, rfl⟩
    have hTcard : T.card = l + 1 := by
      have h1 : T.card = d.support.card := by
        rw [← himage, Finset.card_image_of_injective _ hidx]
      have hsum : ∑ i ∈ d.support, d i = l + 1 := by
        simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one]
          using hhom
      have h2 : d.support.card = ∑ i ∈ d.support, d i := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hpos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        have hle : d i ≤ 1 := (MvPolynomial.degreeOf_le_iff.mp (hml i)) d hd
        omega
      omega
    refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩, ?_⟩
    ext i
    rw [Finsupp.finsetSum_apply]
    by_cases hi : i ∈ d.support
    · rcases Finset.mem_image.mp (hsub hi) with ⟨j, _, rfl⟩
      have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      rw [Finset.sum_eq_single j]
      · rw [Finsupp.single_eq_same]
        have hpos : 0 < d (idx j) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        have hle : d (idx j) ≤ 1 := (MvPolynomial.degreeOf_le_iff.mp (hml (idx j))) d hd
        omega
      · intro r _ hr
        exact Finsupp.single_eq_of_ne (fun h => hr (hidx h.symm))
      · intro hnot; exact absurd hjT hnot
    · rw [Finsupp.notMem_support_iff.mp hi]
      exact Finset.sum_eq_zero fun r hr =>
        Finsupp.single_eq_of_ne fun h => hi (h ▸ (Finset.mem_filter.mp hr).2)

/-- Resolution of the Fournier–Korwar conjecture (Section 1): for every `l ≥ 1` and distinct
abscissas `a : Fin (2 * l + 1) → F`, there exists a nonzero homogeneous multilinear polynomial
`p` of degree `l + 1` in `2 * l + 1` variables that `SV^l` fails to hit. -/
theorem fournier_korwar_conjecture {l : ℕ} (hl : 1 ≤ l) {a : Fin (2 * l + 1) → F}
    (ha : Function.Injective a) :
    ∃ p : MvPolynomial (Fin (2 * l + 1)) F,
      p ≠ 0 ∧ p.IsHomogeneous (l + 1) ∧ p.totalDegree = l + 1 ∧ IsMultilinear p ∧
        ¬ svHits a l p := by
  have heq_len : l - 1 + l + 2 = 2 * l + 1 := by omega
  let idx : Fin (l - 1 + l + 2) → Fin (2 * l + 1) := Fin.cast heq_len
  have hidx : Function.Injective idx := fun i j h => by
    have := congrArg Fin.val h
    exact Fin.ext this
  let q : MvPolynomial (Fin (2 * l + 1)) F := evc a (l - 1) l idx
  let invc : Fin (2 * l + 1) → F := fun i => (svRescaleCoeff a i)⁻¹
  let p : MvPolynomial (Fin (2 * l + 1)) F := rescaleHom invc q
  have hsc_ne : ∀ i, svRescaleCoeff a i ≠ 0 := fun i => by
    rw [svRescaleCoeff_apply]
    exact inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (ha h).symm)
  have hround : rescaleHom (svRescaleCoeff a) p = q := by
    have hcomp : (rescaleHom (svRescaleCoeff a)).comp (rescaleHom invc) =
        AlgHom.id F (MvPolynomial (Fin (2 * l + 1)) F) := by
      ext i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, rescaleHom_apply, MvPolynomial.aeval_X,
        map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, invc]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hsc_ne i), map_one, one_mul]
    exact AlgHom.congr_fun hcomp q
  have hp_ne : p ≠ 0 := by
    intro h0
    have hq0 : q = 0 := by rw [← hround, h0, map_zero]
    exact evc_ne_zero_of_injective ha hidx hq0
  have hcoeff_p : ∀ m : Fin (2 * l + 1) →₀ ℕ,
      p.coeff m = (∏ i ∈ m.support, invc i ^ m i) * q.coeff m := by
    intro m
    have heval : p = ∑ d ∈ q.support,
        MvPolynomial.monomial d ((∏ i ∈ d.support, invc i ^ d i) * q.coeff d) := by
      conv_lhs => rw [show p = rescaleHom invc q from rfl, q.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [rescaleHom_apply, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib]
      have hCprod : (∏ i ∈ d.support,
            (MvPolynomial.C (invc i) : MvPolynomial (Fin (2 * l + 1)) F) ^ d i) =
          MvPolynomial.C (∏ i ∈ d.support, invc i ^ d i) := by
        rw [map_prod]; exact Finset.prod_congr rfl fun i _ => (map_pow MvPolynomial.C _ _).symm
      rw [hCprod, ← mul_assoc, mul_comm (MvPolynomial.C (q.coeff d)), ← map_mul,
        MvPolynomial.monomial_eq, Finsupp.prod]
    rw [heval, MvPolynomial.coeff_sum]
    by_cases hm : m ∈ q.support
    · rw [Finset.sum_eq_single m]
      · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
      · intro d _ hne; rw [MvPolynomial.coeff_monomial, ite_eq_right hne]
      · intro hnot; exact absurd hm hnot
    · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]
      exact Finset.sum_eq_zero fun d hd => by
        rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h : d = m => hm (h ▸ hd))]
  have hp_supp_sub : p.support ⊆ q.support := fun m hm => by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [hcoeff_p m] at hm
    exact right_ne_zero_of_mul hm
  have hp_hom : p.IsHomogeneous (l + 1) := by
    intro m hm
    exact prop6_evc_isHomogeneous a (l - 1) l idx
      (MvPolynomial.mem_support_iff.mp (hp_supp_sub (MvPolynomial.mem_support_iff.mpr hm)))
  have hp_ml : IsMultilinear p := fun i =>
    MvPolynomial.degreeOf_le_iff.mpr fun m hm =>
      (MvPolynomial.degreeOf_le_iff.mp
        (prop6_evc_isMultilinear (a := a) (k := l - 1) (l := l) hidx i)) m (hp_supp_sub hm)
  have hp_van : p ∈ svVanishingIdeal a l := by
    rw [lemma23_sv_iff_rfe ha hl p, hround]
    exact claim5_evc_mem_rfeVanishingIdeal a (l - 1) l idx
  have hp_deg : p.totalDegree = l + 1 := by
    apply le_antisymm hp_hom.totalDegree_le
    rcases MvPolynomial.support_nonempty.mpr hp_ne with ⟨d, hd⟩
    have hd_q := hp_supp_sub hd
    have hhom := prop6_evc_isHomogeneous a (l - 1) l idx (MvPolynomial.mem_support_iff.mp hd_q)
    have hsum : ∑ i ∈ d.support, d i = l + 1 := by
      simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using hhom
    have hle : ∑ i ∈ d.support, d i ≤ p.totalDegree :=
      Finset.le_sup (f := fun s : Fin (2 * l + 1) →₀ ℕ => s.sum fun _ c => c) hd
    omega
  exact ⟨p, hp_ne, hp_hom, hp_deg, hp_ml, fun hhit => hhit hp_van⟩

end MinSupportAndFK

/-! ### Minimum Sparseness (`Nat.choose (k + l + 2) (l + 1) ≤ p.support.card`) -/

section MinSparseness

variable {F : Type*} [Field F]

/-- Collect the terms of `p : MvPolynomial (Fin (m + 1)) F` whose degree in variable `i₀` equals
`e`, viewed as a polynomial in the remaining `m` variables `Fin m` via `i₀.succAbove`. -/
@[expose] noncomputable def varSlice {m : ℕ} (i₀ : Fin (m + 1)) (e : ℕ)
    (p : MvPolynomial (Fin (m + 1)) F) : MvPolynomial (Fin m) F :=
  ∑ d ∈ p.support.filter (fun d => d i₀ = e),
    MvPolynomial.monomial (d.comapDomain i₀.succAbove i₀.succAbove_right_injective.injOn)
      (p.coeff d)

/-- Sum expansion of `varSlice`. -/
theorem varSlice_eq_sum {m : ℕ} (i₀ : Fin (m + 1)) (e : ℕ)
    (p : MvPolynomial (Fin (m + 1)) F) :
    varSlice i₀ e p =
      ∑ d ∈ p.support.filter (fun d => d i₀ = e),
        MvPolynomial.monomial (d.comapDomain i₀.succAbove i₀.succAbove_right_injective.injOn)
          (p.coeff d) :=
  rfl

private theorem comapDomain_succAbove_injOn {m : ℕ} (i₀ : Fin (m + 1)) (e : ℕ) :
    Set.InjOn
      (fun d : Fin (m + 1) →₀ ℕ =>
        d.comapDomain i₀.succAbove i₀.succAbove_right_injective.injOn)
      {d | d i₀ = e} := by
  intro d₁ hd₁ d₂ hd₂ heq
  ext i
  by_cases hi : i = i₀
  · subst hi; exact hd₁.trans hd₂.symm
  · rcases Fin.exists_succAbove_eq hi with ⟨j, rfl⟩
    exact congrArg (fun f : Fin m →₀ ℕ => f j) heq

private theorem varSlice_support_card {m : ℕ} (i₀ : Fin (m + 1)) (e : ℕ)
    (p : MvPolynomial (Fin (m + 1)) F) :
    (varSlice i₀ e p).support.card = (p.support.filter (fun d => d i₀ = e)).card := by
  classical
  let S := p.support.filter (fun d => d i₀ = e)
  let φ : (Fin (m + 1) →₀ ℕ) → (Fin m →₀ ℕ) :=
    fun d => d.comapDomain i₀.succAbove i₀.succAbove_right_injective.injOn
  have hinj : Set.InjOn φ S := fun d₁ hd₁ d₂ hd₂ h =>
    comapDomain_succAbove_injOn i₀ e (Finset.mem_filter.mp hd₁).2 (Finset.mem_filter.mp hd₂).2 h
  have hsupp : (varSlice i₀ e p).support = S.image φ := by
    ext u
    rw [MvPolynomial.mem_support_iff, varSlice, MvPolynomial.coeff_sum]
    constructor
    · intro hne
      by_contra hnot
      apply hne
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro hEq
      exact hnot (Finset.mem_image.mpr ⟨d, hd, hEq⟩)
    · intro hu
      rcases Finset.mem_image.mp hu with ⟨d, hd, rfl⟩
      rw [Finset.sum_eq_single d]
      · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
        exact MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hd).1
      · intro d' hd' hne
        rw [MvPolynomial.coeff_monomial, ite_eq_right]
        intro hEq
        exact hne (hinj hd' hd hEq)
      · intro hnot; exact absurd hd hnot
  rw [hsupp, Finset.card_image_of_injOn hinj]

private theorem poly_finset_sum_coeff_cor {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → R[X]) (m : ℕ) : (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Polynomial.coeff_zero]
  | insert a s ha ih => simp only [Finset.sum_insert ha, Polynomial.coeff_add, ih]

private theorem eval₂_varSlice {m : ℕ} {K : Type*} [CommRing K] (φ : F →+* K)
    (i₀ : Fin (m + 1)) (e : ℕ) (p : MvPolynomial (Fin (m + 1)) F) (v : Fin m → K) :
    MvPolynomial.eval₂ φ v (varSlice i₀ e p) =
      ∑ d ∈ p.support.filter (fun d => d i₀ = e),
        φ (p.coeff d) * ∏ j : Fin m, v j ^ d (i₀.succAbove j) := by
  rw [varSlice, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.eval₂_monomial]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

private theorem poly_const_add_X_ne_zero {K : Type*} [Field K] (c : K) :
    (Polynomial.C c + Polynomial.X : K[X]) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : K[X] => f.coeff 1) h
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_zero,
    Nat.one_ne_zero, ↓reduceIte, zero_add] at h1
  exact one_ne_zero h1

private noncomputable def shiftPolyT {K : Type*} [Field K] (f : K[X]) :
    (FractionRing K[X])[X] :=
  f.map (algebraMap K (FractionRing K[X])) +
    Polynomial.C (algebraMap K[X] (FractionRing K[X]) Polynomial.X)

private theorem shiftPolyT_eval_ne_zero {K : Type*} [Field K] (f : K[X]) (x : K) :
    (shiftPolyT f).eval (algebraMap K (FractionRing K[X]) x) ≠ 0 := fun h0 => by
  have heq : algebraMap K[X] (FractionRing K[X]) (Polynomial.C (f.eval x) + Polynomial.X) =
      (shiftPolyT f).eval (algebraMap K (FractionRing K[X]) x) := by
    simp only [shiftPolyT, map_add, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_map_apply]
    rfl
  exact poly_const_add_X_ne_zero _
    (IsFractionRing.injective K[X] (FractionRing K[X]) ((heq.trans h0).trans (map_zero _).symm))

private theorem shiftPolyT_natDegree_le {K : Type*} [Field K] (f : K[X]) :
    (shiftPolyT f).natDegree ≤ f.natDegree := by
  calc (shiftPolyT f).natDegree
      ≤ max (f.map (algebraMap K (FractionRing K[X]))).natDegree
          (Polynomial.C (algebraMap K[X] (FractionRing K[X]) Polynomial.X)).natDegree :=
        Polynomial.natDegree_add_le _ _
    _ ≤ max f.natDegree 0 := by
        rw [Polynomial.natDegree_C]
        exact max_le_max_right 0 Polynomial.natDegree_map_le
    _ = f.natDegree := max_eq_left (Nat.zero_le _)

private theorem poly_eval_zero_cancel_t {m : ℕ} {K : Type*} [Field K] [Algebra F K]
    {a : Fin (m + 1) → F} (i₀ : Fin (m + 1)) (q : MvPolynomial (Fin m) F)
    (g' h' : K[X]) (hh' : ∀ j : Fin m, h'.eval (algebraMap F K (a (i₀.succAbove j))) ≠ 0)
    (s : Fin m → F)
    (hvan :
      let F₁ := FractionRing K[X]
      let φ₁ : F →+* F₁ := (algebraMap K F₁).comp (algebraMap F K)
      let g₁ : F₁[X] := shiftPolyT g'
      let h₁ : F₁[X] := shiftPolyT h'
      MvPolynomial.eval₂ φ₁ (fun j : Fin m =>
        φ₁ (s j) *
          (g₁.eval (φ₁ (a (i₀.succAbove j))) / h₁.eval (φ₁ (a (i₀.succAbove j))))) q = 0) :
    MvPolynomial.aeval (fun j : Fin m =>
      algebraMap F K (s j) *
        (g'.eval (algebraMap F K (a (i₀.succAbove j))) /
          h'.eval (algebraMap F K (a (i₀.succAbove j))))) q = 0 := by
  let F₁ := FractionRing K[X]
  let φ₁ : F →+* F₁ := (algebraMap K F₁).comp (algebraMap F K)
  let g₁ : F₁[X] := shiftPolyT g'
  let h₁ : F₁[X] := shiftPolyT h'
  let D : ℕ := q.totalDegree
  let numP : Fin m → K[X] := fun j =>
    Polynomial.C (algebraMap F K (s j)) *
      (Polynomial.C (g'.eval (algebraMap F K (a (i₀.succAbove j)))) + Polynomial.X)
  let denP : Fin m → K[X] := fun j =>
    Polynomial.C (h'.eval (algebraMap F K (a (i₀.succAbove j)))) + Polynomial.X
  have hden_ne : ∀ j : Fin m, algebraMap K[X] F₁ (denP j) ≠ 0 := fun j h0 =>
    poly_const_add_X_ne_zero _
      (IsFractionRing.injective K[X] F₁ (h0.trans (map_zero _).symm))
  have hnum_eq : ∀ j : Fin m,
      algebraMap K[X] F₁ (numP j) = φ₁ (s j) * g₁.eval (φ₁ (a (i₀.succAbove j))) := fun j => by
    simp only [numP, g₁, shiftPolyT, φ₁, F₁, map_mul, map_add, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_map_apply, RingHom.comp_apply]
    rfl
  have hden_eq : ∀ j : Fin m,
      algebraMap K[X] F₁ (denP j) = h₁.eval (φ₁ (a (i₀.succAbove j))) := fun j => by
    simp only [denP, h₁, shiftPolyT, φ₁, F₁, map_add, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_map_apply, RingHom.comp_apply]
    rfl
  let cleared : K[X] :=
    ∑ d ∈ q.support,
      Polynomial.C (algebraMap F K (q.coeff d)) *
        ∏ j : Fin m, numP j ^ d j * denP j ^ (D - d j)
  have hcleared_F₁ : algebraMap K[X] F₁ cleared = 0 := by
    have hmul0 :
        (∏ j : Fin m, algebraMap K[X] F₁ (denP j) ^ D) *
          (MvPolynomial.eval₂ φ₁ (fun j : Fin m =>
            φ₁ (s j) * (g₁.eval (φ₁ (a (i₀.succAbove j))) /
              h₁.eval (φ₁ (a (i₀.succAbove j))))) q) = 0 := by
      rw [hvan, mul_zero]
    rw [← hmul0]
    conv_rhs => rw [q.as_sum, MvPolynomial.eval₂_sum, Finset.mul_sum]
    simp only [cleared, map_sum, map_mul, map_prod, map_pow]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hd_le : ∀ j : Fin m, d j ≤ D := fun j => by
      calc d j ≤ ∑ i ∈ d.support, d i := by
            by_cases hj : j ∈ d.support
            · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
            · rw [Finsupp.notMem_support_iff.mp hj]; exact Nat.zero_le _
        _ ≤ D := Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ c => c) hd
    have hCeq : algebraMap K[X] F₁ (Polynomial.C (algebraMap F K (q.coeff d))) =
        φ₁ (q.coeff d) := rfl
    rw [hCeq, ← mul_assoc, mul_comm (∏ j : Fin m, algebraMap K[X] F₁ (denP j) ^ D), mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← mul_div_assoc, ← hnum_eq j, ← hden_eq j, div_pow, mul_div_assoc',
      eq_div_iff (pow_ne_zero _ (hden_ne j)), mul_assoc, ← pow_add,
      Nat.sub_add_cancel (hd_le j), mul_comm]
  have hcleared0 : cleared = 0 :=
    IsFractionRing.injective K[X] F₁ (hcleared_F₁.trans (map_zero _).symm)
  have heval0 : cleared.eval 0 = 0 := by rw [hcleared0, Polynomial.eval_zero]
  have hden0_ne : (∏ j : Fin m, h'.eval (algebraMap F K (a (i₀.succAbove j))) ^ D) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero D (hh' j)
  have hprod_eval :
      cleared.eval 0 =
        (∏ j : Fin m, h'.eval (algebraMap F K (a (i₀.succAbove j))) ^ D) *
          MvPolynomial.aeval (fun j : Fin m =>
            algebraMap F K (s j) *
              (g'.eval (algebraMap F K (a (i₀.succAbove j))) /
                h'.eval (algebraMap F K (a (i₀.succAbove j))))) q := by
    have hev_sum : cleared.eval 0 = ∑ d ∈ q.support,
        (Polynomial.C (algebraMap F K (q.coeff d)) *
          ∏ j : Fin m, numP j ^ d j * denP j ^ (D - d j)).eval 0 :=
      map_sum (Polynomial.evalRingHom 0) _ _
    rw [hev_sum]
    conv_rhs => rw [q.as_sum, map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_pow,
      numP, denP, Polynomial.eval_add, Polynomial.eval_X, add_zero]
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hd_le : ∀ j : Fin m, d j ≤ D := fun j => by
      calc d j ≤ ∑ i ∈ d.support, d i := by
            by_cases hj : j ∈ d.support
            · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
            · rw [Finsupp.notMem_support_iff.mp hj]; exact Nat.zero_le _
        _ ≤ D := Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ c => c) hd
    rw [← mul_assoc, mul_comm (∏ j : Fin m, h'.eval (algebraMap F K (a (i₀.succAbove j))) ^ D),
      mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← mul_div_assoc, div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero _ (hh' j)),
      mul_assoc, ← pow_add, Nat.sub_add_cancel (hd_le j), mul_comm]
  rw [hprod_eval] at heval0
  exact (mul_eq_zero.mp heval0).resolve_left hden0_ne

/-- If `p ∈ Van[RFE_l^{k+1}]` and `e_min` is the minimum exponent of variable `i₀` in `p`, then
the rescaled `e_min`-slice of `p` belongs to `Van[RFE_l^k]` on the remaining `m` variables. -/
theorem rfe_zero_slice_mem {m k l e_min : ℕ} {a : Fin (m + 1) → F}
    {p : MvPolynomial (Fin (m + 1)) F} (hp : p ∈ rfeVanishingIdeal a (k + 1) l)
    (i₀ : Fin (m + 1)) (hmin : ∀ d ∈ p.support, e_min ≤ d i₀) :
    rescaleHom (fun j : Fin m => a (i₀.succAbove j) - a i₀) (varSlice i₀ e_min p) ∈
      rfeVanishingIdeal (a ∘ i₀.succAbove) k l := by
  intro K _ _ g' h' hseed'
  rw [aeval_rescaleHom]
  have hh' : ∀ j : Fin m, h'.eval (algebraMap F K (a (i₀.succAbove j))) ≠ 0 := hseed'.2.2
  refine poly_eval_zero_cancel_t i₀ (varSlice i₀ e_min p) g' h' hh'
    (fun j => a (i₀.succAbove j) - a i₀) ?_
  let F₁ := FractionRing K[X]
  let φ₁ : F →+* F₁ := (algebraMap K F₁).comp (algebraMap F K)
  let g₁ : F₁[X] := shiftPolyT g'
  let h₁ : F₁[X] := shiftPolyT h'
  have hg₁_ne : ∀ i : Fin (m + 1), g₁.eval (φ₁ (a i)) ≠ 0 := fun i =>
    shiftPolyT_eval_ne_zero g' (algebraMap F K (a i))
  have hh₁_ne : ∀ i : Fin (m + 1), h₁.eval (φ₁ (a i)) ≠ 0 := fun i =>
    shiftPolyT_eval_ne_zero h' (algebraMap F K (a i))
  let F₂ := FractionRing F₁[X]
  let φ₂ : F →+* F₂ := (algebraMap F₁ F₂).comp φ₁
  let algFF₂ : Algebra F F₂ := φ₂.toAlgebra
  have halg₂ : ∀ x : F, @algebraMap F F₂ _ _ algFF₂ x = φ₂ x := fun x =>
    RingHom.congr_fun (RingHom.algebraMap_toAlgebra φ₂) x
  let u : F₂ := algebraMap F₁[X] F₂ Polynomial.X
  let linU : F₂[X] := Polynomial.X - Polynomial.C (φ₂ (a i₀)) + Polynomial.C u
  let g₂ : F₂[X] := linU * g₁.map (algebraMap F₁ F₂)
  let h₂ : F₂[X] := h₁.map (algebraMap F₁ F₂)
  have hseed₂ : @IsRFESeed F _ _ F₂ _ algFF₂ a (k + 1) l g₂ h₂ := by
    refine ⟨?_, ?_, ?_⟩
    · have hlin_deg : linU.natDegree ≤ 1 := by
        calc linU.natDegree
            ≤ max (Polynomial.X - Polynomial.C (φ₂ (a i₀))).natDegree
                (Polynomial.C u).natDegree := Polynomial.natDegree_add_le _ _
          _ ≤ max (max Polynomial.X.natDegree
                (Polynomial.C (φ₂ (a i₀))).natDegree) 0 := by
              rw [Polynomial.natDegree_C]
              exact max_le_max_right 0 (Polynomial.natDegree_sub_le _ _)
          _ ≤ 1 := by rw [Polynomial.natDegree_X, Polynomial.natDegree_C]; omega
      have hg₁_deg : g₁.natDegree ≤ k := (shiftPolyT_natDegree_le g').trans hseed'.1
      calc g₂.natDegree
          ≤ linU.natDegree + (g₁.map (algebraMap F₁ F₂)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 1 + g₁.natDegree := Nat.add_le_add hlin_deg Polynomial.natDegree_map_le
        _ ≤ k + 1 := by omega
    · exact Polynomial.natDegree_map_le.trans ((shiftPolyT_natDegree_le h').trans hseed'.2.1)
    · intro i
      have hev : h₂.eval (@algebraMap F F₂ _ _ algFF₂ (a i)) =
          algebraMap F₁ F₂ (h₁.eval (φ₁ (a i))) := by
        rw [halg₂]
        simp only [h₂, φ₂, RingHom.comp_apply, Polynomial.eval_map_apply]
      rw [hev]
      exact (map_ne_zero_iff _ (RingHom.injective (algebraMap F₁ F₂))).mpr (hh₁_ne i)
  have hvan₂ : MvPolynomial.eval₂ φ₂ (@rfePoint F _ _ F₂ _ algFF₂ a g₂ h₂) p = 0 := by
    have h := @hp F₂ _ algFF₂ g₂ h₂ hseed₂
    rw [MvPolynomial.aeval_def, RingHom.algebraMap_toAlgebra φ₂] at h
    exact h
  let cF₁ : Fin (m + 1) → F₁ := fun i => g₁.eval (φ₁ (a i)) / h₁.eval (φ₁ (a i))
  let ptU : Fin (m + 1) → F₁[X] := fun i =>
    (Polynomial.C (φ₁ (a i) - φ₁ (a i₀)) + Polynomial.X) * Polynomial.C (cF₁ i)
  have hptU_eq : ∀ i : Fin (m + 1),
      algebraMap F₁[X] F₂ (ptU i) = @rfePoint F _ _ F₂ _ algFF₂ a g₂ h₂ i := fun i => by
    simp only [ptU, rfePoint_apply, g₂, h₂, linU, cF₁, u, halg₂, map_mul, map_add, map_sub,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, φ₂, RingHom.comp_apply, Polynomial.eval_map_apply]
    have hmap_div : algebraMap F₁[X] F₂ (Polynomial.C (g₁.eval (φ₁ (a i)) / h₁.eval (φ₁ (a i)))) =
        algebraMap F₁ F₂ (g₁.eval (φ₁ (a i))) / algebraMap F₁ F₂ (h₁.eval (φ₁ (a i))) := by
      rw [← map_div₀ (algebraMap F₁ F₂)]; rfl
    rw [hmap_div, mul_div_assoc]; rfl
  let φ₁X : F →+* F₁[X] := Polynomial.C.comp φ₁
  have hcomp_F₂ :
      algebraMap F₁[X] F₂ (MvPolynomial.eval₂ φ₁X ptU p) =
        MvPolynomial.eval₂ φ₂ (@rfePoint F _ _ F₂ _ algFF₂ a g₂ h₂) p := by
    rw [MvPolynomial.hom_eval₂]
    have hhom : (algebraMap F₁[X] F₂).comp φ₁X = φ₂ := by ext r; rfl
    rw [hhom, funext hptU_eq]
  have hpU0 : MvPolynomial.eval₂ φ₁X ptU p = 0 :=
    IsFractionRing.injective F₁[X] F₂ (hcomp_F₂.trans (hvan₂.trans (map_zero _).symm))
  have hcoeff0 : (MvPolynomial.eval₂ φ₁X ptU p).coeff e_min = 0 := by
    rw [hpU0, Polynomial.coeff_zero]
  have hptU_i₀ : ptU i₀ = Polynomial.X * Polynomial.C (cF₁ i₀) := by
    simp only [ptU, sub_self, map_zero, zero_add]
  have hcoeff_expand :
      (MvPolynomial.eval₂ φ₁X ptU p).coeff e_min =
        cF₁ i₀ ^ e_min *
          MvPolynomial.eval₂ φ₁ (fun j : Fin m =>
            φ₁ (a (i₀.succAbove j) - a i₀) * cF₁ (i₀.succAbove j))
            (varSlice i₀ e_min p) := by
    conv_lhs => rw [p.as_sum, MvPolynomial.eval₂_sum]
    rw [poly_finset_sum_coeff_cor, eval₂_varSlice, Finset.mul_sum]
    have hfilt_eq :
        ∑ d ∈ p.support, (MvPolynomial.eval₂ φ₁X ptU (MvPolynomial.monomial d (p.coeff d))).coeff
            e_min =
        ∑ d ∈ p.support.filter (fun d => d i₀ = e_min),
          (MvPolynomial.eval₂ φ₁X ptU (MvPolynomial.monomial d (p.coeff d))).coeff e_min := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
      have hne : d i₀ ≠ e_min := fun h => hnot (Finset.mem_filter.mpr ⟨hd, h⟩)
      have hgt : e_min < d i₀ := lt_of_le_of_ne (hmin d hd) (Ne.symm hne)
      rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_succAbove _ i₀, hptU_i₀, mul_pow]
      have hshift :
          φ₁X (p.coeff d) * (Polynomial.X ^ d i₀ * Polynomial.C (cF₁ i₀) ^ d i₀ *
            ∏ j : Fin m, ptU (i₀.succAbove j) ^ d (i₀.succAbove j)) =
          Polynomial.X ^ d i₀ * (φ₁X (p.coeff d) * Polynomial.C (cF₁ i₀) ^ d i₀ *
            ∏ j : Fin m, ptU (i₀.succAbove j) ^ d (i₀.succAbove j)) := by ring
      rw [hshift, Polynomial.coeff_X_pow_mul', ite_eq_right (not_le.mpr hgt)]
    rw [hfilt_eq]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdi₀ : d i₀ = e_min := (Finset.mem_filter.mp hd).2
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_succAbove _ i₀, hptU_i₀, hdi₀, mul_pow, ← Polynomial.C_pow]
    have hshift :
        φ₁X (p.coeff d) * (Polynomial.X ^ e_min * Polynomial.C (cF₁ i₀ ^ e_min) *
          ∏ j : Fin m, ptU (i₀.succAbove j) ^ d (i₀.succAbove j)) =
        Polynomial.X ^ e_min * (Polynomial.C (φ₁ (p.coeff d) * cF₁ i₀ ^ e_min) *
          ∏ j : Fin m, ptU (i₀.succAbove j) ^ d (i₀.succAbove j)) := by
      have hC : φ₁X (p.coeff d) = Polynomial.C (φ₁ (p.coeff d)) := rfl
      rw [hC, Polynomial.C_mul]; ring
    rw [hshift, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod]
    have hprod_eval :
        (∏ j : Fin m, (ptU (i₀.succAbove j) ^ d (i₀.succAbove j)).eval 0) =
          ∏ j : Fin m, (φ₁ (a (i₀.succAbove j) - a i₀) * cF₁ (i₀.succAbove j)) ^
            d (i₀.succAbove j) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [ptU, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, add_zero, map_sub]
    rw [hprod_eval]; ring
  rw [hcoeff_expand] at hcoeff0
  have hc₀_ne : cF₁ i₀ ^ e_min ≠ 0 :=
    pow_ne_zero e_min (div_ne_zero (hg₁_ne i₀) (hh₁_ne i₀))
  have hres := (mul_eq_zero.mp hcoeff0).resolve_left hc₀_ne
  simpa only [cF₁] using hres

/-- If `p ∈ Van[RFE_{l+1}^k]` and `e_max` is the maximum exponent of variable `i₀` in `p`, then
the rescaled `e_max`-slice of `p` belongs to `Van[RFE_l^k]` on the remaining `m` variables. -/
theorem rfe_pole_slice_mem {m k l e_max : ℕ} {a : Fin (m + 1) → F}
    (ha : Function.Injective a) {p : MvPolynomial (Fin (m + 1)) F}
    (hp : p ∈ rfeVanishingIdeal a k (l + 1)) (i₀ : Fin (m + 1))
    (hmax : ∀ d ∈ p.support, d i₀ ≤ e_max) :
    rescaleHom (fun j : Fin m => (a (i₀.succAbove j) - a i₀)⁻¹) (varSlice i₀ e_max p) ∈
      rfeVanishingIdeal (a ∘ i₀.succAbove) k l := by
  intro K _ _ g' h' hseed'
  rw [aeval_rescaleHom]
  have hh' : ∀ j : Fin m, h'.eval (algebraMap F K (a (i₀.succAbove j))) ≠ 0 := hseed'.2.2
  refine poly_eval_zero_cancel_t i₀ (varSlice i₀ e_max p) g' h' hh'
    (fun j => (a (i₀.succAbove j) - a i₀)⁻¹) ?_
  let F₁ := FractionRing K[X]
  let φ₁ : F →+* F₁ := (algebraMap K F₁).comp (algebraMap F K)
  let g₁ : F₁[X] := shiftPolyT g'
  let h₁ : F₁[X] := shiftPolyT h'
  have hg₁_ne : ∀ i : Fin (m + 1), g₁.eval (φ₁ (a i)) ≠ 0 := fun i =>
    shiftPolyT_eval_ne_zero g' (algebraMap F K (a i))
  have hh₁_ne : ∀ i : Fin (m + 1), h₁.eval (φ₁ (a i)) ≠ 0 := fun i =>
    shiftPolyT_eval_ne_zero h' (algebraMap F K (a i))
  let F₂ := FractionRing F₁[X]
  let φ₂ : F →+* F₂ := (algebraMap F₁ F₂).comp φ₁
  let algFF₂ : Algebra F F₂ := φ₂.toAlgebra
  have halg₂ : ∀ x : F, @algebraMap F F₂ _ _ algFF₂ x = φ₂ x := fun x =>
    RingHom.congr_fun (RingHom.algebraMap_toAlgebra φ₂) x
  let u : F₂ := algebraMap F₁[X] F₂ Polynomial.X
  let linU : F₂[X] := Polynomial.X - Polynomial.C (φ₂ (a i₀)) + Polynomial.C u
  let g₂ : F₂[X] := g₁.map (algebraMap F₁ F₂)
  let h₂ : F₂[X] := linU * h₁.map (algebraMap F₁ F₂)
  have hlin_eval_ne : ∀ i : Fin (m + 1), linU.eval (φ₂ (a i)) ≠ 0 := fun i h0 => by
    have heq : algebraMap F₁[X] F₂ (Polynomial.C (φ₁ (a i) - φ₁ (a i₀)) + Polynomial.X) =
        linU.eval (φ₂ (a i)) := by
      simp only [linU, u, φ₂, map_add, map_sub, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, RingHom.comp_apply]
      rfl
    exact poly_const_add_X_ne_zero _
      (IsFractionRing.injective F₁[X] F₂ ((heq.trans h0).trans (map_zero _).symm))
  have hseed₂ : @IsRFESeed F _ _ F₂ _ algFF₂ a k (l + 1) g₂ h₂ := by
    refine ⟨?_, ?_, ?_⟩
    · exact Polynomial.natDegree_map_le.trans ((shiftPolyT_natDegree_le g').trans hseed'.1)
    · have hlin_deg : linU.natDegree ≤ 1 := by
        calc linU.natDegree
            ≤ max (Polynomial.X - Polynomial.C (φ₂ (a i₀))).natDegree
                (Polynomial.C u).natDegree := Polynomial.natDegree_add_le _ _
          _ ≤ max (max Polynomial.X.natDegree
                (Polynomial.C (φ₂ (a i₀))).natDegree) 0 := by
              rw [Polynomial.natDegree_C]
              exact max_le_max_right 0 (Polynomial.natDegree_sub_le _ _)
          _ ≤ 1 := by rw [Polynomial.natDegree_X, Polynomial.natDegree_C]; omega
      have hh₁_deg : h₁.natDegree ≤ l := (shiftPolyT_natDegree_le h').trans hseed'.2.1
      calc h₂.natDegree
          ≤ linU.natDegree + (h₁.map (algebraMap F₁ F₂)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 1 + h₁.natDegree := Nat.add_le_add hlin_deg Polynomial.natDegree_map_le
        _ ≤ l + 1 := by omega
    · intro i
      rw [Polynomial.eval_mul, halg₂]
      refine mul_ne_zero (hlin_eval_ne i) ?_
      have hev : (h₁.map (algebraMap F₁ F₂)).eval (φ₂ (a i)) =
          algebraMap F₁ F₂ (h₁.eval (φ₁ (a i))) := by
        simp only [φ₂, RingHom.comp_apply, Polynomial.eval_map_apply]
      rw [hev]
      exact (map_ne_zero_iff _ (RingHom.injective (algebraMap F₁ F₂))).mpr (hh₁_ne i)
  have hvan₂ : MvPolynomial.eval₂ φ₂ (@rfePoint F _ _ F₂ _ algFF₂ a g₂ h₂) p = 0 := by
    have h := @hp F₂ _ algFF₂ g₂ h₂ hseed₂
    rw [MvPolynomial.aeval_def, RingHom.algebraMap_toAlgebra φ₂] at h
    exact h
  let cF₁ : Fin (m + 1) → F₁ := fun i => g₁.eval (φ₁ (a i)) / h₁.eval (φ₁ (a i))
  let D : ℕ := p.totalDegree
  let linP : Fin m → F₁[X] := fun j =>
    Polynomial.C (φ₁ (a (i₀.succAbove j) - a i₀)) + Polynomial.X
  let clearedU : F₁[X] :=
    ∑ d ∈ p.support,
      Polynomial.C (φ₁ (p.coeff d) * cF₁ i₀ ^ d i₀) * Polynomial.X ^ (e_max - d i₀) *
        ∏ j : Fin m,
          Polynomial.C (cF₁ (i₀.succAbove j) ^ d (i₀.succAbove j)) *
            linP j ^ (D - d (i₀.succAbove j))
  have hclearedU_F₂ : algebraMap F₁[X] F₂ clearedU = 0 := by
    have hmul0 :
        (u ^ e_max * ∏ j : Fin m, algebraMap F₁[X] F₂ (linP j) ^ D) *
          (MvPolynomial.eval₂ φ₂ (@rfePoint F _ _ F₂ _ algFF₂ a g₂ h₂) p) = 0 := by
      rw [hvan₂, mul_zero]
    rw [← hmul0]
    conv_rhs => rw [p.as_sum, MvPolynomial.eval₂_sum, Finset.mul_sum]
    simp only [clearedU, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_succAbove _ i₀]
    have hu_ne : u ≠ 0 := fun h0 =>
      Polynomial.X_ne_zero (IsFractionRing.injective F₁[X] F₂ (h0.trans (map_zero _).symm))
    have hlinP_ne : ∀ j : Fin m, algebraMap F₁[X] F₂ (linP j) ≠ 0 := fun j h0 =>
      poly_const_add_X_ne_zero _
        (IsFractionRing.injective F₁[X] F₂ (h0.trans (map_zero _).symm))
    have hrfe_i₀ : @rfePoint F _ _ F₂ _ algFF₂ a g₂ h₂ i₀ = algebraMap F₁ F₂ (cF₁ i₀) / u := by
      simp only [rfePoint_apply, g₂, h₂, linU, cF₁, u, halg₂, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, φ₂,
        RingHom.comp_apply, Polynomial.eval_map_apply, sub_self, zero_add]
      rw [map_div₀, div_div, mul_comm u]
    have hrfe_j : ∀ j : Fin m,
        @rfePoint F _ _ F₂ _ algFF₂ a g₂ h₂ (i₀.succAbove j) =
          algebraMap F₁ F₂ (cF₁ (i₀.succAbove j)) / algebraMap F₁[X] F₂ (linP j) := fun j => by
      simp only [rfePoint_apply, g₂, h₂, linU, linP, cF₁, u, halg₂, map_add, map_sub,
        Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, φ₂, RingHom.comp_apply, Polynomial.eval_map_apply]
      rw [map_div₀, div_div]
      congr 1
      have hC1 : ∀ x : F₁, algebraMap F₁[X] F₂ (Polynomial.C x) = algebraMap F₁ F₂ x :=
        fun _ => rfl
      simp only [hC1]
      exact mul_comm _ _
    have hd_le_max : d i₀ ≤ e_max := hmax d hd
    have hd_le_D : ∀ j : Fin m, d (i₀.succAbove j) ≤ D := fun j => by
      calc d (i₀.succAbove j) ≤ ∑ i ∈ d.support, d i := by
            by_cases hj : i₀.succAbove j ∈ d.support
            · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
            · rw [Finsupp.notMem_support_iff.mp hj]; exact Nat.zero_le _
        _ ≤ D := Finset.le_sup (f := fun s : Fin (m + 1) →₀ ℕ => s.sum fun _ c => c) hd
    have hleft_i₀ :
        u ^ (e_max - d i₀) * algebraMap F₁ F₂ (cF₁ i₀) ^ d i₀ =
          u ^ e_max * (@rfePoint F _ _ F₂ _ algFF₂ a g₂ h₂ i₀) ^ d i₀ := by
      rw [hrfe_i₀, div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero _ hu_ne),
        mul_right_comm, ← pow_add, Nat.sub_add_cancel hd_le_max, mul_comm]
    have hprod_j :
        (∏ j : Fin m, algebraMap F₁ F₂ (cF₁ (i₀.succAbove j)) ^ d (i₀.succAbove j) *
            algebraMap F₁[X] F₂ (linP j) ^ (D - d (i₀.succAbove j))) =
          (∏ j : Fin m, algebraMap F₁[X] F₂ (linP j) ^ D) *
            ∏ j : Fin m, (@rfePoint F _ _ F₂ _ algFF₂ a g₂ h₂ (i₀.succAbove j)) ^
              d (i₀.succAbove j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hrfe_j j, div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero _ (hlinP_ne j)),
        mul_assoc, ← pow_add, Nat.sub_add_cancel (hd_le_D j), mul_comm]
    have hmap_term :
        algebraMap F₁[X] F₂
          (Polynomial.C (φ₁ (p.coeff d) * cF₁ i₀ ^ d i₀) * Polynomial.X ^ (e_max - d i₀) *
            ∏ j : Fin m,
              Polynomial.C (cF₁ (i₀.succAbove j) ^ d (i₀.succAbove j)) *
                linP j ^ (D - d (i₀.succAbove j))) =
        φ₂ (p.coeff d) * (u ^ (e_max - d i₀) * algebraMap F₁ F₂ (cF₁ i₀) ^ d i₀) *
          ∏ j : Fin m, algebraMap F₁ F₂ (cF₁ (i₀.succAbove j)) ^ d (i₀.succAbove j) *
            algebraMap F₁[X] F₂ (linP j) ^ (D - d (i₀.succAbove j)) := by
      simp only [map_mul, map_pow, map_prod, u]
      have hC1 : ∀ x : F₁, algebraMap F₁[X] F₂ (Polynomial.C x) = algebraMap F₁ F₂ x :=
        fun _ => rfl
      simp only [hC1]
      have hC2 : algebraMap F₁ F₂ (φ₁ (p.coeff d)) = φ₂ (p.coeff d) := rfl
      rw [hC2]; ring
    rw [hmap_term, hleft_i₀, hprod_j]; ring
  have hclearedU0 : clearedU = 0 :=
    IsFractionRing.injective F₁[X] F₂ (hclearedU_F₂.trans (map_zero _).symm)
  have heval0 : clearedU.eval 0 = 0 := by rw [hclearedU0, Polynomial.eval_zero]
  have hdiff_ne : ∀ j : Fin m, φ₁ (a (i₀.succAbove j) - a i₀) ≠ 0 := fun j =>
    (map_ne_zero_iff _ (RingHom.injective φ₁)).mpr
      (sub_ne_zero.mpr fun h => Fin.succAbove_ne i₀ j (ha h))
  have hfac_ne :
      cF₁ i₀ ^ e_max * (∏ j : Fin m, φ₁ (a (i₀.succAbove j) - a i₀) ^ D) ≠ 0 :=
    mul_ne_zero (pow_ne_zero e_max (div_ne_zero (hg₁_ne i₀) (hh₁_ne i₀)))
      (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero D (hdiff_ne j))
  have heval_expand :
      clearedU.eval 0 =
        (cF₁ i₀ ^ e_max * ∏ j : Fin m, φ₁ (a (i₀.succAbove j) - a i₀) ^ D) *
          MvPolynomial.eval₂ φ₁ (fun j : Fin m =>
            φ₁ (a (i₀.succAbove j) - a i₀)⁻¹ * cF₁ (i₀.succAbove j))
            (varSlice i₀ e_max p) := by
    have hev_sum : clearedU.eval 0 = ∑ d ∈ p.support,
        (Polynomial.C (φ₁ (p.coeff d) * cF₁ i₀ ^ d i₀) * Polynomial.X ^ (e_max - d i₀) *
          ∏ j : Fin m,
            Polynomial.C (cF₁ (i₀.succAbove j) ^ d (i₀.succAbove j)) *
              linP j ^ (D - d (i₀.succAbove j))).eval 0 :=
      map_sum (Polynomial.evalRingHom 0) _ _
    rw [hev_sum, eval₂_varSlice, Finset.mul_sum]
    have hfilt_eq :
        ∑ d ∈ p.support,
          (Polynomial.C (φ₁ (p.coeff d) * cF₁ i₀ ^ d i₀) * Polynomial.X ^ (e_max - d i₀) *
            ∏ j : Fin m,
              Polynomial.C (cF₁ (i₀.succAbove j) ^ d (i₀.succAbove j)) *
                linP j ^ (D - d (i₀.succAbove j))).eval 0 =
        ∑ d ∈ p.support.filter (fun d => d i₀ = e_max),
          (Polynomial.C (φ₁ (p.coeff d) * cF₁ i₀ ^ d i₀) * Polynomial.X ^ (e_max - d i₀) *
            ∏ j : Fin m,
              Polynomial.C (cF₁ (i₀.succAbove j) ^ d (i₀.succAbove j)) *
                linP j ^ (D - d (i₀.succAbove j))).eval 0 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
      have hne : d i₀ ≠ e_max := fun h => hnot (Finset.mem_filter.mpr ⟨hd, h⟩)
      have hpos : 0 < e_max - d i₀ := by have := hmax d hd; omega
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow (Nat.ne_of_gt hpos), mul_zero, zero_mul]
    rw [hfilt_eq]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdi₀ : d i₀ = e_max := (Finset.mem_filter.mp hd).2
    have hd_supp : d ∈ p.support := (Finset.mem_filter.mp hd).1
    have hd_le_D : ∀ j : Fin m, d (i₀.succAbove j) ≤ D := fun j => by
      calc d (i₀.succAbove j) ≤ ∑ i ∈ d.support, d i := by
            by_cases hj : i₀.succAbove j ∈ d.support
            · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
            · rw [Finsupp.notMem_support_iff.mp hj]; exact Nat.zero_le _
        _ ≤ D := Finset.le_sup (f := fun s : Fin (m + 1) →₀ ℕ => s.sum fun _ c => c) hd_supp
    simp only [hdi₀, Nat.sub_self, pow_zero, mul_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_pow, linP, Polynomial.eval_add, Polynomial.eval_X,
      add_zero]
    have hprod_eq :
        (∏ j : Fin m, φ₁ (a (i₀.succAbove j) - a i₀) ^ D) *
          (∏ j : Fin m,
            (φ₁ (a (i₀.succAbove j) - a i₀)⁻¹ * cF₁ (i₀.succAbove j)) ^ d (i₀.succAbove j)) =
        ∏ j : Fin m, cF₁ (i₀.succAbove j) ^ d (i₀.succAbove j) *
          φ₁ (a (i₀.succAbove j) - a i₀) ^ (D - d (i₀.succAbove j)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [mul_pow, map_inv₀, inv_pow]
      have hpow_sub :
          (φ₁ (a (i₀.succAbove j) - a i₀)) ^ d (i₀.succAbove j) *
            (φ₁ (a (i₀.succAbove j) - a i₀)) ^ (D - d (i₀.succAbove j)) =
          (φ₁ (a (i₀.succAbove j) - a i₀)) ^ D := by
        rw [← pow_add, Nat.add_sub_cancel' (hd_le_D j)]
      rw [← hpow_sub]
      have hne : φ₁ (a (i₀.succAbove j) - a i₀) ^ d (i₀.succAbove j) ≠ 0 :=
        pow_ne_zero _ (hdiff_ne j)
      calc φ₁ (a (i₀.succAbove j) - a i₀) ^ d (i₀.succAbove j) *
            φ₁ (a (i₀.succAbove j) - a i₀) ^ (D - d (i₀.succAbove j)) *
            ((φ₁ (a (i₀.succAbove j) - a i₀) ^ d (i₀.succAbove j))⁻¹ *
              cF₁ (i₀.succAbove j) ^ d (i₀.succAbove j))
          = (φ₁ (a (i₀.succAbove j) - a i₀) ^ d (i₀.succAbove j) *
              (φ₁ (a (i₀.succAbove j) - a i₀) ^ d (i₀.succAbove j))⁻¹) *
            (cF₁ (i₀.succAbove j) ^ d (i₀.succAbove j) *
              φ₁ (a (i₀.succAbove j) - a i₀) ^ (D - d (i₀.succAbove j))) := by ring
        _ = cF₁ (i₀.succAbove j) ^ d (i₀.succAbove j) *
              φ₁ (a (i₀.succAbove j) - a i₀) ^ (D - d (i₀.succAbove j)) := by
            rw [mul_inv_cancel₀ hne, one_mul]
    calc φ₁ (p.coeff d) * cF₁ i₀ ^ e_max *
            ∏ j : Fin m, cF₁ (i₀.succAbove j) ^ d (i₀.succAbove j) *
              φ₁ (a (i₀.succAbove j) - a i₀) ^ (D - d (i₀.succAbove j))
        = cF₁ i₀ ^ e_max * φ₁ (p.coeff d) *
            ((∏ j : Fin m, φ₁ (a (i₀.succAbove j) - a i₀) ^ D) *
              ∏ j : Fin m,
                (φ₁ (a (i₀.succAbove j) - a i₀)⁻¹ * cF₁ (i₀.succAbove j)) ^
                  d (i₀.succAbove j)) := by rw [hprod_eq]; ring
      _ = _ := by ring
  rw [heval_expand] at heval0
  have hres := (mul_eq_zero.mp heval0).resolve_left hfac_ne
  simpa only [cF₁] using hres

private theorem support_card_ge_two_of_mem_rfe {n k l : ℕ} {a : Fin n → F}
    {p : MvPolynomial (Fin n) F} (hp_ne : p ≠ 0) (hp : p ∈ rfeVanishingIdeal a k l) :
    2 ≤ p.support.card := by
  by_contra hlt
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp_ne
  have hcard1 : p.support.card = 1 := by
    have hpos := Finset.card_pos.mpr hne
    omega
  rcases Finset.card_eq_one.mp hcard1 with ⟨m, hm⟩
  have hseed1 : IsRFESeed a k l (1 : F[X]) (1 : F[X]) :=
    ⟨by rw [Polynomial.natDegree_one]; exact Nat.zero_le k,
      by rw [Polynomial.natDegree_one]; exact Nat.zero_le l,
      fun _ => by rw [Polynomial.eval_one]; exact one_ne_zero⟩
  have hvan1 := hp F 1 1 hseed1
  have hrfe1 : rfePoint a (1 : F[X]) (1 : F[X]) = fun _ => (1 : F) := by
    ext i; simp only [rfePoint_apply, Polynomial.eval_one, div_one]
  rw [hrfe1, p.as_sum, hm, Finset.sum_singleton, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)] at hvan1
  simp only [one_pow, Finset.prod_const_one, mul_one, Algebra.algebraMap_self,
    RingHom.id_apply] at hvan1
  exact MvPolynomial.mem_support_iff.mp (hm ▸ Finset.mem_singleton_self m) hvan1

private theorem min_sparseness_aux :
    ∀ s : ℕ, ∀ k l n : ℕ, k + l = s → ∀ {a : Fin n → F}, Function.Injective a →
      ∀ {p : MvPolynomial (Fin n) F}, p ≠ 0 → p ∈ rfeVanishingIdeal a k l →
        Nat.choose (k + l + 2) (l + 1) ≤ p.support.card := by
  intro s
  induction s with
  | zero =>
    intro k l n hkl a _ p hp_ne hp
    have hk0 : k = 0 := by omega
    have hl0 : l = 0 := by omega
    subst hk0; subst hl0
    simpa only [Nat.zero_add, Nat.choose_succ_self_right] using
      support_card_ge_two_of_mem_rfe hp_ne hp
  | succ s ih =>
    intro k l n hkl a ha p hp_ne hp
    have hcard2 : 2 ≤ p.support.card := support_card_ge_two_of_mem_rfe hp_ne hp
    have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp_ne
    rcases Finset.one_lt_card.mp (by omega : 1 < p.support.card) with ⟨d₁, hd₁, d₂, hd₂, hdne⟩
    have hex_i : ∃ i : Fin n, d₁ i ≠ d₂ i := by
      by_contra hall
      push Not at hall
      exact hdne (Finsupp.ext hall)
    rcases hex_i with ⟨i₀, hi₀⟩
    cases n with
    | zero => exact Fin.elim0 i₀
    | succ m =>
      let e_min := p.support.inf' hne fun d => d i₀
      let e_max := p.support.sup' hne fun d => d i₀
      have hmin : ∀ d ∈ p.support, e_min ≤ d i₀ :=
        fun d hd => Finset.inf'_le (fun d : Fin (m + 1) →₀ ℕ => d i₀) hd
      have hmax : ∀ d ∈ p.support, d i₀ ≤ e_max :=
        fun d hd => Finset.le_sup' (fun d : Fin (m + 1) →₀ ℕ => d i₀) hd
      have hlt_minmax : e_min < e_max := by
        have h1 : e_min ≤ d₁ i₀ := hmin d₁ hd₁
        have h2 : e_min ≤ d₂ i₀ := hmin d₂ hd₂
        have h3 : d₁ i₀ ≤ e_max := hmax d₁ hd₁
        have h4 : d₂ i₀ ≤ e_max := hmax d₂ hd₂
        omega
      let S_min := p.support.filter fun d => d i₀ = e_min
      let S_max := p.support.filter fun d => d i₀ = e_max
      have hSmin_ne : S_min.Nonempty := by
        rcases Finset.exists_mem_eq_inf' hne (fun d => d i₀) with ⟨d, hd, hde⟩
        exact ⟨d, Finset.mem_filter.mpr ⟨hd, hde.symm⟩⟩
      have hSmax_ne : S_max.Nonempty := by
        rcases Finset.exists_mem_eq_sup' hne (fun d => d i₀) with ⟨d, hd, hde⟩
        exact ⟨d, Finset.mem_filter.mpr ⟨hd, hde.symm⟩⟩
      have hdisj : Disjoint S_min S_max := Finset.disjoint_left.mpr fun d h1 h2 => by
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        omega
      have hsum_le : S_min.card + S_max.card ≤ p.support.card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
      have ha' : Function.Injective (a ∘ i₀.succAbove) :=
        ha.comp i₀.succAbove_right_injective
      have hdiff_ne : ∀ j : Fin m, a (i₀.succAbove j) - a i₀ ≠ 0 := fun j =>
        sub_ne_zero.mpr fun h => Fin.succAbove_ne i₀ j (ha h)
      have hrescale_card : ∀ (c : Fin m → F) (_ : ∀ j, c j ≠ 0) (q : MvPolynomial (Fin m) F),
          (rescaleHom c q).support.card = q.support.card := by
        intro c hc q
        have hcoeff : ∀ u : Fin m →₀ ℕ,
            (rescaleHom c q).coeff u = (∏ j ∈ u.support, c j ^ u j) * q.coeff u := by
          intro u
          have heq : rescaleHom c q = ∑ d ∈ q.support,
              MvPolynomial.monomial d ((∏ j ∈ d.support, c j ^ d j) * q.coeff d) := by
            conv_lhs => rw [q.as_sum]
            rw [map_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [rescaleHom_apply, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
              Finsupp.prod]
            simp_rw [mul_pow]
            rw [Finset.prod_mul_distrib]
            have hCprod : (∏ j ∈ d.support,
                  (MvPolynomial.C (c j) : MvPolynomial (Fin m) F) ^ d j) =
                MvPolynomial.C (∏ j ∈ d.support, c j ^ d j) := by
              rw [map_prod]
              exact Finset.prod_congr rfl fun j _ => (map_pow MvPolynomial.C _ _).symm
            rw [hCprod, ← mul_assoc, mul_comm (MvPolynomial.C (q.coeff d)), ← map_mul,
              MvPolynomial.monomial_eq, Finsupp.prod]
          rw [heq, MvPolynomial.coeff_sum]
          by_cases hu : u ∈ q.support
          · rw [Finset.sum_eq_single u]
            · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
            · intro d _ hne; rw [MvPolynomial.coeff_monomial, ite_eq_right hne]
            · intro hnot; exact absurd hu hnot
          · rw [MvPolynomial.notMem_support_iff.mp hu, mul_zero]
            exact Finset.sum_eq_zero fun d hd => by
              rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h : d = u => hu (h ▸ hd))]
        have hsupp_eq : (rescaleHom c q).support = q.support := by
          ext u
          simp only [MvPolynomial.mem_support_iff, hcoeff u, mul_ne_zero_iff]
          have hprod_ne : (∏ j ∈ u.support, c j ^ u j) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hc j)
          exact ⟨fun h => h.2, fun h => ⟨hprod_ne, h⟩⟩
        rw [hsupp_eq]
      have hmin_bound : ∀ k', k = k' + 1 →
          Nat.choose (k' + l + 2) (l + 1) ≤ S_min.card := by
        intro k' hk'
        subst hk'
        let q := rescaleHom (fun j : Fin m => a (i₀.succAbove j) - a i₀) (varSlice i₀ e_min p)
        have hq_card : q.support.card = S_min.card := by
          rw [hrescale_card _ hdiff_ne, varSlice_support_card]
        have hq_ne : q ≠ 0 := by
          intro h0
          have hc0 : S_min.card = 0 := by rw [← hq_card, h0, MvPolynomial.support_zero]; rfl
          exact Finset.card_ne_zero.mpr hSmin_ne hc0
        have hq_mem := rfe_zero_slice_mem hp i₀ hmin
        rw [← hq_card]
        exact ih k' l m (by omega) ha' hq_ne hq_mem
      have hmax_bound : ∀ l', l = l' + 1 →
          Nat.choose (k + l' + 2) (l' + 1) ≤ S_max.card := by
        intro l' hl'
        subst hl'
        let q := rescaleHom (fun j : Fin m => (a (i₀.succAbove j) - a i₀)⁻¹)
          (varSlice i₀ e_max p)
        have hq_card : q.support.card = S_max.card := by
          rw [hrescale_card _ (fun j => inv_ne_zero (hdiff_ne j)), varSlice_support_card]
        have hq_ne : q ≠ 0 := by
          intro h0
          have hc0 : S_max.card = 0 := by rw [← hq_card, h0, MvPolynomial.support_zero]; rfl
          exact Finset.card_ne_zero.mpr hSmax_ne hc0
        have hq_mem := rfe_pole_slice_mem ha hp i₀ hmax
        rw [← hq_card]
        exact ih k l' m (by omega) ha' hq_ne hq_mem
      cases k with
      | zero =>
        cases l with
        | zero => omega
        | succ l' =>
          have h1 : 1 ≤ S_min.card := Finset.card_pos.mpr hSmin_ne
          have h2 : Nat.choose (0 + l' + 2) (l' + 1) ≤ S_max.card := hmax_bound l' rfl
          have hch : Nat.choose (0 + (l' + 1) + 2) (l' + 1 + 1) =
              1 + Nat.choose (0 + l' + 2) (l' + 1) := by
            have hstep := Nat.choose_succ_succ (l' + 2) (l' + 1)
            rw [Nat.choose_self] at hstep
            simpa only [Nat.zero_add, add_comm 1] using hstep
          omega
      | succ k' =>
        cases l with
        | zero =>
          have h1 : Nat.choose (k' + 0 + 2) (0 + 1) ≤ S_min.card := hmin_bound k' rfl
          have h2 : 1 ≤ S_max.card := Finset.card_pos.mpr hSmax_ne
          have hch : Nat.choose (k' + 1 + 0 + 2) (0 + 1) =
              Nat.choose (k' + 0 + 2) (0 + 1) + 1 := by
            simp only [Nat.zero_add, Nat.choose_one_right]
          omega
        | succ l' =>
          have h1 : Nat.choose (k' + (l' + 1) + 2) (l' + 1 + 1) ≤ S_min.card := hmin_bound k' rfl
          have h2 : Nat.choose (k' + 1 + l' + 2) (l' + 1) ≤ S_max.card := hmax_bound l' rfl
          have hch : Nat.choose (k' + 1 + (l' + 1) + 2) (l' + 1 + 1) =
              Nat.choose (k' + (l' + 1) + 2) (l' + 1 + 1) +
                Nat.choose (k' + 1 + l' + 2) (l' + 1) := by
            have hstep := Nat.choose_succ_succ (k' + l' + 3) (l' + 1)
            have heq1 : k' + 1 + (l' + 1) + 2 = (k' + l' + 3).succ := by omega
            have heq2 : k' + (l' + 1) + 2 = k' + l' + 3 := by omega
            have heq3 : k' + 1 + l' + 2 = k' + l' + 3 := by omega
            rw [heq1, heq2, heq3, hstep, add_comm]
          omega

/-- Minimum sparseness corollary (Section 1): every nonzero polynomial in `Van[RFE_l^k]` has at
least `Nat.choose (k + l + 2) (l + 1)` monomials. Together with `evc_support_card`, this bound
is tight. -/
theorem rfeVanishingIdeal_min_sparseness {n k l : ℕ} {a : Fin n → F} (ha : Function.Injective a)
    {p : MvPolynomial (Fin n) F} (hp_ne : p ≠ 0) (hp : p ∈ rfeVanishingIdeal a k l) :
    Nat.choose (k + l + 2) (l + 1) ≤ p.support.card :=
  min_sparseness_aux (k + l) k l n rfl ha hp_ne hp

end MinSparseness


end Papers.lipics_itcs_2022_119
