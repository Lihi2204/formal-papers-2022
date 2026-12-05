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
public import Papers.lipics_itcs_2022_119.GeneratingSet
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Data.Finset.Sort
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Structured Membership Test for `Van[RFE_l^k]` (Section 3, Theorem 3)

This module formalizes Section 3 of the paper:
- **Proposition 15** (`prop15_mem_rfeVanishingIdeal_iff_homogeneousComponent`): `p ∈ Van[RFE_l^k]`
  iff every homogeneous component of `p` lies in `Van[RFE_l^k]` (unconditional over every field).
- **Claims 17 & 19** (`claim17_multilinear_decomposition`): every homogeneous degree-`d` multilinear
  polynomial with `l < d < n - k` decomposes as `p₀ + r` with `p₀ ∈ Van[RFE_l^k]` and `r`
  `(d + k - l, l)`-cored, both homogeneous of degree `d` and multilinear.
- **Claim 18** (`claim18_cored_single_monomial_proj`): every nonzero homogeneous degree-`d`
  multilinear `(d + k - l, l)`-cored polynomial admits disjoint `K, L` of sizes `k, l` whose
  projection `⟨∏_{i ∈ L} x_i | r⟩_{K ∪ L}` is a single nonzero monomial.
- **Lemma 14** (`lemma14_homogeneous_multilinear_mem_iff`): exact characterization of membership
  in `Van[RFE_l^k]` for nonzero homogeneous multilinear polynomials.
- **Theorem 3** (`theorem3_membership_test`): exact membership test for arbitrary multilinear
  polynomials via homogeneous degree bounds and `|Z| ≥ n - k - l - 1` nonzero evaluation scales.
-/

public section

open scoped Polynomial

namespace Papers.lipics_itcs_2022_119

universe u

variable {F : Type u} [Field F] {n : ℕ}

private theorem finsupp_finset_sum_apply_mt {ι α : Type*} (s : Finset ι)
    (f : ι → (α →₀ ℕ)) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finsupp.coe_zero, Pi.zero_apply]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

private theorem sum_single_apply_mt (T : Finset (Fin n)) (i : Fin n) :
    (∑ j ∈ T, Finsupp.single j 1) i = if i ∈ T then 1 else 0 := by
  classical
  rw [finsupp_finset_sum_apply_mt]
  by_cases hi : i ∈ T
  · rw [ite_eq_left hi, Finset.sum_eq_single i (fun _ _ hne => Finsupp.single_eq_of_ne hne.symm)
      (fun hnot => absurd hi hnot), Finsupp.single_eq_same]
  · rw [ite_eq_right hi]
    exact Finset.sum_eq_zero fun j hj => Finsupp.single_eq_of_ne (fun h => hi (h ▸ hj))

private theorem orderEmb_image_mt {S : Finset (Fin n)} {m : ℕ} (hS : S.card = m) :
    Finset.image (S.orderEmbOfFin hS) Finset.univ = S := by
  ext i
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have hmem := Set.ext_iff.mp (Finset.range_orderEmbOfFin S hS) i
  simpa only [Set.mem_range, Finset.mem_coe] using hmem

private theorem poly_finset_sum_coeff {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → R[X]) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Polynomial.coeff_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Polynomial.coeff_add, ih]

section Prop15

/-- Scaling the evaluation point by a scalar `t` multiplies a degree-`d` homogeneous polynomial
by `t ^ d`. -/
theorem aeval_smul_of_isHomogeneous {K : Type*} [CommSemiring K] [Algebra F K] {d : ℕ}
    {p : MvPolynomial (Fin n) F} (hp : p.IsHomogeneous d) (t : K) (v : Fin n → K) :
    MvPolynomial.aeval (fun i => t * v i) p = t ^ d * MvPolynomial.aeval v p := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdeg : ∑ i ∈ e.support, e i = d := by
    have hw := hp (MvPolynomial.mem_support_iff.mp he)
    simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using hw
  have hprod : ∏ i ∈ e.support, (t * v i) ^ e i = t ^ d * ∏ i ∈ e.support, v i ^ e i := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]
  ring

/-- **Proposition 15**: A polynomial `p` belongs to `Van[RFE_l^k]` if and only if every
homogeneous component `MvPolynomial.homogeneousComponent d p` belongs to `Van[RFE_l^k]`. This
holds unconditionally over every field `F` via the rational function field `FractionRing K[X]`. -/
theorem prop15_mem_rfeVanishingIdeal_iff_homogeneousComponent (a : Fin n → F) (k l : ℕ)
    (p : MvPolynomial (Fin n) F) :
    p ∈ rfeVanishingIdeal a k l ↔
      ∀ d : ℕ, MvPolynomial.homogeneousComponent d p ∈ rfeVanishingIdeal a k l := by
  constructor
  · intro hp d K _ _ g h ⟨hg, hh, hne⟩
    -- Pass to `E = FractionRing K[X]` and scale the numerator `g` by the indeterminate `X`.
    let E := FractionRing K[X]
    let algKE : Algebra K E :=
      ((algebraMap K[X] E).comp (Polynomial.C : K →+* K[X])).toAlgebra
    let algFE : Algebra F E :=
      ((algebraMap K[X] E).comp ((Polynomial.C : K →+* K[X]).comp (algebraMap F K))).toAlgebra
    have halgFE : ∀ c : F, @algebraMap F E _ _ algFE c =
        algebraMap K[X] E (Polynomial.C (algebraMap F K c)) := fun _ => rfl
    have hinjKE : Function.Injective (algebraMap K[X] E) :=
      IsFractionRing.injective K[X] E
    let φ : K →+* E := (algebraMap K[X] E).comp Polynomial.C
    have hφ_inj : Function.Injective φ := hinjKE.comp Polynomial.C_injective
    let ζ : E := algebraMap K[X] E Polynomial.X
    let gE : E[X] := Polynomial.C ζ * g.map φ
    let hE : E[X] := h.map φ
    have hseedE : @IsRFESeed F _ n E _ algFE a k l gE hE := by
      refine ⟨?_, ?_, ?_⟩
      · calc gE.natDegree ≤ (Polynomial.C ζ).natDegree + (g.map φ).natDegree :=
              Polynomial.natDegree_mul_le
          _ = (g.map φ).natDegree := by rw [Polynomial.natDegree_C, zero_add]
          _ ≤ g.natDegree := Polynomial.natDegree_map_le
          _ ≤ k := hg
      · exact Polynomial.natDegree_map_le.trans hh
      · intro i
        rw [halgFE]
        change (h.map φ).eval (φ (algebraMap F K (a i))) ≠ 0
        rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
        intro h0
        exact hne i (hφ_inj (h0.trans (map_zero φ).symm))
    have hvan := @hp E _ algFE gE hE hseedE
    have hrfeE : ∀ i : Fin n, @rfePoint F _ n E _ algFE a gE hE i =
        ζ * φ (rfePoint a g h i) := by
      intro i
      simp only [rfePoint_apply, gE, hE, halgFE, Polynomial.eval_mul, Polynomial.eval_C]
      change ζ * (g.map φ).eval (φ (algebraMap F K (a i))) /
          (h.map φ).eval (φ (algebraMap F K (a i))) = _
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, Polynomial.eval_map,
        Polynomial.eval₂_at_apply, mul_div_assoc, ← map_div₀]
    -- Expand `p` into homogeneous components and equate the resulting polynomial in `K[X]` to 0.
    let qPoly : K[X] := ∑ j ∈ Finset.range (p.totalDegree + 1),
      Polynomial.C (MvPolynomial.aeval (rfePoint a g h) (MvPolynomial.homogeneousComponent j p)) *
        Polynomial.X ^ j
    have hq_map : algebraMap K[X] E qPoly = 0 := by
      rw [← hvan]
      have hdecomp : p = ∑ j ∈ Finset.range (p.totalDegree + 1),
          MvPolynomial.homogeneousComponent j p := (MvPolynomial.sum_homogeneousComponent p).symm
      conv_rhs => rw [hdecomp]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow]
      have hcomp_hom : (MvPolynomial.homogeneousComponent j p).IsHomogeneous j :=
        MvPolynomial.homogeneousComponent_isHomogeneous j p
      have hrfe_fn : (@rfePoint F _ n E _ algFE a gE hE) =
          (fun i => ζ * φ (rfePoint a g h i)) := funext hrfeE
      rw [hrfe_fn]
      have hsmul := @aeval_smul_of_isHomogeneous F _ n E _ algFE j
        (MvPolynomial.homogeneousComponent j p) hcomp_hom ζ (fun i => φ (rfePoint a g h i))
      rw [hsmul]
      have haeval_map :
          @MvPolynomial.aeval F E (Fin n) _ _ algFE (fun i => φ (rfePoint a g h i))
            (MvPolynomial.homogeneousComponent j p) =
          φ (MvPolynomial.aeval (rfePoint a g h) (MvPolynomial.homogeneousComponent j p)) := by
        rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
        congr 1
      rw [haeval_map]
      simp only [φ, ζ, RingHom.comp_apply, mul_comm]
    have hq0 : qPoly = 0 := hinjKE (hq_map.trans (map_zero _).symm)
    by_cases hd : d < p.totalDegree + 1
    · have hcoeff0 : qPoly.coeff d = 0 := by rw [hq0, Polynomial.coeff_zero]
      rw [poly_finset_sum_coeff, Finset.sum_eq_single d] at hcoeff0
      · simpa only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one] using hcoeff0
      · intro j _ hne'
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (Ne.symm hne'), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hd) hnot
    · have hcomp0 : MvPolynomial.homogeneousComponent d p = 0 := by
        ext e
        rw [MvPolynomial.coeff_homogeneousComponent]
        simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
        split_ifs with he
        · by_contra hne0
          have hle : e.degree ≤ p.totalDegree := by
            have hmem : e ∈ p.support := MvPolynomial.mem_support_iff.mpr hne0
            exact Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ c => c) hmem
          omega
        · rfl
      rw [hcomp0, map_zero]
  · intro hall
    rw [← MvPolynomial.sum_homogeneousComponent p]
    exact Ideal.sum_mem _ fun d _ => hall d

/-- Every homogeneous component of a multilinear polynomial is multilinear. -/
theorem isMultilinear_homogeneousComponent {p : MvPolynomial (Fin n) F}
    (hp : IsMultilinear p) (d : ℕ) :
    IsMultilinear (MvPolynomial.homogeneousComponent d p) := by
  intro i
  rw [MvPolynomial.degreeOf_le_iff]
  intro e he
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at he
  split_ifs at he with hdeg
  · exact (MvPolynomial.degreeOf_le_iff.mp (hp i)) e (MvPolynomial.mem_support_iff.mpr he)
  · exact absurd rfl he

end Prop15

section Claims17And18

private def degOutMT (C : Finset (Fin n)) (d : Fin n →₀ ℕ) : ℕ :=
  ∑ i ∈ Cᶜ, d i

private theorem degOutMT_add (C : Finset (Fin n)) (u v : Fin n →₀ ℕ) :
    degOutMT C (u + v) = degOutMT C u + degOutMT C v := by
  simp only [degOutMT, Finsupp.add_apply, Finset.sum_add_distrib]

private noncomputable def badSetMT (C : Finset (Fin n)) (l : ℕ)
    (p : MvPolynomial (Fin n) F) : Finset (Fin n →₀ ℕ) :=
  p.support.filter (fun d => l < (d.support \ C).card)

/-- For a multilinear monomial `m` of degree `d`, `m.support.card = d`. -/
private theorem multilinear_support_card {d : ℕ} {p : MvPolynomial (Fin n) F}
    (hp_hom : p.IsHomogeneous d) (hp_ml : IsMultilinear p)
    {m : Fin n →₀ ℕ} (hm : m ∈ p.support) :
    m.support.card = d := by
  have hle1 : ∀ i, m i ≤ 1 := fun i => (MvPolynomial.degreeOf_le_iff.mp (hp_ml i)) m hm
  have hsum_deg : ∑ i ∈ m.support, m i = d := by
    have hw := hp_hom (MvPolynomial.mem_support_iff.mp hm)
    simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using hw
  have hsum_one : ∑ i ∈ m.support, m i = m.support.card := by
    have hcongr : ∑ i ∈ m.support, m i = ∑ _i ∈ m.support, 1 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hpos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have := hle1 i
      omega
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one]
  omega

/-- **Claim 19 (one-step multilinear core reduction)**: Given a homogeneous degree-`d` multilinear
polynomial `p` (`l < d < n - k`), a core `C` of size `d + k - l`, and a bad monomial `m` in `p`,
subtracting a homogeneous degree-`d` multilinear element of `Van[RFE_l^k]` cancels `m` and only
introduces/alters monomials of strictly smaller non-core degree `degOutMT C`. -/
private theorem claim19_reduce_one_monomial {a : Fin n → F} (ha : Function.Injective a)
    {k l d : ℕ} (hld : l < d) {C : Finset (Fin n)} (hC : C.card = d + k - l)
    {p : MvPolynomial (Fin n) F} (hp_hom : p.IsHomogeneous d) (hp_ml : IsMultilinear p)
    {m : Fin n →₀ ℕ} (hm : m ∈ badSetMT C l p) :
    ∃ (p₀ p' : MvPolynomial (Fin n) F),
      p = p₀ + p' ∧
      p₀ ∈ rfeVanishingIdeal a k l ∧
      p₀.IsHomogeneous d ∧ IsMultilinear p₀ ∧
      p'.IsHomogeneous d ∧ IsMultilinear p' ∧
      m ∉ p'.support ∧
      ∀ e ∈ p'.support, e ∈ p.support ∨ degOutMT C e < degOutMT C m := by
  classical
  have hm_supp : m ∈ p.support := (Finset.mem_filter.mp hm).1
  have hm_gt : l + 1 ≤ (m.support \ C).card := (Finset.mem_filter.mp hm).2
  have hm_le1 : ∀ i, m i ≤ 1 := fun i => (MvPolynomial.degreeOf_le_iff.mp (hp_ml i)) m hm_supp
  have hm_card : m.support.card = d := multilinear_support_card hp_hom hp_ml hm_supp
  rcases Finset.exists_subset_card_eq hm_gt with ⟨L₀, hL₀sub, hL₀card⟩
  -- Count variables in `C \ m.support`: at least `k + 1`.
  have hC_sdiff_ge : k + 1 ≤ (C \ m.support).card := by
    have hsplit_m : (m.support ∩ C).card + (m.support \ C).card = m.support.card :=
      Finset.card_inter_add_card_sdiff m.support C
    have hsplit_C : (C ∩ m.support).card + (C \ m.support).card = C.card :=
      Finset.card_inter_add_card_sdiff C m.support
    rw [Finset.inter_comm] at hsplit_C
    omega
  rcases Finset.exists_subset_card_eq hC_sdiff_ge with ⟨K₀, hK₀sub, hK₀card⟩
  have hdisj_KL : Disjoint K₀ L₀ := Finset.disjoint_left.mpr fun i hiK hiL =>
    (Finset.mem_sdiff.mp (hL₀sub hiL)).2 (Finset.mem_sdiff.mp (hK₀sub hiK)).1
  have hKL_card : (K₀ ∪ L₀).card = k + l + 2 := by
    rw [Finset.card_union_of_disjoint hdisj_KL, hK₀card, hL₀card]; omega
  let emb := (K₀ ∪ L₀).orderEmbOfFin hKL_card
  let idx : Fin (k + l + 2) → Fin n := emb
  have hidx_inj : Function.Injective idx := emb.strictMono.injective
  have hidx_img : Finset.image idx Finset.univ = K₀ ∪ L₀ := orderEmb_image_mt hKL_card
  set mL : Fin n →₀ ℕ := ∑ i ∈ L₀, Finsupp.single i 1
  have hmL_le : mL ≤ m := by
    intro i
    rw [sum_single_apply_mt]
    split_ifs with hi
    · exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_sdiff.mp (hL₀sub hi)).1)
    · exact Nat.zero_le _
  set mRem : Fin n →₀ ℕ := m - mL
  have hmRem_add : mRem + mL = m := tsub_add_cancel_of_le hmL_le
  have hmRem_apply : ∀ i : Fin n, mRem i = if i ∈ m.support \ L₀ then 1 else 0 := by
    intro i
    have hsub_i : mRem i = m i - mL i := rfl
    rw [hsub_i, sum_single_apply_mt]
    by_cases hi : i ∈ m.support \ L₀
    · rw [ite_eq_left hi, ite_eq_right (Finset.mem_sdiff.mp hi).2, Nat.sub_zero]
      have hpos : 0 < m i :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_sdiff.mp hi).1)
      have := hm_le1 i
      omega
    · rw [ite_eq_right hi]
      split_ifs with hiL
      · have := hm_le1 i; omega
      · have hnot : i ∉ m.support := fun h => hi (Finset.mem_sdiff.mpr ⟨h, hiL⟩)
        rw [Finsupp.notMem_support_iff.mp hnot, Nat.zero_sub]
  have hmRem_disj : ∀ i ∈ K₀ ∪ L₀, mRem i = 0 := by
    intro i hi
    rw [hmRem_apply]
    refine ite_eq_right fun hmem => ?_
    rcases Finset.mem_union.mp hi with hiK | hiL
    · exact (Finset.mem_sdiff.mp (hK₀sub hiK)).2 (Finset.mem_sdiff.mp hmem).1
    · exact (Finset.mem_sdiff.mp hmem).2 hiL
  have hcL_ne : (evc a k l idx).coeff mL ≠ 0 :=
    prop6_evc_coeff_subset_ne_zero ha hidx_inj (by rw [hidx_img]; exact Finset.subset_union_right)
      hL₀card
  set cFac : F := p.coeff m / (evc a k l idx).coeff mL
  set p₀ : MvPolynomial (Fin n) F := evc a k l idx * MvPolynomial.monomial mRem cFac
  have hp₀_van : p₀ ∈ rfeVanishingIdeal a k l :=
    Ideal.mul_mem_right _ _ (claim5_evc_mem_rfeVanishingIdeal a k l idx)
  have hmRem_deg : ∑ i ∈ mRem.support, mRem i = d - (l + 1) := by
    have hsupp : mRem.support = m.support \ L₀ := by
      ext i; rw [Finsupp.mem_support_iff, hmRem_apply]
      split_ifs with hi
      · simp only [ne_eq, one_ne_zero, not_false_eq_true, hi]
      · simp only [ne_eq, not_true_eq_false, hi]
    have hsum1 : ∑ i ∈ mRem.support, mRem i = mRem.support.card := by
      have hc : ∑ i ∈ mRem.support, mRem i = ∑ _i ∈ mRem.support, 1 :=
        Finset.sum_congr rfl fun i hi => by rw [hsupp] at hi; rw [hmRem_apply, ite_eq_left hi]
      rw [hc, Finset.sum_const, smul_eq_mul, mul_one]
    have hL₀sub_m : L₀ ⊆ m.support := fun i hi => (Finset.mem_sdiff.mp (hL₀sub hi)).1
    rw [hsum1, hsupp, Finset.card_sdiff, Finset.inter_eq_left.mpr hL₀sub_m, hm_card, hL₀card]
  have hp₀_hom : p₀.IsHomogeneous d := by
    have h1 := prop6_evc_isHomogeneous a k l idx
    have h2 : (MvPolynomial.monomial mRem cFac).IsHomogeneous (d - (l + 1)) := by
      intro e he
      rw [MvPolynomial.coeff_monomial] at he
      split_ifs at he with h
      · subst h
        simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one]
          using hmRem_deg
      · exact absurd rfl he
    have hadd : (l + 1) + (d - (l + 1)) = d := by omega
    rw [← hadd]
    exact h1.mul h2
  have hp₀_decomp : ∀ e ∈ p₀.support, ∃ m' ∈ (evc a k l idx).support, e = mRem + m' := by
    intro e he
    by_contra hnone
    push Not at hnone
    apply MvPolynomial.mem_support_iff.mp he
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases hx2 : x.2 = mRem
    · rw [hx2] at hx
      by_cases hx1 : x.1 ∈ (evc a k l idx).support
      · exact absurd (by rw [← hx, add_comm]) (hnone x.1 hx1)
      · rw [MvPolynomial.notMem_support_iff.mp hx1, zero_mul]
    · rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hx2), mul_zero]
  have hp₀_ml : IsMultilinear p₀ := by
    intro i
    rw [MvPolynomial.degreeOf_le_iff]
    intro e he
    rcases hp₀_decomp e he with ⟨m', hm', rfl⟩
    have hprops := prop6_evc_support_subset hidx_inj m' hm'
    rw [Finsupp.add_apply]
    by_cases hi : i ∈ K₀ ∪ L₀
    · rw [hmRem_disj i hi, zero_add]
      exact hprops.1 i
    · have hm'0 : m' i = 0 := by
        by_contra hne0
        have := hprops.2.1 (Finsupp.mem_support_iff.mpr hne0)
        rw [hidx_img] at this
        exact hi this
      rw [hm'0, add_zero, hmRem_apply]
      split_ifs <;> omega
  refine ⟨p₀, p - p₀, (add_sub_cancel p₀ p).symm, hp₀_van, hp₀_hom, hp₀_ml, ?_, ?_, ?_, ?_⟩
  · exact hp_hom.sub hp₀_hom
  · intro i
    rw [MvPolynomial.degreeOf_le_iff]
    intro e he
    by_cases hp_e : e ∈ p.support
    · exact (MvPolynomial.degreeOf_le_iff.mp (hp_ml i)) e hp_e
    · have hp₀_e : e ∈ p₀.support := by
        rw [MvPolynomial.mem_support_iff] at he ⊢
        rw [MvPolynomial.coeff_sub, MvPolynomial.notMem_support_iff.mp hp_e, zero_sub,
          neg_ne_zero] at he
        exact he
      exact (MvPolynomial.degreeOf_le_iff.mp (hp₀_ml i)) e hp₀_e
  · rw [MvPolynomial.mem_support_iff, not_not, MvPolynomial.coeff_sub]
    have hcoeff : p₀.coeff m = p.coeff m := by
      rw [← hmRem_add, add_comm mRem mL, MvPolynomial.coeff_mul_monomial]
      simp only [cFac, mul_div_cancel₀ _ hcL_ne, add_comm mL mRem, hmRem_add]
    rw [hcoeff, sub_self]
  · intro e he
    by_cases hep : e ∈ p.support
    · exact Or.inl hep
    · right
      have he_p₀ : e ∈ p₀.support := by
        rw [MvPolynomial.mem_support_iff] at he ⊢
        rw [MvPolynomial.coeff_sub, MvPolynomial.notMem_support_iff.mp hep, zero_sub,
          neg_ne_zero] at he
        exact he
      rcases hp₀_decomp e he_p₀ with ⟨m', hm', rfl⟩
      have hm'_ne : m' ≠ mL := by
        intro heq
        rw [heq, hmRem_add] at hep
        exact hep hm_supp
      have hprops := prop6_evc_support_subset hidx_inj m' hm'
      have hm'_degOut : degOutMT C m' < l + 1 := by
        have hnot_sub : ¬ m'.support ⊆ L₀ := by
          intro hsub
          have hsupp_eq : m'.support = L₀ :=
            Finset.eq_of_subset_of_card_le hsub (by rw [hL₀card, hprops.2.2])
          apply hm'_ne
          ext i
          rw [sum_single_apply_mt]
          by_cases hi : i ∈ L₀
          · rw [ite_eq_left hi]
            have hpos : 0 < m' i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hsupp_eq ▸ hi))
            have := hprops.1 i
            omega
          · rw [ite_eq_right hi]
            exact Finsupp.notMem_support_iff.mp (hsupp_eq ▸ hi)
        rw [Finset.not_subset] at hnot_sub
        rcases hnot_sub with ⟨c₀, hc₀_supp, hc₀_notL⟩
        have hc₀_in_C : c₀ ∈ C := by
          have := hprops.2.1 hc₀_supp
          rw [hidx_img, Finset.mem_union] at this
          exact (Finset.mem_sdiff.mp (hK₀sub (this.resolve_right hc₀_notL))).1
        have hcard_lt : (m'.support \ C).card < l + 1 := by
          have hss : m'.support \ C ⊂ m'.support := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.sdiff_subset, fun heq => ?_⟩
            have hmem : c₀ ∈ m'.support \ C := by rw [heq]; exact hc₀_supp
            exact (Finset.mem_sdiff.mp hmem).2 hc₀_in_C
          calc (m'.support \ C).card < m'.support.card := Finset.card_lt_card hss
            _ = l + 1 := hprops.2.2
        have hdeg_le : degOutMT C m' ≤ (m'.support \ C).card := by
          rw [degOutMT]
          have hsplit : ∑ i ∈ Cᶜ, m' i = ∑ i ∈ m'.support \ C, m' i := by
            refine (Finset.sum_subset (fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2)
              fun i hi hnot => ?_).symm
            by_contra hne0
            exact hnot (Finset.mem_sdiff.mpr
              ⟨Finsupp.mem_support_iff.mpr hne0, Finset.mem_compl.mp hi⟩)
          rw [hsplit]
          calc ∑ i ∈ m'.support \ C, m' i ≤ ∑ _i ∈ m'.support \ C, 1 :=
                Finset.sum_le_sum fun i _ => hprops.1 i
            _ = (m'.support \ C).card := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
        omega
      have hmL_degOut : degOutMT C mL = l + 1 := by
        rw [degOutMT]
        have hLsubCc : L₀ ⊆ Cᶜ := fun i hi =>
          Finset.mem_compl.mpr (Finset.mem_sdiff.mp (hL₀sub hi)).2
        have hsum_eq : ∑ i ∈ Cᶜ, mL i = ∑ i ∈ L₀, 1 := by
          rw [← Finset.sum_subset hLsubCc]
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [sum_single_apply_mt, ite_eq_left hi]
          · intro i _ hnot
            rw [sum_single_apply_mt, ite_eq_right hnot]
        rw [hsum_eq, Finset.sum_const, smul_eq_mul, mul_one, hL₀card]
      rw [← hmRem_add, degOutMT_add, degOutMT_add, hmL_degOut]
      omega

/-- **Claim 17**: Let `l < d < n - k`. Every homogeneous degree-`d` multilinear polynomial `p`
can be written as `p₀ + r` where `p₀` and `r` are homogeneous degree-`d` multilinear polynomials,
`p₀ ∈ Van[RFE_l^k]`, and `r` is `(d + k - l, l)`-cored. -/
theorem claim17_multilinear_decomposition {a : Fin n → F} (ha : Function.Injective a)
    {k l d : ℕ} (hld : l < d) (hdnk : d < n - k)
    {p : MvPolynomial (Fin n) F} (hp_hom : p.IsHomogeneous d) (hp_ml : IsMultilinear p) :
    ∃ (p₀ r : MvPolynomial (Fin n) F),
      p = p₀ + r ∧
      p₀ ∈ rfeVanishingIdeal a k l ∧
      p₀.IsHomogeneous d ∧ IsMultilinear p₀ ∧
      r.IsHomogeneous d ∧ IsMultilinear r ∧
      IsCored (d + k - l) l r := by
  classical
  have hle_n : d + k - l ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  rcases Finset.exists_subset_card_eq hle_n with ⟨C, _, hC⟩
  suffices hmain : ∀ M : ℕ, ∀ p : MvPolynomial (Fin n) F,
      p.IsHomogeneous d → IsMultilinear p →
      (∀ e ∈ badSetMT C l p, degOutMT C e ≤ M) →
      ∃ p₀ r : MvPolynomial (Fin n) F,
        p = p₀ + r ∧ p₀ ∈ rfeVanishingIdeal a k l ∧
        p₀.IsHomogeneous d ∧ IsMultilinear p₀ ∧
        r.IsHomogeneous d ∧ IsMultilinear r ∧ IsCoredWith (d + k - l) l C r by
    rcases hmain ((badSetMT C l p).sup (degOutMT C)) p hp_hom hp_ml
      (fun e he => Finset.le_sup (f := degOutMT C) he) with
      ⟨p₀, r, heq, hvan, h1, h2, h3, h4, hcored⟩
    exact ⟨p₀, r, heq, hvan, h1, h2, h3, h4, ⟨C, hcored⟩⟩
  intro M
  induction M using Nat.strongRecOn with
  | ind M ihM =>
    suffices hcount : ∀ c : ℕ, ∀ p : MvPolynomial (Fin n) F,
        p.IsHomogeneous d → IsMultilinear p →
        (∀ e ∈ badSetMT C l p, degOutMT C e ≤ M) →
        ((badSetMT C l p).filter (fun e => degOutMT C e = M)).card ≤ c →
        ∃ p₀ r : MvPolynomial (Fin n) F,
          p = p₀ + r ∧ p₀ ∈ rfeVanishingIdeal a k l ∧
          p₀.IsHomogeneous d ∧ IsMultilinear p₀ ∧
          r.IsHomogeneous d ∧ IsMultilinear r ∧ IsCoredWith (d + k - l) l C r by
      intro p hp_h hp_m hp_le
      exact hcount _ p hp_h hp_m hp_le le_rfl
    intro c
    induction c with
    | zero =>
      intro p hp_h hp_m hp_le hc0
      have hc_eq : ((badSetMT C l p).filter (fun e => degOutMT C e = M)).card = 0 :=
        Nat.eq_zero_of_le_zero hc0
      by_cases hM0 : M = 0
      · refine ⟨0, p, (zero_add p).symm, Ideal.zero_mem _, MvPolynomial.isHomogeneous_zero _ _ _,
          fun i => by rw [MvPolynomial.degreeOf_zero]; exact Nat.zero_le _, hp_h, hp_m, hC.le,
          fun e he => ?_⟩
        by_contra hgt
        push Not at hgt
        have he_bad : e ∈ badSetMT C l p := Finset.mem_filter.mpr ⟨he, hgt⟩
        have hdeg0 : degOutMT C e = 0 := Nat.eq_zero_of_le_zero (hM0 ▸ hp_le e he_bad)
        have he_mem : e ∈ (badSetMT C l p).filter (fun x => degOutMT C x = M) :=
          Finset.mem_filter.mpr ⟨he_bad, hdeg0.trans hM0.symm⟩
        rw [Finset.card_eq_zero] at hc_eq
        rw [hc_eq] at he_mem
        exact Finset.notMem_empty e he_mem
      · refine ihM (M - 1) (by omega) p hp_h hp_m fun e he => ?_
        have hle := hp_le e he
        have hne : degOutMT C e ≠ M := by
          intro heq
          have he_mem : e ∈ (badSetMT C l p).filter (fun x => degOutMT C x = M) :=
            Finset.mem_filter.mpr ⟨he, heq⟩
          rw [Finset.card_eq_zero] at hc_eq
          rw [hc_eq] at he_mem
          exact Finset.notMem_empty e he_mem
        omega
    | succ c ihc =>
      intro p hp_h hp_m hp_le hc
      by_cases hle_c : ((badSetMT C l p).filter (fun e => degOutMT C e = M)).card ≤ c
      · exact ihc p hp_h hp_m hp_le hle_c
      · have hne_top : ((badSetMT C l p).filter (fun e => degOutMT C e = M)).Nonempty :=
          Finset.card_pos.mp (by omega)
        rcases hne_top with ⟨m₀, hm₀_top⟩
        have hm₀_bad : m₀ ∈ badSetMT C l p := (Finset.mem_filter.mp hm₀_top).1
        have hm₀_deg : degOutMT C m₀ = M := (Finset.mem_filter.mp hm₀_top).2
        rcases claim19_reduce_one_monomial ha hld hC hp_h hp_m hm₀_bad with
          ⟨p₁, p', heq1, hp₁_van, hp₁_h, hp₁_m, hp'_h, hp'_m, hm₀_not, hnew⟩
        have hp'_le : ∀ e ∈ badSetMT C l p', degOutMT C e ≤ M := by
          intro e he
          rcases hnew e (Finset.mem_filter.mp he).1 with hep | hlt
          · exact hp_le e (Finset.mem_filter.mpr ⟨hep, (Finset.mem_filter.mp he).2⟩)
          · omega
        have hsub_top : (badSetMT C l p').filter (fun e => degOutMT C e = M) ⊆
            ((badSetMT C l p).filter (fun e => degOutMT C e = M)).erase m₀ := by
          intro e he
          have he_bad := (Finset.mem_filter.mp he).1
          have he_deg := (Finset.mem_filter.mp he).2
          have he_supp := (Finset.mem_filter.mp he_bad).1
          have he_ne : e ≠ m₀ := fun h => hm₀_not (h ▸ he_supp)
          refine Finset.mem_erase.mpr ⟨he_ne, Finset.mem_filter.mpr ⟨?_, he_deg⟩⟩
          rcases hnew e he_supp with hep | hlt
          · exact Finset.mem_filter.mpr ⟨hep, (Finset.mem_filter.mp he_bad).2⟩
          · omega
        have hcard_le : ((badSetMT C l p').filter (fun e => degOutMT C e = M)).card ≤ c := by
          have h1 := Finset.card_le_card hsub_top
          rw [Finset.card_erase_of_mem hm₀_top] at h1
          omega
        rcases ihc p' hp'_h hp'_m hp'_le hcard_le with
          ⟨p₂, r, heq2, hp₂_van, hp₂_h, hp₂_m, hr_h, hr_m, hr_cored⟩
        refine ⟨p₁ + p₂, r, by rw [heq1, heq2, add_assoc], Ideal.add_mem _ hp₁_van hp₂_van,
          hp₁_h.add hp₂_h, ?_, hr_h, hr_m, hr_cored⟩
        intro i
        rw [MvPolynomial.degreeOf_le_iff]
        intro e he
        rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h1 | h2
        · exact (MvPolynomial.degreeOf_le_iff.mp (hp₁_m i)) e h1
        · exact (MvPolynomial.degreeOf_le_iff.mp (hp₂_m i)) e h2

/-- **Claim 18**: Let `l < d < n - k`. Every nonzero homogeneous degree-`d` multilinear
`(d + k - l, l)`-cored polynomial `r` admits disjoint `K, L ⊆ Fin n` with `K.card = k` and
`L.card = l` such that `proj (K ∪ L) (∑ i ∈ L, single i 1) r` is a single nonzero monomial. -/
theorem claim18_cored_single_monomial_proj {k l d : ℕ} (hld : l < d) (hdnk : d < n - k)
    {r : MvPolynomial (Fin n) F} (hr_ne : r ≠ 0) (hr_hom : r.IsHomogeneous d)
    (hr_ml : IsMultilinear r) (hr_cored : IsCored (d + k - l) l r) :
    ∃ K L : Finset (Fin n),
      Disjoint K L ∧ K.card = k ∧ L.card = l ∧
      ∃ (m' : Fin n →₀ ℕ) (c : F), c ≠ 0 ∧ (∀ i ∈ K ∪ L, m' i = 0) ∧
        proj (K ∪ L) (∑ i ∈ L, Finsupp.single i 1) r = MvPolynomial.monomial m' c := by
  classical
  rcases hr_cored with ⟨C, hC_card, hC_supp⟩
  have hsupp_ne : r.support.Nonempty := MvPolynomial.support_nonempty.mpr hr_ne
  rcases Finset.exists_max_image r.support (fun m => (m.support \ C).card) hsupp_ne with
    ⟨m₀, hm₀, hm₀_max⟩
  set t := (m₀.support \ C).card
  have ht_le : t ≤ l := hC_supp m₀ hm₀
  have hm₀_card : m₀.support.card = d := multilinear_support_card hr_hom hr_ml hm₀
  -- Shrink `C` by removing `l - t` elements of `m₀.support ∩ C`.
  have hlt_le_inter : l - t ≤ (m₀.support ∩ C).card := by
    have hsplit := Finset.card_inter_add_card_sdiff m₀.support C
    omega
  rcases Finset.exists_subset_card_eq hlt_le_inter with ⟨D, hDsub, hDcard⟩
  let C' : Finset (Fin n) := C \ D
  have hC'_le : C'.card ≤ d + k - l := (Finset.card_le_card Finset.sdiff_subset).trans hC_card
  have hC'_supp : ∀ m ∈ r.support, (m.support \ C').card ≤ l := by
    intro m hm
    have hsub : m.support \ C' ⊆ (m.support \ C) ∪ D := by
      intro i hi
      rw [Finset.mem_sdiff] at hi
      by_cases hiC : i ∈ C
      · refine Finset.mem_union_right _ ?_
        by_contra hiD
        exact hi.2 (Finset.mem_sdiff.mpr ⟨hiC, hiD⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi.1, hiC⟩)
    calc (m.support \ C').card ≤ ((m.support \ C) ∪ D).card := Finset.card_le_card hsub
      _ ≤ (m.support \ C).card + D.card := Finset.card_union_le _ _
      _ ≤ t + (l - t) := Nat.add_le_add (hm₀_max m hm) hDcard.le
      _ = l := by omega
  let L : Finset (Fin n) := m₀.support \ C'
  have hL_eq_union : L = (m₀.support \ C) ∪ D := by
    ext i
    simp only [L, C', Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨him, hnot⟩
      by_cases hiC : i ∈ C
      · right
        by_contra hiD
        exact hnot ⟨hiC, hiD⟩
      · exact Or.inl ⟨him, hiC⟩
    · rintro (⟨him, hiC⟩ | hiD)
      · exact ⟨him, fun h => hiC h.1⟩
      · exact ⟨(Finset.mem_inter.mp (hDsub hiD)).1, fun h => h.2 hiD⟩
  have hdisj_mD : Disjoint (m₀.support \ C) D := Finset.disjoint_left.mpr fun i hi1 hi2 =>
    (Finset.mem_sdiff.mp hi1).2 (Finset.mem_inter.mp (hDsub hi2)).2
  have hL_card : L.card = l := by
    rw [hL_eq_union, Finset.card_union_of_disjoint hdisj_mD, hDcard]; omega
  -- Extend `C'` inside `Lᶜ` to a set `C''` of exact size `d + k - l`.
  have hC'_sub_Lc : C' ⊆ Lᶜ := fun i hiC' => Finset.mem_compl.mpr fun hiL =>
    (Finset.mem_sdiff.mp hiL).2 hiC'
  have hLc_sdiff_ge : (d + k - l) - C'.card ≤ (Lᶜ \ C').card := by
    have hsum : (Lᶜ \ C').card + C'.card = Lᶜ.card := Finset.card_sdiff_add_card_eq_card hC'_sub_Lc
    have hLc : Lᶜ.card = n - l := by rw [Finset.card_compl, Fintype.card_fin, hL_card]
    omega
  rcases Finset.exists_subset_card_eq hLc_sdiff_ge with ⟨E, hEsub, hEcard⟩
  let C'' : Finset (Fin n) := C' ∪ E
  have hdisj_C'E : Disjoint C' E := Finset.disjoint_left.mpr fun i hiC' hiE =>
    (Finset.mem_sdiff.mp (hEsub hiE)).2 hiC'
  have hC''_card : C''.card = d + k - l := by
    rw [Finset.card_union_of_disjoint hdisj_C'E, hEcard]; omega
  have hdisj_C''L : Disjoint C'' L := Finset.disjoint_left.mpr fun i hiC'' hiL => by
    rcases Finset.mem_union.mp hiC'' with hiC' | hiE
    · exact (Finset.mem_sdiff.mp hiL).2 hiC'
    · exact Finset.mem_compl.mp (Finset.mem_sdiff.mp (hEsub hiE)).1 hiL
  have hC''_supp : ∀ m ∈ r.support, (m.support \ C'').card ≤ l := fun m hm =>
    (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
      Finset.subset_union_left)).trans (hC'_supp m hm)
  let K : Finset (Fin n) := C'' \ m₀.support
  have hdisj_KL : Disjoint K L := Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj_C''L
  have hm₀_inter_C'' : m₀.support ∩ C'' = m₀.support \ L := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_sdiff, L]
    constructor
    · rintro ⟨him, hiC''⟩
      exact ⟨him, fun h => Finset.disjoint_left.mp hdisj_C''L hiC'' (Finset.mem_sdiff.mpr h)⟩
    · rintro ⟨him, hnot⟩
      refine ⟨him, ?_⟩
      by_contra hnotC''
      exact hnot ⟨him, fun hiC' => hnotC'' (Finset.mem_union_left E hiC')⟩
  have hK_card : K.card = k := by
    have hLsub_m₀ : L ⊆ m₀.support := Finset.sdiff_subset
    have h1 : (m₀.support ∩ C'').card = d - l := by
      rw [hm₀_inter_C'', Finset.card_sdiff, Finset.inter_eq_left.mpr hLsub_m₀, hm₀_card, hL_card]
    have h2 : (C'' ∩ m₀.support).card + (C'' \ m₀.support).card = C''.card :=
      Finset.card_inter_add_card_sdiff C'' m₀.support
    rw [Finset.inter_comm] at h2
    dsimp only [K]
    omega
  -- Show `m₀` is the unique monomial in `r.support` agreeing with `∑ i ∈ L, single i 1` on `K ∪ L`.
  set mL : Fin n →₀ ℕ := ∑ i ∈ L, Finsupp.single i 1
  have hm₀_agree : ∀ i ∈ K ∪ L, m₀ i = mL i := by
    intro i hi
    rw [sum_single_apply_mt]
    rcases Finset.mem_union.mp hi with hiK | hiL
    · rw [ite_eq_right (Finset.disjoint_left.mp hdisj_KL hiK)]
      exact Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hiK).2
    · rw [ite_eq_left hiL]
      have hpos : 0 < m₀ i :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_sdiff.mp hiL).1)
      have hle1 : m₀ i ≤ 1 := (MvPolynomial.degreeOf_le_iff.mp (hr_ml i)) m₀ hm₀
      omega
  have huniq : ∀ m ∈ r.support, (∀ i ∈ K ∪ L, m i = mL i) → m = m₀ := by
    intro m hm hag
    have hL_sub_sdiff : L ⊆ m.support \ C'' := by
      intro i hiL
      refine Finset.mem_sdiff.mpr ⟨Finsupp.mem_support_iff.mpr ?_,
        Finset.disjoint_right.mp hdisj_C''L hiL⟩
      rw [hag i (Finset.mem_union_right K hiL), sum_single_apply_mt, ite_eq_left hiL]
      exact one_ne_zero
    have hsdiff_eq_L : m.support \ C'' = L :=
      (Finset.eq_of_subset_of_card_le hL_sub_sdiff (by rw [hL_card]; exact hC''_supp m hm)).symm
    have hm_sub_m₀ : m.support ⊆ m₀.support := by
      intro i hi
      by_cases hiC'' : i ∈ C''
      · by_contra hnot
        have hiK : i ∈ K := Finset.mem_sdiff.mpr ⟨hiC'', hnot⟩
        have hmi0 : m i = 0 := by
          rw [hag i (Finset.mem_union_left L hiK), sum_single_apply_mt,
            ite_eq_right (Finset.disjoint_left.mp hdisj_KL hiK)]
        exact (Finsupp.mem_support_iff.mp hi) hmi0
      · have hiL : i ∈ L := hsdiff_eq_L ▸ Finset.mem_sdiff.mpr ⟨hi, hiC''⟩
        exact (Finset.mem_sdiff.mp hiL).1
    have hm_card : m.support.card = d := multilinear_support_card hr_hom hr_ml hm
    have hsupp_eq : m.support = m₀.support :=
      Finset.eq_of_subset_of_card_le hm_sub_m₀ (by rw [hm_card, hm₀_card])
    ext i
    by_cases hi : i ∈ m₀.support
    · have h1 : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hsupp_eq.symm ▸ hi))
      have h2 : m i ≤ 1 := (MvPolynomial.degreeOf_le_iff.mp (hr_ml i)) m hm
      have h3 : 0 < m₀ i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have h4 : m₀ i ≤ 1 := (MvPolynomial.degreeOf_le_iff.mp (hr_ml i)) m₀ hm₀
      omega
    · rw [Finsupp.notMem_support_iff.mp (hsupp_eq.symm ▸ hi), Finsupp.notMem_support_iff.mp hi]
  refine ⟨K, L, hdisj_KL, hK_card, hL_card, m₀.filter (· ∉ K ∪ L), r.coeff m₀,
    MvPolynomial.mem_support_iff.mp hm₀,
    fun i hi => Finsupp.filter_apply_neg (fun x => x ∉ K ∪ L) m₀ (not_not.mpr hi), ?_⟩
  rw [proj_eq_sum, Finset.sum_eq_single m₀]
  · intro m hm hne
    exfalso
    exact hne (huniq m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2)
  · intro hnot
    exact absurd (Finset.mem_filter.mpr ⟨hm₀, hm₀_agree⟩) hnot

end Claims17And18

section Lemma14AndTheorem3

/-- Evaluating a single nonzero monomial supported outside `K ∪ L` at `zoomPoint a K L z`
(`z ≠ 0`) gives a nonzero value when `a` is injective. -/
private theorem eval_monomial_zoomPoint_ne_zero {a : Fin n → F} (ha : Function.Injective a)
    {K L : Finset (Fin n)} {z : F} (hz : z ≠ 0) {m' : Fin n →₀ ℕ} {c : F}
    (hc : c ≠ 0) (hm' : ∀ i ∈ K ∪ L, m' i = 0) :
    MvPolynomial.eval (zoomPoint a K L z) (MvPolynomial.monomial m' c) ≠ 0 := by
  rw [MvPolynomial.eval_monomial]
  refine mul_ne_zero hc ?_
  rw [Finsupp.prod]
  refine Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ ?_
  have hi_not : i ∉ K ∪ L := fun h => Finsupp.mem_support_iff.mp hi (hm' i h)
  have hiK : i ∉ K := fun h => hi_not (Finset.mem_union_left L h)
  have hiL : i ∉ L := fun h => hi_not (Finset.mem_union_right K h)
  rw [zoomPoint_apply]
  refine div_ne_zero (mul_ne_zero hz ?_) ?_
  · refine Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h =>
      hiK ((ha h) ▸ (Finset.mem_sdiff.mp hj).1)
  · refine Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h =>
      hiL ((ha h) ▸ (Finset.mem_sdiff.mp hj).1)

private theorem pderivFinset_add (s : Finset (Fin n)) (u v : MvPolynomial (Fin n) F) :
    pderivFinset s (u + v) = pderivFinset s u + pderivFinset s v := by
  simp only [pderivFinset_eq_fold]
  induction s.toList with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons, ih, map_add]

private theorem pderivFinset_zero (s : Finset (Fin n)) :
    pderivFinset s (0 : MvPolynomial (Fin n) F) = 0 := by
  simp only [pderivFinset_eq_fold]
  induction s.toList with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons, ih, map_zero]

private theorem pderivFinset_sum {ι : Type*} (t : Finset ι) (s : Finset (Fin n))
    (f : ι → MvPolynomial (Fin n) F) :
    pderivFinset s (∑ j ∈ t, f j) = ∑ j ∈ t, pderivFinset s (f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, pderivFinset_zero]
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, pderivFinset_add, ih]

/-- **Lemma 14**: A nonzero homogeneous degree-`d` multilinear polynomial `p` lies in
`Van[RFE_l^k]` if and only if `l < d < n - k` and for all disjoint `K, L ⊆ Fin n` with
`K.card = k` and `L.card = l`, `(∂p / ∂L)|_{K ← 0}` vanishes at `zoomPoint a K L 1`. -/
theorem lemma14_homogeneous_multilinear_mem_iff {a : Fin n → F} (ha : Function.Injective a)
    {k l d : ℕ} {p : MvPolynomial (Fin n) F}
    (hp_ne : p ≠ 0) (hp_hom : p.IsHomogeneous d) (hp_ml : IsMultilinear p) :
    p ∈ rfeVanishingIdeal a k l ↔
      (l < d ∧ d < n - k) ∧
      ∀ K L : Finset (Fin n), Disjoint K L → K.card = k → L.card = l →
        MvPolynomial.eval (zoomPoint a K L 1) (evalZeroOn K (pderivFinset L p)) = 0 := by
  classical
  constructor
  · intro hp_van
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · -- `l < d`: if `d ≤ l`, pick `m ∈ p.support` and zoom with `K = ∅, L = m.support`.
      by_contra hle
      push Not at hle
      rcases MvPolynomial.support_nonempty.mpr hp_ne with ⟨m, hm⟩
      have hm_card : m.support.card = d := multilinear_support_card hp_hom hp_ml hm
      let K : Finset (Fin n) := ∅
      let L : Finset (Fin n) := m.support
      have hproj_eq :
          proj (K ∪ L) (∑ i ∈ L, Finsupp.single i 1) p = MvPolynomial.C (p.coeff m) := by
        rw [proj_eq_sum, Finset.sum_eq_single m]
        · have hfilt0 : m.filter (· ∉ K ∪ L) = 0 := by
            ext i
            by_cases hi : i ∈ K ∪ L
            · rw [Finsupp.filter_apply_neg (fun x => x ∉ K ∪ L) m (not_not.mpr hi)]; rfl
            · rw [Finsupp.filter_apply_pos (fun x => x ∉ K ∪ L) m hi,
                Finsupp.notMem_support_iff.mp (by simpa only [K, Finset.empty_union] using hi)]; rfl
          rw [hfilt0, MvPolynomial.monomial_zero']
        · intro m' hm' hne
          exfalso
          have hm'_supp := (Finset.mem_filter.mp hm').1
          have hm'_ag := (Finset.mem_filter.mp hm').2
          have hsub : L ⊆ m'.support := fun i hi => by
            rw [Finsupp.mem_support_iff, hm'_ag i (Finset.mem_union_right K hi),
              sum_single_apply_mt, ite_eq_left hi]
            exact one_ne_zero
          have hm'_card : m'.support.card = d := multilinear_support_card hp_hom hp_ml hm'_supp
          have hsupp_eq : m'.support = L :=
            (Finset.eq_of_subset_of_card_le hsub (by rw [hm'_card, hm_card])).symm
          apply hne
          ext i
          by_cases hi : i ∈ L
          · have h1 : 0 < m' i :=
              Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hsupp_eq.symm ▸ hi))
            have h2 : m' i ≤ 1 := (MvPolynomial.degreeOf_le_iff.mp (hp_ml i)) m' hm'_supp
            have h3 : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
            have h4 : m i ≤ 1 := (MvPolynomial.degreeOf_le_iff.mp (hp_ml i)) m hm
            omega
          · rw [Finsupp.notMem_support_iff.mp (hsupp_eq.symm ▸ hi),
              Finsupp.notMem_support_iff.mp hi]
        · intro hnot
          refine absurd (Finset.mem_filter.mpr ⟨hm, fun i hi => ?_⟩) hnot
          have hiL : i ∈ L := by simpa only [K, Finset.empty_union] using hi
          rw [sum_single_apply_mt, ite_eq_left hiL]
          have h1 : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hiL)
          have h2 : m i ≤ 1 := (MvPolynomial.degreeOf_le_iff.mp (hp_ml i)) m hm
          omega
      have hhit : rfeHits a K.card L.card p := by
        refine lemma16_zoom_multilinear ha hp_ml (Finset.disjoint_empty_left L) (z := 1) ?_
        rw [MvPolynomial.aeval_eq_eval, evalZeroOn_pderivFinset_eq_proj hp_ml, hproj_eq,
          MvPolynomial.eval_C]
        exact MvPolynomial.mem_support_iff.mp hm
      exact rfeHits_mono (by simp only [K, Finset.card_empty, Nat.zero_le])
        (by rw [hm_card]; exact hle) hhit hp_van
    · -- `d < n - k`: if `n - k ≤ d`, pick `m ∈ p.support`, zoom with `K = m.supportᶜ, L = ∅`.
      by_contra hge
      push Not at hge
      rcases MvPolynomial.support_nonempty.mpr hp_ne with ⟨m, hm⟩
      have hm_card : m.support.card = d := multilinear_support_card hp_hom hp_ml hm
      let K : Finset (Fin n) := m.supportᶜ
      let L : Finset (Fin n) := ∅
      have hK_card : K.card ≤ k := by
        rw [Finset.card_compl, Fintype.card_fin, hm_card]; omega
      have hproj_eq : proj (K ∪ L) (∑ i ∈ L, Finsupp.single i 1) p =
          MvPolynomial.monomial m (p.coeff m) := by
        rw [proj_eq_sum, Finset.sum_eq_single m]
        · have hfilt : m.filter (· ∉ K ∪ L) = m := by
            ext i
            by_cases hi : i ∈ K ∪ L
            · rw [Finsupp.filter_apply_neg (fun x => x ∉ K ∪ L) m (not_not.mpr hi)]
              have hiK : i ∈ K := by simpa only [L, Finset.union_empty] using hi
              exact (Finsupp.notMem_support_iff.mp (Finset.mem_compl.mp hiK)).symm
            · exact Finsupp.filter_apply_pos (fun x => x ∉ K ∪ L) m hi
          rw [hfilt]
        · intro m' hm' hne
          exfalso
          have hm'_supp := (Finset.mem_filter.mp hm').1
          have hm'_ag := (Finset.mem_filter.mp hm').2
          have hsub : m'.support ⊆ m.support := by
            intro i hi
            by_contra hnot
            have hiK : i ∈ K := Finset.mem_compl.mpr hnot
            have h0 : m' i = 0 := by
              rw [hm'_ag i (Finset.mem_union_left L hiK), Finset.sum_empty]; rfl
            exact Finsupp.mem_support_iff.mp hi h0
          have hm'_card : m'.support.card = d := multilinear_support_card hp_hom hp_ml hm'_supp
          have hsupp_eq : m'.support = m.support :=
            Finset.eq_of_subset_of_card_le hsub (by rw [hm'_card, hm_card])
          apply hne
          ext i
          by_cases hi : i ∈ m.support
          · have h1 : 0 < m' i :=
              Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hsupp_eq.symm ▸ hi))
            have h2 : m' i ≤ 1 := (MvPolynomial.degreeOf_le_iff.mp (hp_ml i)) m' hm'_supp
            have h3 : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
            have h4 : m i ≤ 1 := (MvPolynomial.degreeOf_le_iff.mp (hp_ml i)) m hm
            omega
          · rw [Finsupp.notMem_support_iff.mp (hsupp_eq.symm ▸ hi),
              Finsupp.notMem_support_iff.mp hi]
        · intro hnot
          refine absurd (Finset.mem_filter.mpr ⟨hm, fun i hi => ?_⟩) hnot
          have hiK : i ∈ K := by simpa only [L, Finset.union_empty] using hi
          rw [Finset.sum_empty, Finsupp.notMem_support_iff.mp (Finset.mem_compl.mp hiK)]; rfl
      have hhit : rfeHits a K.card L.card p := by
        refine lemma16_zoom_multilinear ha hp_ml (Finset.disjoint_empty_right K) (z := 1) ?_
        rw [MvPolynomial.aeval_eq_eval, evalZeroOn_pderivFinset_eq_proj hp_ml, hproj_eq]
        exact eval_monomial_zoomPoint_ne_zero ha one_ne_zero (MvPolynomial.mem_support_iff.mp hm)
          fun i hi => by
            have hiK : i ∈ K := by simpa only [L, Finset.union_empty] using hi
            exact Finsupp.notMem_support_iff.mp (Finset.mem_compl.mp hiK)
      exact rfeHits_mono hK_card (by simp only [L, Finset.card_empty, Nat.zero_le]) hhit hp_van
    · -- Condition 2: contrapositive of Lemma 16.
      intro K L hdisj hK hL
      by_contra hne
      have hhit := lemma16_zoom_multilinear ha hp_ml hdisj
        (by rw [MvPolynomial.aeval_eq_eval]; exact hne)
      rw [hK, hL] at hhit
      exact hhit hp_van
  · rintro ⟨⟨hld, hdnk⟩, heval⟩
    rcases claim17_multilinear_decomposition ha hld hdnk hp_hom hp_ml with
      ⟨p₀, r, hp_eq, hp₀_van, hp₀_hom, hp₀_ml, hr_hom, hr_ml, hr_cored⟩
    have hr0 : r = 0 := by
      by_contra hr_ne
      rcases claim18_cored_single_monomial_proj hld hdnk hr_ne hr_hom hr_ml hr_cored with
        ⟨K, L, hdisj, hK, hL, m', c, hc_ne, hm'_out, hproj_r⟩
      have hp₀_eval0 :
          MvPolynomial.eval (zoomPoint a K L 1) (evalZeroOn K (pderivFinset L p₀)) = 0 := by
        by_contra hne
        have hhit := lemma16_zoom_multilinear ha hp₀_ml hdisj
          (by rw [MvPolynomial.aeval_eq_eval]; exact hne)
        rw [hK, hL] at hhit
        exact hhit hp₀_van
      have hp_eval0 := heval K L hdisj hK hL
      have hlin : evalZeroOn K (pderivFinset L p) =
          evalZeroOn K (pderivFinset L p₀) + evalZeroOn K (pderivFinset L r) := by
        rw [hp_eq, pderivFinset_add, evalZeroOn_apply, map_add]; rfl
      rw [hlin, map_add, hp₀_eval0, zero_add, evalZeroOn_pderivFinset_eq_proj hr_ml, hproj_r]
        at hp_eval0
      exact eval_monomial_zoomPoint_ne_zero ha one_ne_zero hc_ne hm'_out hp_eval0
    rw [hp_eq, hr0, add_zero]
    exact hp₀_van

/-- For a multilinear polynomial `p` that is homogeneous of degree `d` and disjoint `K, L` with
`L.card = l ≤ d`, `(∂p / ∂L)|_{K ← 0}` is homogeneous of degree `d - l`. -/
private theorem isHomogeneous_evalZeroOn_pderivFinset {d : ℕ} {p : MvPolynomial (Fin n) F}
    (hp_hom : p.IsHomogeneous d) (hp_ml : IsMultilinear p)
    {K L : Finset (Fin n)} (hle : L.card ≤ d) :
    (evalZeroOn K (pderivFinset L p)).IsHomogeneous (d - L.card) := by
  rw [evalZeroOn_pderivFinset_eq_proj hp_ml]
  intro e he
  rw [coeff_proj] at he
  split_ifs at he with heKL
  · set mL : Fin n →₀ ℕ := ∑ i ∈ L, Finsupp.single i 1
    set m := mL.filter (· ∈ K ∪ L) + e
    have hm_deg : ∑ i ∈ m.support, m i = d := by
      have hw := hp_hom he
      simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using hw
    have hmL_filt : mL.filter (· ∈ K ∪ L) = mL := by
      ext i
      by_cases hi : i ∈ K ∪ L
      · exact Finsupp.filter_apply_pos (fun x => x ∈ K ∪ L) mL hi
      · rw [Finsupp.filter_apply_neg (fun x => x ∈ K ∪ L) mL hi, sum_single_apply_mt,
          ite_eq_right (fun hiL => hi (Finset.mem_union_right K hiL))]
    have hsum_all : ∀ f : Fin n →₀ ℕ, ∑ i ∈ f.support, f i = ∑ i : Fin n, f i := fun f =>
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
    have hmL_sum : ∑ i : Fin n, mL i = L.card := by
      have hc : ∑ i : Fin n, mL i = ∑ i ∈ L, 1 := by
        rw [← Finset.sum_subset (Finset.subset_univ L)]
        · refine Finset.sum_congr rfl fun i hi => by rw [sum_single_apply_mt, ite_eq_left hi]
        · intro i _ hi; rw [sum_single_apply_mt, ite_eq_right hi]
      rw [hc, Finset.sum_const, smul_eq_mul, mul_one]
    have hadd_sum : ∑ i : Fin n, m i = (∑ i : Fin n, mL i) + ∑ i : Fin n, e i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [m, hmL_filt, Finsupp.add_apply]
    have he_sum : ∑ i ∈ e.support, e i = d - L.card := by
      rw [hsum_all] at hm_deg ⊢
      omega
    simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using he_sum
  · exact absurd rfl he

/-- Linearity of `evalZeroOn K (pderivFinset L ·)` over finite sums. -/
private theorem evalZeroOn_pderivFinset_sum {ι : Type*} (s : Finset ι)
    (K L : Finset (Fin n)) (f : ι → MvPolynomial (Fin n) F) :
    evalZeroOn K (pderivFinset L (∑ j ∈ s, f j)) =
      ∑ j ∈ s, evalZeroOn K (pderivFinset L (f j)) := by
  rw [pderivFinset_sum, evalZeroOn_apply, map_sum]
  rfl

private theorem poly_natDegree_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → F[X]) (M : ℕ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ M) :
    (∑ i ∈ s, f i).natDegree ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Polynomial.natDegree_zero, Nat.zero_le]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact Polynomial.natDegree_add_le_of_degree_le
      (by exact_mod_cast (hf x (Finset.mem_insert_self x s)))
      (by exact_mod_cast (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- **Theorem 3 (Membership Test for `Van[RFE_l^k]`)**: Let `a : Fin n → F` be injective,
`p ∈ F[x_1, ..., x_n]` multilinear, and `Z ⊆ F` a set of at least `n - k - l - 1` nonzero
elements. Then `p ∈ Van[RFE_l^k]` if and only if:
1. every homogeneous component of `p` of degree `≤ l` or `≥ n - k` is zero; and
2. for every disjoint `K, L ⊆ Fin n` with `K.card = k` and `L.card = l`, and every `z ∈ Z`,
   `(∂p / ∂L)|_{K ← 0}` vanishes at `zoomPoint a K L z`. -/
theorem theorem3_membership_test {a : Fin n → F} (ha : Function.Injective a) {k l : ℕ}
    {p : MvPolynomial (Fin n) F} (hp_ml : IsMultilinear p)
    {Z : Finset F} (hZ_nz : ∀ z ∈ Z, z ≠ 0) (hZ_card : n - k - l - 1 ≤ Z.card) :
    p ∈ rfeVanishingIdeal a k l ↔
      (∀ d : ℕ, d ≤ l ∨ n - k ≤ d → MvPolynomial.homogeneousComponent d p = 0) ∧
      ∀ K L : Finset (Fin n), Disjoint K L → K.card = k → L.card = l → ∀ z ∈ Z,
        MvPolynomial.eval (zoomPoint a K L z) (evalZeroOn K (pderivFinset L p)) = 0 := by
  classical
  rw [prop15_mem_rfeVanishingIdeal_iff_homogeneousComponent]
  have hcomp_eval :
      (∀ d : ℕ, d ≤ l ∨ n - k ≤ d → MvPolynomial.homogeneousComponent d p = 0) →
      ∀ K L : Finset (Fin n), Disjoint K L → K.card = k → L.card = l → ∀ z : F,
        MvPolynomial.eval (zoomPoint a K L z) (evalZeroOn K (pderivFinset L p)) =
        ∑ d ∈ Finset.Ioo l (n - k),
          z ^ (d - l) *
            MvPolynomial.eval (zoomPoint a K L 1)
              (evalZeroOn K (pderivFinset L (MvPolynomial.homogeneousComponent d p))) := by
    intro hdeg K L hdisj _ hL z
    have hp_sum : p = ∑ d ∈ Finset.Ioo l (n - k), MvPolynomial.homogeneousComponent d p := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
      have hzero_out : ∀ d, d ∉ Finset.Ioo l (n - k) →
          MvPolynomial.homogeneousComponent d p = 0 := fun d hd => by
        rw [Finset.mem_Ioo] at hd
        exact hdeg d (by omega)
      have hzero_hi : ∀ d, p.totalDegree + 1 ≤ d →
          MvPolynomial.homogeneousComponent d p = 0 := fun d hd => by
        ext e
        rw [MvPolynomial.coeff_homogeneousComponent]
        simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
        split_ifs with he
        · by_contra hne0
          have hle : e.degree ≤ p.totalDegree :=
            Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ c => c)
              (MvPolynomial.mem_support_iff.mpr hne0)
          omega
        · rfl
      let U := Finset.range (p.totalDegree + 1) ∪ Finset.Ioo l (n - k)
      have h1 : ∑ d ∈ Finset.range (p.totalDegree + 1), MvPolynomial.homogeneousComponent d p =
          ∑ d ∈ U, MvPolynomial.homogeneousComponent d p :=
        Finset.sum_subset Finset.subset_union_left fun d _ hd =>
          hzero_hi d (by simpa only [Finset.mem_range, not_lt] using hd)
      have h2 : ∑ d ∈ Finset.Ioo l (n - k), MvPolynomial.homogeneousComponent d p =
          ∑ d ∈ U, MvPolynomial.homogeneousComponent d p :=
        Finset.sum_subset Finset.subset_union_right fun d _ hd => hzero_out d hd
      rw [h1, ← h2]
    conv_lhs => rw [hp_sum]
    rw [evalZeroOn_pderivFinset_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hld : l < d := (Finset.mem_Ioo.mp hd).1
    have hcomp_ml := isMultilinear_homogeneousComponent hp_ml d
    have hcomp_hom := isHomogeneous_evalZeroOn_pderivFinset
      (MvPolynomial.homogeneousComponent_isHomogeneous d p) hcomp_ml (K := K) (L := L) (by omega)
    have hzp : zoomPoint a K L z = fun i => z * zoomPoint a K L 1 i := by
      ext i; simp only [zoomPoint_apply, one_mul, mul_div_assoc]
    rw [hzp, ← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval,
      aeval_smul_of_isHomogeneous hcomp_hom z (zoomPoint a K L 1), hL]
  constructor
  · intro hall
    have hdeg : ∀ d : ℕ, d ≤ l ∨ n - k ≤ d → MvPolynomial.homogeneousComponent d p = 0 := by
      intro d hd
      by_contra hne
      have hcond := (lemma14_homogeneous_multilinear_mem_iff ha hne
        (MvPolynomial.homogeneousComponent_isHomogeneous d p)
        (isMultilinear_homogeneousComponent hp_ml d)).mp (hall d)
      omega
    refine ⟨hdeg, fun K L hdisj hK hL z _ => ?_⟩
    rw [hcomp_eval hdeg K L hdisj hK hL z]
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hcomp0 : MvPolynomial.homogeneousComponent d p = 0
    · rw [hcomp0, pderivFinset_zero, evalZeroOn_apply, map_zero, map_zero, mul_zero]
    · have hcond := (lemma14_homogeneous_multilinear_mem_iff ha hcomp0
        (MvPolynomial.homogeneousComponent_isHomogeneous d p)
        (isMultilinear_homogeneousComponent hp_ml d)).mp (hall d)
      rw [hcond.2 K L hdisj hK hL, mul_zero]
  · rintro ⟨hdeg, hevalZ⟩ d
    by_cases hcomp0 : MvPolynomial.homogeneousComponent d p = 0
    · rw [hcomp0]; exact Ideal.zero_mem _
    · have hd_in : l < d ∧ d < n - k := by
        by_contra hnot
        exact hcomp0 (hdeg d (by omega))
      rw [lemma14_homogeneous_multilinear_mem_iff ha hcomp0
        (MvPolynomial.homogeneousComponent_isHomogeneous d p)
        (isMultilinear_homogeneousComponent hp_ml d)]
      refine ⟨hd_in, fun K L hdisj hK hL => ?_⟩
      let c : ℕ → F := fun j =>
        MvPolynomial.eval (zoomPoint a K L 1)
          (evalZeroOn K (pderivFinset L (MvPolynomial.homogeneousComponent j p)))
      let q' : F[X] := ∑ j ∈ Finset.Ioo l (n - k), Polynomial.C (c j) * Polynomial.X ^ (j - l - 1)
      have hq'_roots : ∀ z ∈ Z, q'.eval z = 0 := by
        intro z hz
        have hsum0 := hevalZ K L hdisj hK hL z hz
        rw [hcomp_eval hdeg K L hdisj hK hL z] at hsum0
        have hmul : z * q'.eval z = 0 := by
          have heval_sum : q'.eval z =
              ∑ j ∈ Finset.Ioo l (n - k),
                (Polynomial.C (c j) * Polynomial.X ^ (j - l - 1)).eval z :=
            map_sum (Polynomial.evalRingHom z) _ _
          rw [heval_sum, Finset.mul_sum]
          refine Eq.trans ?_ hsum0
          refine Finset.sum_congr rfl fun j hj => ?_
          have hlj : l < j := (Finset.mem_Ioo.mp hj).1
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X, c]
          rw [← mul_assoc, mul_comm z (c j), mul_assoc, ← pow_succ', show j - l - 1 + 1 = j - l by
            omega, mul_comm]
        exact (mul_eq_zero.mp hmul).resolve_left (hZ_nz z hz)
      have hq'_deg : q'.natDegree ≤ n - k - l - 2 := by
        refine poly_natDegree_finset_sum_le _ _ _ fun j hj => ?_
        have h1 := (Finset.mem_Ioo.mp hj).1
        have h2 := (Finset.mem_Ioo.mp hj).2
        calc (Polynomial.C (c j) * Polynomial.X ^ (j - l - 1)).natDegree
            ≤ (Polynomial.C (c j)).natDegree + (Polynomial.X ^ (j - l - 1)).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + (j - l - 1) := by
              rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
          _ ≤ n - k - l - 2 := by omega
      have hq'0 : q' = 0 := by
        by_contra hq'_ne
        have hsub : Z.val ⊆ q'.roots := by
          intro z hz
          exact (Polynomial.mem_roots hq'_ne).mpr (hq'_roots z hz)
        have hle1 : Z.card ≤ q'.roots.card :=
          Multiset.card_le_card ((Multiset.le_iff_subset Z.nodup).mpr hsub)
        have hle2 : q'.roots.card ≤ q'.natDegree := Polynomial.card_roots' q'
        have hpos : 2 ≤ n - k - l := by omega
        omega
      have hcoeff0 : q'.coeff (d - l - 1) = 0 := by rw [hq'0, Polynomial.coeff_zero]
      rw [poly_finset_sum_coeff, Finset.sum_eq_single d] at hcoeff0
      · simpa only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one, c] using hcoeff0
      · intro j hj hne
        have hj1 := (Finset.mem_Ioo.mp hj).1
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right (show d - l - 1 ≠ j - l - 1 by omega), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_Ioo.mpr hd_in) hnot

end Lemma14AndTheorem3

end Papers.lipics_itcs_2022_119
