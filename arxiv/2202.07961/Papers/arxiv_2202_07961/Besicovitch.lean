module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Balaji, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "Identity Testing for Radical Expressions", arXiv:2202.07961,
   https://arxiv.org/abs/2202.07961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07961.SplittingPrimes

import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Capelli's Criterion and Besicovitch's Real-Radical Independence (`arXiv:2202.07961`)

This module formalizes the real-radical Galois theory and soundness results of Section 3 of
N. Balaji, K. Nosan, M. Shirmohammadi, and J. Worrell, *"Identity Testing for Radical Expressions"*
(`arXiv:2202.07961`):

- `irreducible_X_pow_sub_C_real_subfield`: Capelli's criterion for positive real radicands over any
  intermediate field `F ⊆ ℝ`.
- `besicovitch_prime_power_radicals`: Besicovitch's real-radical independence theorem.
- `irreducible_X_pow_sub_over_prev_realRadicalField`: Blömer Lemma 4.6 (`conp.tex:87`).
- `jointly_transitive_galois` (`lem:jtrans`): joint transitivity of `Gal(K/ℚ)` on tuples of roots
  `(α₁, ..., α_k)` with `α_i ^ d_i = a_i`.
- `rit_soundness` (`th:RIT-soundess`): soundness and norm-divisibility for evaluating an integer
  polynomial at roots modulo a completely split prime `p`.

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Polynomial NumberField
open scoped IntermediateField NumberField

namespace Papers.arxiv_2202_07961

/-! ### 1. Helper lemmas on multiset norms and Capelli's criterion -/

/-- The norm of a product of complex numbers equals the product of their norms. -/
theorem norm_multiset_prod_complex (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

/-- Adjoining `s` over an intermediate field `K ⊆ E` and restricting scalars to `F` equals
adjoining `K ∪ s` over `F`. -/
theorem adjoin_restrictScalars_eq {F E : Type*} [Field F] [Field E] [Algebra F E]
    (K : IntermediateField F E) (s : Set E) :
    (IntermediateField.adjoin K s).restrictScalars F =
      IntermediateField.adjoin F ((K : Set E) ∪ s) := by
  refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.mpr ?_)
  · intro z hz
    change z ∈ IntermediateField.adjoin K s at hz
    let M : IntermediateField K E :=
      { (IntermediateField.adjoin F ((K : Set E) ∪ s)).toSubfield with
        algebraMap_mem' := fun x => IntermediateField.subset_adjoin F _ (Or.inl x.2) }
    have hle : IntermediateField.adjoin K s ≤ M :=
      IntermediateField.adjoin_le_iff.mpr fun x hx =>
        IntermediateField.subset_adjoin F _ (Or.inr hx)
    exact hle hz
  · rintro x (hx | hx)
    · exact IntermediateField.algebraMap_mem _ (⟨x, hx⟩ : K)
    · exact IntermediateField.subset_adjoin K s hx

/-- **Capelli's criterion for positive real radicands**: over any intermediate field `F ⊆ ℝ`,
if `a ∈ F` is strictly positive and `a` is not a `p`-th power in `F` for any prime `p ∣ d`,
then `X ^ d - C a` is irreducible in `F[X]`. -/
theorem irreducible_X_pow_sub_C_real_subfield (F : IntermediateField ℚ ℝ) {a : F}
    (ha : (0 : ℝ) < (a : ℝ)) {d : ℕ} (hd : 0 < d)
    (hnp : ∀ p : ℕ, p.Prime → p ∣ d → ∀ x : F, x ^ p ≠ a) :
    Irreducible (Polynomial.X ^ d - Polynomial.C a : Polynomial F) := by
  have hmon : (Polynomial.X ^ d - Polynomial.C a : Polynomial F).Monic :=
    Polynomial.monic_X_pow_sub_C a hd.ne'
  have hdeg : (Polynomial.X ^ d - Polynomial.C a : Polynomial F).natDegree = d :=
    Polynomial.natDegree_X_pow_sub_C a
  by_cases hd1 : d = 1
  · subst hd1
    simpa using Polynomial.irreducible_X_sub_C a
  have hnotunit : ¬ IsUnit (Polynomial.X ^ d - Polynomial.C a : Polynomial F) := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]
    intro h0
    exact hd.ne' (Nat.cast_injective h0)
  by_contra hred
  have hfac : ∃ g h : Polynomial F, g.Monic ∧ 1 ≤ g.natDegree ∧ g.natDegree < d ∧
      Polynomial.X ^ d - Polynomial.C a = g * h := by
    rw [irreducible_iff] at hred
    push Not at hred
    obtain ⟨g₀, h₀, hgh, hg0_nu, hh0_nu⟩ := hred hnotunit
    have hg0_ne : g₀ ≠ 0 := by rintro rfl; exact hmon.ne_zero (by simpa using hgh)
    have hh0_ne : h₀ ≠ 0 := by rintro rfl; exact hmon.ne_zero (by simpa using hgh)
    have hg0_pos : 1 ≤ g₀.natDegree := by
      by_contra h0
      have hd0 : g₀.natDegree = 0 := by omega
      exact hg0_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hg0_ne, hd0]; rfl))
    have hh0_pos : 1 ≤ h₀.natDegree := by
      by_contra h0
      have hd0 : h₀.natDegree = 0 := by omega
      exact hh0_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hh0_ne, hd0]; rfl))
    have hsum : g₀.natDegree + h₀.natDegree = d := by
      rw [← hdeg, hgh, Polynomial.natDegree_mul hg0_ne hh0_ne]
    let c := g₀.leadingCoeff
    have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0_ne
    refine ⟨Polynomial.C c⁻¹ * g₀, Polynomial.C c * h₀, ?_, ?_, ?_, ?_⟩
    · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      exact inv_mul_cancel₀ hc
    · rw [Polynomial.natDegree_C_mul (inv_ne_zero hc)]; exact hg0_pos
    · rw [Polynomial.natDegree_C_mul (inv_ne_zero hc)]; omega
    · rw [hgh]
      calc g₀ * h₀ = 1 * (g₀ * h₀) := (one_mul _).symm
        _ = Polynomial.C (c⁻¹ * c) * (g₀ * h₀) := by rw [inv_mul_cancel₀ hc, map_one]
        _ = (Polynomial.C c⁻¹ * g₀) * (Polynomial.C c * h₀) := by rw [map_mul]; ring
  rcases hfac with ⟨g, h, hg_mon, hg_ge1, hg_lt, hgh⟩
  let emb : F →+* ℂ := Complex.ofRealHom.comp F.subtype
  let α : ℝ := (a : ℝ) ^ ((d : ℝ)⁻¹)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos ha _
  have hα_pow : α ^ d = (a : ℝ) := by
    dsimp only [α]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_one]
  let gC := g.map emb
  have hgC_mon : gC.Monic := hg_mon.map emb
  have hgC_deg : gC.natDegree = g.natDegree := hg_mon.natDegree_map emb
  have hgC_splits : gC.Splits := IsAlgClosed.splits gC
  have hgC_roots_norm : ∀ z ∈ gC.roots, ‖z‖ = α := by
    intro z hz
    have hz_g : gC.eval z = 0 := (Polynomial.mem_roots hgC_mon.ne_zero).mp hz
    have hz_f : (Polynomial.X ^ d - Polynomial.C (emb a)).eval z = 0 := by
      have hm := congrArg (Polynomial.map emb) hgh
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        Polynomial.map_mul] at hm
      rw [hm, Polynomial.eval_mul, hz_g, zero_mul]
    have hzd : z ^ d = ((a : ℝ) : ℂ) := by
      have h1 : z ^ d - ((a : ℝ) : ℂ) = 0 := by
        have hcoe : emb a = ((a : ℝ) : ℂ) := rfl
        rw [hcoe] at hz_f
        simpa [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C] using hz_f
      exact sub_eq_zero.mp h1
    have hnorm_pow : ‖z‖ ^ d = α ^ d := by
      rw [← norm_pow, hzd, Complex.norm_real, Real.norm_of_nonneg ha.le, hα_pow]
    exact (pow_left_inj₀ (norm_nonneg z) hα_pos.le hd.ne').mp hnorm_pow
  have hg0_norm : |(g.coeff 0 : ℝ)| = α ^ g.natDegree := by
    have hcoeff : gC.coeff 0 = (-1 : ℂ) ^ gC.natDegree * gC.roots.prod := by
      have hfacC := Polynomial.Splits.eq_prod_roots hgC_splits
      rw [hgC_mon.leadingCoeff, map_one, one_mul] at hfacC
      have h0 := congrArg (Polynomial.eval 0) hfacC
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_multiset_prod,
        Multiset.map_map] at h0
      simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at h0
      have hprod : (gC.roots.map fun r => (0 : ℂ) - r).prod =
          (-1 : ℂ) ^ gC.roots.card * gC.roots.prod := by
        have : (gC.roots.map fun r => (0 : ℂ) - r) = gC.roots.map fun r => (-1 : ℂ) * r := by
          congr 1; ext r; ring
        rw [this, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
          Multiset.map_id']
      have hcard : gC.roots.card = gC.natDegree :=
        (Polynomial.Splits.natDegree_eq_card_roots hgC_splits).symm
      rw [← hcard]
      exact h0.trans hprod
    have hnorm0 : ‖gC.coeff 0‖ = α ^ g.natDegree := by
      rw [hcoeff, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_multiset_prod_complex]
      have hmap_const : gC.roots.map norm = Multiset.replicate gC.roots.card α := by
        rw [Multiset.eq_replicate]
        exact ⟨by simp, fun x hx => by
          rcases Multiset.mem_map.mp hx with ⟨z, hz, rfl⟩
          exact hgC_roots_norm z hz⟩
      rw [hmap_const, Multiset.prod_replicate,
        ← Polynomial.Splits.natDegree_eq_card_roots hgC_splits, hgC_deg]
    have hgC0 : gC.coeff 0 = (((g.coeff 0 : F) : ℝ) : ℂ) := by
      rw [Polynomial.coeff_map]; rfl
    rw [hgC0, Complex.norm_real, Real.norm_eq_abs] at hnorm0
    exact hnorm0
  have hαk_mem : α ^ g.natDegree ∈ F := by
    rcases abs_cases (g.coeff 0 : ℝ) with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · rw [← hg0_norm, hpos]; exact (g.coeff 0).2
    · rw [← hg0_norm, hneg]; exact F.neg_mem (g.coeff 0).2
  let k := g.natDegree
  let r := Nat.gcd k d
  have hr_dvd : r ∣ d := Nat.gcd_dvd_right k d
  have hr_lt : r < d := lt_of_le_of_lt (Nat.gcd_le_left d (by omega)) hg_lt
  have hq_gt1 : 1 < d / r := by
    have hr_pos : 0 < r := Nat.gcd_pos_of_pos_right k hd
    have hmul : r * (d / r) = d := Nat.mul_div_cancel' hr_dvd
    nlinarith
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : d / r ≠ 1)
  have hp_dvd_d : p ∣ d := dvd_trans hp_dvd (Nat.div_dvd_of_dvd hr_dvd)
  let u : ℤ := Nat.gcdA k d
  let v : ℤ := Nat.gcdB k d
  have hbez : (r : ℤ) = (k : ℤ) * u + (d : ℤ) * v := Nat.gcd_eq_gcd_ab k d
  have hαr_eq : ((α ^ k : ℝ) ^ u) * ((a : ℝ) ^ v) = α ^ r := by
    rw [← hα_pow, ← zpow_natCast α k, ← zpow_natCast α d, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ hα_pos.ne', ← hbez, zpow_natCast]
  have hαr_mem : α ^ r ∈ F := by
    rw [← hαr_eq]
    exact F.mul_mem (F.toSubfield.zpow_mem hαk_mem u) (F.toSubfield.zpow_mem a.2 v)
  rcases hp_dvd with ⟨m, hm⟩
  let x : F := ⟨(α ^ r) ^ m, F.pow_mem hαr_mem m⟩
  have hxp : x ^ p = a := by
    apply Subtype.ext
    change ((α ^ r) ^ m) ^ p = (a : ℝ)
    rw [← pow_mul, ← pow_mul, mul_comm m p, ← hm, Nat.mul_div_cancel' hr_dvd, hα_pow]
  exact hnp p hp_prime hp_dvd_d x hxp

/-! ### 2. Kummer step and Besicovitch's theorem -/

/-- Helper: adjoining a primitive `p`-th root of unity to any `Fc : IntermediateField ℚ ℂ` has
degree strictly less than `p`. -/
private lemma finrank_adjoin_primRoot_lt (Fc : IntermediateField ℚ ℂ) {p : ℕ} (hp : p.Prime) :
    Module.finrank Fc (Fc⟮primitiveRootOfUnityC p⟯ : IntermediateField Fc ℂ) < p := by
  have hp_pos : 0 < p := hp.pos
  let ζ : ℂ := primitiveRootOfUnityC p
  have hζ : IsPrimitiveRoot ζ p := isPrimitiveRoot_primitiveRootOfUnityC hp.ne_zero
  have hζ_poly :
      Polynomial.aeval ζ (∑ i ∈ Finset.range p, (Polynomial.X : Polynomial Fc) ^ i) = 0 := by
    have hmul : (ζ - 1) * (∑ i ∈ Finset.range p, ζ ^ i) = 0 := by
      rw [mul_comm, geom_sum_mul, hζ.pow_eq_one, sub_self]
    have hζ_ne1 : ζ ≠ 1 := hζ.ne_one hp.one_lt
    have hsum0 : ∑ i ∈ Finset.range p, ζ ^ i = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hζ_ne1)
    simpa [map_sum] using hsum0
  have hζ_int : IsIntegral Fc ζ := by
    refine ⟨Polynomial.X ^ p - 1, Polynomial.monic_X_pow_sub_C _ hp.ne_zero, ?_⟩
    simp [hζ.pow_eq_one]
  rw [IntermediateField.adjoin.finrank hζ_int]
  let g : Polynomial Fc := ∑ i ∈ Finset.range p, Polynomial.X ^ i
  have hg_ne : g ≠ 0 := by
    intro h0
    have hcoeff0 : (Polynomial.lcoeff Fc 0) g = 0 := by rw [h0, map_zero]
    dsimp only [g] at hcoeff0
    rw [map_sum] at hcoeff0
    have h1 : (∑ i ∈ Finset.range p,
        (Polynomial.lcoeff Fc 0) ((Polynomial.X : Polynomial Fc) ^ i)) = 1 := by
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
      rw [Finset.sum_ite_eq]
      simp [hp_pos]
    rw [h1] at hcoeff0
    exact one_ne_zero hcoeff0
  have hg_deg : g.natDegree ≤ p - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    rw [Polynomial.natDegree_X_pow]
    have := Finset.mem_range.mp hi
    omega
  have hle : (minpoly Fc ζ).natDegree ≤ p - 1 :=
    (Polynomial.natDegree_le_of_dvd (minpoly.dvd Fc ζ hζ_poly) hg_ne).trans hg_deg
  omega

/-- Helper: if `γc ∈ Fc` is not a `p`-th power in `Fc` (`p` prime) and `βC ^ p = γc`, then
`minpoly (Fc⟮ζ_p⟯) βC = X ^ p - C γc`. -/
private lemma kummer_minpoly_over_cyclotomic (Fc : IntermediateField ℚ ℂ) {p : ℕ} (hp : p.Prime)
    {γc : Fc} (hγc_np : ∀ u : Fc, u ^ p ≠ γc) {βC : ℂ} (hβC_pow : βC ^ p = (γc : ℂ)) :
    let ζ : ℂ := primitiveRootOfUnityC p
    let K : IntermediateField Fc ℂ := Fc⟮ζ⟯
    minpoly K βC = Polynomial.X ^ p - Polynomial.C (algebraMap Fc K γc) := by
  let ζ : ℂ := primitiveRootOfUnityC p
  have hζ : IsPrimitiveRoot ζ p := isPrimitiveRoot_primitiveRootOfUnityC hp.ne_zero
  let K : IntermediateField Fc ℂ := Fc⟮ζ⟯
  let L : IntermediateField K ℂ := K⟮βC⟯
  let Fβc : IntermediateField Fc ℂ := Fc⟮βC⟯
  have hζ_int : IsIntegral Fc ζ := by
    refine ⟨Polynomial.X ^ p - 1, Polynomial.monic_X_pow_sub_C _ hp.ne_zero, ?_⟩
    simp [hζ.pow_eq_one]
  have : FiniteDimensional Fc K := IntermediateField.adjoin.finiteDimensional hζ_int
  have hK_lt : Module.finrank Fc K < p := finrank_adjoin_primRoot_lt Fc hp
  have hirr_Fc : Irreducible (Polynomial.X ^ p - Polynomial.C γc : Polynomial Fc) :=
    irreducible_X_pow_sub_C_of_prime hp hγc_np
  have hβ_int_Fc : IsIntegral Fc βC := by
    refine ⟨Polynomial.X ^ p - Polynomial.C γc, Polynomial.monic_X_pow_sub_C _ hp.ne_zero, ?_⟩
    simp [hβC_pow]
  have hmin_Fc : minpoly Fc βC = Polynomial.X ^ p - Polynomial.C γc :=
    (minpoly.eq_of_irreducible_of_monic hirr_Fc (by simp [hβC_pow])
      (Polynomial.monic_X_pow_sub_C _ hp.ne_zero)).symm
  have hFβc_deg : Module.finrank Fc Fβc = p := by
    rw [IntermediateField.adjoin.finrank hβ_int_Fc, hmin_Fc, Polynomial.natDegree_X_pow_sub_C]
  have hβ_int_K : IsIntegral K βC := hβ_int_Fc.tower_top
  have : FiniteDimensional Fc Fβc := IntermediateField.adjoin.finiteDimensional hβ_int_Fc
  have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hβ_int_K
  let L_Fc : IntermediateField Fc ℂ := L.restrictScalars Fc
  have hK_le_L : K ≤ L_Fc := fun z hz => IntermediateField.algebraMap_mem L (⟨z, hz⟩ : K)
  let _ : Algebra K L_Fc := (IntermediateField.inclusion hK_le_L).toAlgebra
  have : IsScalarTower Fc K L_Fc := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let eL_K : L_Fc ≃ₐ[K] L :=
    { toEquiv := Equiv.refl _
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have : FiniteDimensional K L_Fc := Module.Finite.equiv eL_K.symm.toLinearEquiv
  have : FiniteDimensional Fc L_Fc := Module.Finite.trans K L_Fc
  have hFβc_le_L : Fβc ≤ L_Fc := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact IntermediateField.mem_adjoin_simple_self K βC
  have hdvd_L : p ∣ Module.finrank Fc L_Fc := by
    rw [← hFβc_deg]
    let eSub : Fβc →ₐ[Fc] L_Fc := IntermediateField.inclusion hFβc_le_L
    let _ : Algebra Fβc L_Fc := eSub.toAlgebra
    have : IsScalarTower Fc Fβc L_Fc := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Module.Finite Fβc L_Fc := Module.Finite.of_restrictScalars_finite Fc Fβc L_Fc
    exact ⟨Module.finrank Fβc L_Fc, (Module.finrank_mul_finrank Fc Fβc L_Fc).symm⟩
  have hmul_KL : Module.finrank Fc K * Module.finrank K L = Module.finrank Fc L_Fc := by
    rw [← LinearEquiv.finrank_eq eL_K.toLinearEquiv]
    exact Module.finrank_mul_finrank Fc K L_Fc
  have hpos_FcK : 0 < Module.finrank Fc K := by
    rw [IntermediateField.adjoin.finrank hζ_int]
    exact minpoly.natDegree_pos hζ_int
  have hpos_KL : 0 < Module.finrank K L := by
    rw [IntermediateField.adjoin.finrank hβ_int_K]
    exact minpoly.natDegree_pos hβ_int_K
  have hdvd_KL : p ∣ Module.finrank K L := by
    rw [← hmul_KL] at hdvd_L
    exact (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hpos_FcK hK_lt)).dvd_of_dvd_mul_left hdvd_L
  have hroot_βC : Polynomial.aeval βC
      (Polynomial.X ^ p - Polynomial.C (algebraMap Fc K γc) : Polynomial K) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change βC ^ p - (γc : ℂ) = 0
    rw [hβC_pow, sub_self]
  have hKL_le : Module.finrank K L ≤ p := by
    rw [IntermediateField.adjoin.finrank hβ_int_K]
    have hd : minpoly K βC ∣ Polynomial.X ^ p - Polynomial.C (algebraMap Fc K γc) :=
      minpoly.dvd K βC hroot_βC
    exact (Polynomial.natDegree_le_of_dvd hd
      (Polynomial.monic_X_pow_sub_C _ hp.ne_zero).ne_zero).trans_eq
      (Polynomial.natDegree_X_pow_sub_C _)
  have hKL_eq : Module.finrank K L = p :=
    le_antisymm hKL_le (Nat.le_of_dvd hpos_KL hdvd_KL)
  have hd : minpoly K βC ∣ Polynomial.X ^ p - Polynomial.C (algebraMap Fc K γc) :=
    minpoly.dvd K βC hroot_βC
  have hdeg_eq : (minpoly K βC).natDegree =
      (Polynomial.X ^ p - Polynomial.C (algebraMap Fc K γc)).natDegree := by
    rw [← IntermediateField.adjoin.finrank hβ_int_K, hKL_eq, Polynomial.natDegree_X_pow_sub_C]
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic hβ_int_K) (Polynomial.monic_X_pow_sub_C _ hp.ne_zero) hd hdeg_eq.ge).symm

/-- Helper: an element lying in both `K` (of degree `< p` over `Fc`) and `Fβc` (of prime degree
`p` over `Fc`) must already lie in `Fc`. -/
private lemma mem_base_of_mem_inter_prime_deg (Fc : IntermediateField ℚ ℂ) {p : ℕ} (hp : p.Prime)
    {K Fβc : IntermediateField Fc ℂ} [FiniteDimensional Fc K] [FiniteDimensional Fc Fβc]
    (hK_pos : 0 < Module.finrank Fc K) (hK_lt : Module.finrank Fc K < p)
    (hFβc_deg : Module.finrank Fc Fβc = p) {z : ℂ} (hzK : z ∈ K) (hzFβ : z ∈ Fβc) :
    z ∈ Fc := by
  let E : IntermediateField Fc ℂ := Fc⟮z⟯
  have hE_le_K : E ≤ K := IntermediateField.adjoin_le_iff.mpr fun w hw => by
    rw [Set.mem_singleton_iff.mp hw]; exact hzK
  have hE_le_Fβ : E ≤ Fβc := IntermediateField.adjoin_le_iff.mpr fun w hw => by
    rw [Set.mem_singleton_iff.mp hw]; exact hzFβ
  have : FiniteDimensional Fc E := by
    let f : E →ₐ[Fc] K := IntermediateField.inclusion hE_le_K
    exact Module.Finite.of_injective f.toLinearMap f.injective
  have hd1 : Module.finrank Fc E ∣ Module.finrank Fc K := by
    let f : E →ₐ[Fc] K := IntermediateField.inclusion hE_le_K
    let _ : Algebra E K := f.toAlgebra
    have : IsScalarTower Fc E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Module.Finite E K := Module.Finite.of_restrictScalars_finite Fc E K
    exact ⟨Module.finrank E K, (Module.finrank_mul_finrank Fc E K).symm⟩
  have hd2 : Module.finrank Fc E ∣ p := by
    rw [← hFβc_deg]
    let f : E →ₐ[Fc] Fβc := IntermediateField.inclusion hE_le_Fβ
    let _ : Algebra E Fβc := f.toAlgebra
    have : IsScalarTower Fc E Fβc := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Module.Finite E Fβc := Module.Finite.of_restrictScalars_finite Fc E Fβc
    exact ⟨Module.finrank E Fβc, (Module.finrank_mul_finrank Fc E Fβc).symm⟩
  have hE_deg1 : Module.finrank Fc E = 1 := by
    rcases (Nat.dvd_prime hp).mp hd2 with h1 | hp'
    · exact h1
    · rw [hp'] at hd1
      exact absurd (Nat.le_of_dvd hK_pos hd1) (not_le_of_gt hK_lt)
  have hE_bot : E = ⊥ := IntermediateField.finrank_eq_one_iff.mp hE_deg1
  have hmem : z ∈ (⊥ : IntermediateField Fc ℂ) := by
    rw [← hE_bot]; exact IntermediateField.mem_adjoin_simple_self Fc z
  rcases IntermediateField.mem_bot.mp hmem with ⟨w, hw⟩
  rw [← hw]
  exact w.2

/-- Helper: complex Kummer step over `Fc : IntermediateField ℚ ℂ`: if `γc, xc ∈ Fc` are nonzero,
`γc` is not a `p`-th power in `Fc`, `βC ^ p = γc`, and `y ∈ Fc⟮βC⟯` satisfies `y ^ p = xc`, then
`y = uc * βC ^ j` for some `j < p` and `uc ∈ Fc`. -/
private lemma kummer_step_complex_subfield (Fc : IntermediateField ℚ ℂ) {p : ℕ} (hp : p.Prime)
    {γc xc : Fc} (hγc_ne : (γc : ℂ) ≠ 0) (hγc_np : ∀ u : Fc, u ^ p ≠ γc)
    (hxc_ne : (xc : ℂ) ≠ 0) {βC : ℂ} (hβC_pow : βC ^ p = (γc : ℂ))
    {yFβ : (Fc⟮βC⟯ : IntermediateField Fc ℂ)} (hy : (yFβ : ℂ) ^ p = (xc : ℂ)) :
    ∃ (j : ℕ) (uc : Fc), j < p ∧ (yFβ : ℂ) = (uc : ℂ) * βC ^ j := by
  have hp_pos : 0 < p := hp.pos
  let ζ : ℂ := primitiveRootOfUnityC p
  have hζ : IsPrimitiveRoot ζ p := isPrimitiveRoot_primitiveRootOfUnityC hp.ne_zero
  let K : IntermediateField Fc ℂ := Fc⟮ζ⟯
  let L : IntermediateField K ℂ := K⟮βC⟯
  let Fβc : IntermediateField Fc ℂ := Fc⟮βC⟯
  have hζ_int : IsIntegral Fc ζ := by
    refine ⟨Polynomial.X ^ p - 1, Polynomial.monic_X_pow_sub_C _ hp.ne_zero, ?_⟩
    simp [hζ.pow_eq_one]
  have : FiniteDimensional Fc K := IntermediateField.adjoin.finiteDimensional hζ_int
  have hK_lt : Module.finrank Fc K < p := finrank_adjoin_primRoot_lt Fc hp
  have hirr_Fc : Irreducible (Polynomial.X ^ p - Polynomial.C γc : Polynomial Fc) :=
    irreducible_X_pow_sub_C_of_prime hp hγc_np
  have hβ_int_Fc : IsIntegral Fc βC := by
    refine ⟨Polynomial.X ^ p - Polynomial.C γc, Polynomial.monic_X_pow_sub_C _ hp.ne_zero, ?_⟩
    simp [hβC_pow]
  have hmin_Fc : minpoly Fc βC = Polynomial.X ^ p - Polynomial.C γc :=
    (minpoly.eq_of_irreducible_of_monic hirr_Fc (by simp [hβC_pow])
      (Polynomial.monic_X_pow_sub_C _ hp.ne_zero)).symm
  have hFβc_deg : Module.finrank Fc Fβc = p := by
    rw [IntermediateField.adjoin.finrank hβ_int_Fc, hmin_Fc, Polynomial.natDegree_X_pow_sub_C]
  have hβ_int_K : IsIntegral K βC := hβ_int_Fc.tower_top
  have : FiniteDimensional Fc Fβc := IntermediateField.adjoin.finiteDimensional hβ_int_Fc
  have hmin_K : minpoly K βC = Polynomial.X ^ p - Polynomial.C (algebraMap Fc K γc) :=
    kummer_minpoly_over_cyclotomic Fc hp hγc_np hβC_pow
  let pb : PowerBasis K L := IntermediateField.adjoin.powerBasis hβ_int_K
  have hpb_dim : pb.dim = p := by
    rw [IntermediateField.adjoin.powerBasis_dim, hmin_K, Polynomial.natDegree_X_pow_sub_C]
  have hζ_mem_L : ζ ∈ L := L.algebraMap_mem ⟨ζ, IntermediateField.mem_adjoin_simple_self Fc ζ⟩
  let ζL : L := ⟨ζ, hζ_mem_L⟩
  let βL : L := pb.gen
  have hβL_coe : (βL : ℂ) = βC := by
    change ((IntermediateField.adjoin.powerBasis hβ_int_K).gen : ℂ) = βC
    simp [IntermediateField.adjoin.powerBasis_gen]
  have hroot_ζβ : Polynomial.aeval (ζL * βL) (minpoly K pb.gen) = 0 := by
    have hirr_K : Irreducible (Polynomial.X ^ p - Polynomial.C (algebraMap Fc K γc) :
        Polynomial K) := by
      rw [← hmin_K]; exact minpoly.irreducible hβ_int_K
    have hmin_pb : minpoly K pb.gen = Polynomial.X ^ p - Polynomial.C (algebraMap Fc K γc) :=
      (minpoly.eq_of_irreducible_of_monic hirr_K
        (by
          simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
          apply Subtype.ext
          change (βL : ℂ) ^ p - (γc : ℂ) = 0
          rw [hβL_coe, hβC_pow, sub_self])
        (Polynomial.monic_X_pow_sub_C _ hp.ne_zero)).symm
    rw [hmin_pb]
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    apply Subtype.ext
    change (ζ * (βL : ℂ)) ^ p - (γc : ℂ) = 0
    rw [hβL_coe, mul_pow, hζ.pow_eq_one, one_mul, hβC_pow, sub_self]
  let σhom : L →ₐ[K] L := pb.lift (ζL * βL) hroot_ζβ
  have hσ_β : σhom βL = ζL * βL := pb.lift_gen _ _
  have hFβc_le_L : ∀ z : ℂ, z ∈ Fβc → z ∈ L := by
    have hle : Fβc ≤ L.restrictScalars Fc :=
      IntermediateField.adjoin_le_iff.mpr fun z hz => by
        rw [Set.mem_singleton_iff.mp hz]
        exact IntermediateField.mem_adjoin_simple_self K βC
    exact fun z hz => hle hz
  let yL : L := ⟨(yFβ : ℂ), hFβc_le_L (yFβ : ℂ) yFβ.2⟩
  have hyL_pow : yL ^ p = algebraMap K L (algebraMap Fc K xc) := by
    apply Subtype.ext
    exact hy
  have hyL_ne : yL ≠ 0 := by
    intro h0
    have hy0 : (yFβ : ℂ) = 0 := congrArg (fun z : L => (z : ℂ)) h0
    rw [hy0, zero_pow hp.ne_zero] at hy
    exact hxc_ne hy.symm
  have hσy_pow_eq : σhom yL ^ p = yL ^ p := by
    calc σhom yL ^ p = σhom (yL ^ p) := (map_pow σhom yL p).symm
      _ = σhom (algebraMap K L (algebraMap Fc K xc)) := congrArg σhom hyL_pow
      _ = algebraMap K L (algebraMap Fc K xc) := σhom.commutes _
      _ = yL ^ p := hyL_pow.symm
  have hσy_pow : (σhom yL / yL) ^ p = 1 := by
    rw [div_pow, hσy_pow_eq, div_self (pow_ne_zero p hyL_ne)]
  have hpowC : ((σhom yL / yL : L) : ℂ) ^ p = 1 := by
    have h1 := congrArg (fun z : L => (z : ℂ)) hσy_pow
    exact h1
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨j, hj_lt, hj_eqC⟩ := hζ.eq_pow_of_pow_eq_one hpowC
  have hj_eq : (σhom yL / yL : L) = ζL ^ j := Subtype.ext hj_eqC.symm
  have hβL_ne : βL ≠ 0 := by
    intro h0
    have h1 : βC = 0 := hβL_coe.symm.trans (congrArg (fun z : L => (z : ℂ)) h0)
    rw [h1, zero_pow hp.ne_zero] at hβC_pow
    exact hγc_ne hβC_pow.symm
  let zL : L := yL / βL ^ j
  have hzL_fix : σhom zL = zL := by
    dsimp only [zL]
    rw [map_div₀, map_pow, hσ_β, mul_pow]
    have hσy : σhom yL = ζL ^ j * yL := by
      rw [← hj_eq, div_mul_cancel₀ _ hyL_ne]
    rw [hσy]
    have hζj_ne : ζL ^ j ≠ 0 := pow_ne_zero j (by
      intro h0
      exact hζ.ne_zero hp.ne_zero (congrArg (fun z : L => (z : ℂ)) h0))
    field_simp [hζj_ne, pow_ne_zero j hβL_ne]
  have hzL_mem_K : (zL : ℂ) ∈ K := by
    let c : Fin pb.dim → K := pb.basis.repr zL
    have hz_sum : zL = ∑ i : Fin pb.dim, algebraMap K L (c i) * βL ^ i.val := by
      have h := (pb.basis.sum_repr zL).symm
      simpa [c, PowerBasis.coe_basis, Algebra.smul_def] using h
    have hσ_sum : σhom zL = ∑ i : Fin pb.dim,
        algebraMap K L (c i * ⟨ζ, IntermediateField.mem_adjoin_simple_self Fc ζ⟩ ^ i.val) *
          βL ^ i.val := by
      conv_lhs => rw [hz_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, AlgHom.commutes, map_pow, hσ_β, mul_pow, map_mul, map_pow]
      have : algebraMap K L ⟨ζ, IntermediateField.mem_adjoin_simple_self Fc ζ⟩ = ζL := rfl
      rw [this]
      ring
    have hcoeff_eq : ∀ i : Fin pb.dim,
        c i * ⟨ζ, IntermediateField.mem_adjoin_simple_self Fc ζ⟩ ^ i.val = c i := by
      intro i
      have h1 : (∑ t : Fin pb.dim,
          (c t * ⟨ζ, IntermediateField.mem_adjoin_simple_self Fc ζ⟩ ^ t.val) • pb.basis t) =
          ∑ t : Fin pb.dim, c t • pb.basis t := by
        simpa [PowerBasis.coe_basis, Algebra.smul_def] using
          hσ_sum.symm.trans (hzL_fix.trans hz_sum)
      have h2 := congrArg (fun w => pb.basis.repr w i) h1
      simp only [map_sum, map_smul, Module.Basis.repr_self] at h2
      simpa [Finsupp.single_apply] using h2
    have hzero : ∀ i : Fin pb.dim, i.val ≠ 0 → c i = 0 := by
      intro i hi
      have hsub : c i * (⟨ζ, IntermediateField.mem_adjoin_simple_self Fc ζ⟩ ^ i.val - 1) = 0 := by
        linear_combination hcoeff_eq i
      have hζi_ne : (⟨ζ, IntermediateField.mem_adjoin_simple_self Fc ζ⟩ : K) ^ i.val - 1 ≠ 0 := by
        intro h0
        have h1 : ζ ^ i.val = 1 := by
          have := congrArg (fun w : K => (w : ℂ)) (sub_eq_zero.mp h0)
          simpa using this
        have hlt : i.val < p := by rw [← hpb_dim]; exact i.isLt
        have hdvd : p ∣ i.val := hζ.dvd_of_pow_eq_one i.val h1
        exact hi (Nat.eq_zero_of_dvd_of_lt hdvd hlt)
      exact (mul_eq_zero.mp hsub).resolve_right hζi_ne
    have hz_eq_c0 : zL = algebraMap K L (c ⟨0, by rw [hpb_dim]; exact hp_pos⟩) := by
      rw [hz_sum, Finset.sum_eq_single ⟨0, by rw [hpb_dim]; exact hp_pos⟩]
      · simp
      · intro i _ hi
        have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
        rw [hzero i hi0, map_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hz_eq_c0]
    exact (c ⟨0, by rw [hpb_dim]; exact hp_pos⟩).2
  have hzL_mem_Fβc : (zL : ℂ) ∈ Fβc := by
    have : (zL : ℂ) = (yFβ : ℂ) / βC ^ j := by
      change (yL : ℂ) / (βL : ℂ) ^ j = (yFβ : ℂ) / βC ^ j
      rw [hβL_coe]
    rw [this]
    exact Fβc.div_mem yFβ.2 (Fβc.pow_mem (IntermediateField.mem_adjoin_simple_self Fc βC) j)
  have hzL_mem_Fc : (zL : ℂ) ∈ Fc := by
    have hK_pos : 0 < Module.finrank Fc K := by
      rw [IntermediateField.adjoin.finrank hζ_int]
      exact minpoly.natDegree_pos hζ_int
    exact mem_base_of_mem_inter_prime_deg Fc hp hK_pos hK_lt hFβc_deg hzL_mem_K hzL_mem_Fβc
  refine ⟨j, ⟨(zL : ℂ), hzL_mem_Fc⟩, hj_lt, ?_⟩
  have h1 : yL = zL * βL ^ j := (div_mul_cancel₀ yL (pow_ne_zero j hβL_ne)).symm
  have h2 := congrArg (fun w : L => (w : ℂ)) h1
  simpa [hβL_coe] using h2

/-- **1-step real-radical Kummer lemma**: over `F : IntermediateField ℚ ℝ`, if `p` is prime,
`γ ∈ F` is positive and not a `p`-th power in `F`, `β = γ ^ (1/p) > 0`, and `x ∈ F` is positive
with `x = y ^ p` for some `y ∈ F(β)`, then `x = γ ^ j * u ^ p` for some `j < p` and `u ∈ F`. -/
private lemma kummer_step_real_subfield (F : IntermediateField ℚ ℝ) {p : ℕ} (hp : p.Prime)
    {γ x : F} (hγ_pos : (0 : ℝ) < (γ : ℝ)) (hγ_np : ∀ u : F, u ^ p ≠ γ)
    (hx_pos : (0 : ℝ) < (x : ℝ)) {β : ℝ} (hβ_pow : β ^ p = (γ : ℝ))
    {y : F⟮β⟯} (hy : (y : ℝ) ^ p = (x : ℝ)) :
    ∃ (j : ℕ) (u : F), j < p ∧ x = γ ^ j * u ^ p := by
  let embR : ℝ →ₐ[ℚ] ℂ := { Complex.ofRealHom with commutes' := fun _ => by simp }
  let Fc : IntermediateField ℚ ℂ := IntermediateField.map embR F
  let eF : F ≃ₐ[ℚ] Fc := F.equivMap embR
  let βC : ℂ := (β : ℂ)
  let Fβc : IntermediateField Fc ℂ := Fc⟮βC⟯
  have hγc_np : ∀ u : Fc, u ^ p ≠ eF γ := by
    intro u hu
    apply hγ_np (eF.symm u)
    apply eF.injective
    rw [map_pow, eF.apply_symm_apply]
    exact hu
  have hγc_ne : ((eF γ : Fc) : ℂ) ≠ 0 := by
    change ((γ : ℝ) : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr hγ_pos.ne'
  have hxc_ne : ((eF x : Fc) : ℂ) ≠ 0 := by
    change ((x : ℝ) : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr hx_pos.ne'
  have hβC_pow : βC ^ p = ((eF γ : Fc) : ℂ) := by
    change ((β : ℂ) ^ p) = ((γ : ℝ) : ℂ)
    exact_mod_cast hβ_pow
  have hyFβ : ((y : ℝ) : ℂ) ∈ Fβc := by
    have hmap : IntermediateField.map embR (F⟮β⟯.restrictScalars ℚ) = Fβc.restrictScalars ℚ := by
      rw [adjoin_restrictScalars_eq, adjoin_restrictScalars_eq, IntermediateField.adjoin_map]
      congr 1
      ext c
      simp [Fc, βC, embR, Set.mem_image]
    have hmem : embR (y : ℝ) ∈ IntermediateField.map embR (F⟮β⟯.restrictScalars ℚ) :=
      ⟨(y : ℝ), y.2, rfl⟩
    rw [hmap] at hmem
    exact hmem
  let yFβ : Fβc := ⟨((y : ℝ) : ℂ), hyFβ⟩
  have hyC : (yFβ : ℂ) ^ p = ((eF x : Fc) : ℂ) := by
    change ((y : ℝ) : ℂ) ^ p = ((x : ℝ) : ℂ)
    rw [← Complex.ofReal_pow, hy]
  obtain ⟨j, uc, hj_lt, hy_eq⟩ :=
    kummer_step_complex_subfield Fc hp hγc_ne hγc_np hxc_ne hβC_pow hyC
  let u : F := eF.symm uc
  refine ⟨j, u, hj_lt, ?_⟩
  apply Subtype.ext
  apply Complex.ofReal_injective
  have huC : ((u : ℝ) : ℂ) = (uc : ℂ) := by
    have h : eF u = uc := eF.apply_symm_apply uc
    exact congrArg (fun w : Fc => (w : ℂ)) h
  calc ((x : ℝ) : ℂ) = ((y : ℝ) : ℂ) ^ p := by exact_mod_cast hy.symm
    _ = ((uc : ℂ) * βC ^ j) ^ p := by rw [← hy_eq]
    _ = (βC ^ p) ^ j * (uc : ℂ) ^ p := by ring
    _ = ((γ : ℝ) : ℂ) ^ j * ((u : ℝ) : ℂ) ^ p := by rw [hβC_pow, huC]; rfl
    _ = (((γ ^ j * u ^ p : F) : ℝ) : ℂ) := by push_cast; rfl

/-- The real prime-power radical field `ℚ(q₁^(1/p^(e₁)), ..., q_r^(1/p^(e_r))) ⊆ ℝ`. -/
@[expose] noncomputable def primePowRadicalField {r : ℕ} (q : Fin r → ℕ) (p : ℕ)
    (e : Fin r → ℕ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ (Set.range fun i : Fin r => realRadical (p ^ e i) (q i))

/-- **Besicovitch's real-radical independence theorem**: let `q₁, ..., q_r` be distinct rational
primes, `p` a prime, `e₁, ..., e_r : ℕ`, and `L = ℚ(q₁^(1/p^(e₁)), ..., q_r^(1/p^(e_r))) ⊆ ℝ`.
If `m > 0` is a rational number with `q_i`-adic valuation `0` at every `q_i`, and
`m * ∏ i, (q_i^(1/p^(e_i)))^(c_i)` is a `p`-th power in `L`, then `p ∣ c_i` for every `i` and
`m` is a `p`-th power in `ℚ`. -/
theorem besicovitch_prime_power_radicals {r : ℕ} {q : Fin r → ℕ}
    (hq_prime : ∀ i, (q i).Prime) (hq_inj : Function.Injective q)
    {p : ℕ} (hp : p.Prime) (e : Fin r → ℕ) :
    ∀ (c : Fin r → ℕ) (m : ℚ), 0 < m →
      (∀ i, ¬ q i ∣ m.num.natAbs ∧ ¬ q i ∣ m.den) →
      (∃ y : primePowRadicalField q p e,
        (y : ℝ) ^ p = (m : ℝ) * ∏ i : Fin r, (realRadical (p ^ e i) (q i)) ^ c i) →
      (∀ i, p ∣ c i) ∧ ∃ w : ℚ, w ^ p = m := by
  suffices hmain : ∀ N : ℕ, ∀ e : Fin r → ℕ, (∑ i : Fin r, e i) = N →
      ∀ (c : Fin r → ℕ) (m : ℚ), 0 < m →
        (∀ i, ¬ q i ∣ m.num.natAbs ∧ ¬ q i ∣ m.den) →
        (∃ y : primePowRadicalField q p e,
          (y : ℝ) ^ p = (m : ℝ) * ∏ i : Fin r, (realRadical (p ^ e i) (q i)) ^ c i) →
        (∀ i, p ∣ c i) ∧ ∃ w : ℚ, w ^ p = m by
    exact hmain (∑ i, e i) e rfl
  intro N
  induction N with
  | zero =>
      intro e hsum c m hm_pos hm_cop ⟨y, hy⟩
      have he0 : ∀ i, e i = 0 := fun i =>
        Nat.eq_zero_of_le_zero
          ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hsum)
      have hbot : primePowRadicalField q p e = ⊥ := by
        unfold primePowRadicalField
        rw [eq_bot_iff]
        refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro _ ⟨i, rfl⟩
        dsimp only
        rw [he0 i, pow_zero, realRadical_one]
        exact natCast_mem ⊥ (q i)
      have hyQ : ∃ u : ℚ, (u : ℝ) = (y : ℝ) := by
        have hmem : (y : ℝ) ∈ (⊥ : IntermediateField ℚ ℝ) := by rw [← hbot]; exact y.2
        rcases IntermediateField.mem_bot.mp hmem with ⟨u, hu⟩
        exact ⟨u, hu⟩
      rcases hyQ with ⟨u, hu⟩
      have heqQ : u ^ p = m * ∏ i : Fin r, (q i : ℚ) ^ c i := by
        apply Rat.cast_injective (α := ℝ)
        push_cast
        rw [hu, hy]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [he0 i, pow_zero, realRadical_one]
      have hu_ne : u ≠ 0 := by
        intro h0
        rw [h0, zero_pow hp.ne_zero] at heqQ
        have hpos : (0 : ℚ) < m * ∏ i : Fin r, (q i : ℚ) ^ c i :=
          mul_pos hm_pos
            (Finset.prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (hq_prime i).pos) _)
        linarith
      have hpc : ∀ i, p ∣ c i := by
        intro i
        have : Fact (q i).Prime := ⟨hq_prime i⟩
        have hval := congrArg (padicValRat (q i)) heqQ
        rw [padicValRat.pow] at hval
        have hprod_ne : (∏ j : Fin r, (q j : ℚ) ^ c j) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ =>
            pow_ne_zero _ (Nat.cast_ne_zero.mpr (hq_prime j).ne_zero)
        rw [padicValRat.mul hm_pos.ne' hprod_ne] at hval
        have hm_val : padicValRat (q i) m = 0 := by
          have hdiv : m = (m.num : ℚ) / ((m.den : ℤ) : ℚ) := by
            simpa using (Rat.num_div_den m).symm
          rw [hdiv,
            padicValRat.div (Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hm_pos.ne'))
              (Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr m.den_nz)),
            padicValRat.of_int, padicValRat.of_int]
          have h1 : padicValInt (q i) m.num = 0 := by
            rw [padicValInt, ← Nat.factorization_def m.num.natAbs (hq_prime i),
              Nat.factorization_eq_zero_of_not_dvd (hm_cop i).1]
          have h2 : padicValInt (q i) (m.den : ℤ) = 0 := by
            rw [padicValInt, Int.natAbs_natCast, ← Nat.factorization_def m.den (hq_prime i),
              Nat.factorization_eq_zero_of_not_dvd (hm_cop i).2]
          rw [h1, h2]
          simp
        have hprod_val : padicValRat (q i) (∏ j : Fin r, (q j : ℚ) ^ c j) = (c i : ℤ) := by
          have hval_prod : ∀ s : Finset (Fin r),
              padicValRat (q i) (∏ j ∈ s, (q j : ℚ) ^ c j) =
                ∑ j ∈ s, padicValRat (q i) ((q j : ℚ) ^ c j) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ihs =>
                rw [Finset.prod_insert ha, Finset.sum_insert ha, padicValRat.mul
                  (pow_ne_zero _ (Nat.cast_ne_zero.mpr (hq_prime a).ne_zero))
                  (Finset.prod_ne_zero_iff.mpr fun j _ =>
                    pow_ne_zero _ (Nat.cast_ne_zero.mpr (hq_prime j).ne_zero)), ihs]
          rw [hval_prod Finset.univ, Finset.sum_eq_single i]
          · rw [padicValRat.pow, padicValRat.self (hq_prime i).one_lt, mul_one]
          · intro j _ hji
            rw [padicValRat.pow]
            have hndvd : ¬ q i ∣ q j := fun hd =>
              hji (hq_inj ((Nat.prime_dvd_prime_iff_eq (hq_prime i) (hq_prime j)).mp hd).symm)
            have h0 : padicValRat (q i) (q j : ℚ) = 0 := by
              rw [padicValRat.of_nat, ← Nat.factorization_def (q j) (hq_prime i),
                Nat.factorization_eq_zero_of_not_dvd hndvd]
              rfl
            rw [h0, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hm_val, zero_add, hprod_val] at hval
        have hdvdZ : (p : ℤ) ∣ (c i : ℤ) := ⟨padicValRat (q i) u, hval.symm⟩
        exact Int.natCast_dvd_natCast.mp hdvdZ
      refine ⟨hpc, ?_⟩
      let w : ℚ := u / ∏ i : Fin r, (q i : ℚ) ^ (c i / p)
      refine ⟨w, ?_⟩
      have hpow_prod : (∏ i : Fin r, (q i : ℚ) ^ (c i / p)) ^ p =
          ∏ i : Fin r, (q i : ℚ) ^ c i := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, Nat.div_mul_cancel (hpc i)]
      have hprod_ne : (∏ i : Fin r, (q i : ℚ) ^ c i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ =>
          pow_ne_zero _ (Nat.cast_ne_zero.mpr (hq_prime j).ne_zero)
      dsimp only [w]
      rw [div_pow, hpow_prod, heqQ, mul_div_cancel_right₀ _ hprod_ne]
  | succ N ih =>
      intro e hsum c m hm_pos hm_cop ⟨y, hy⟩
      have hex_pos : ∃ t : Fin r, 1 ≤ e t := by
        by_contra hall
        push Not at hall
        have h0 : ∑ i : Fin r, e i = 0 :=
          Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (Nat.lt_one_iff.mp (hall i)).le
        omega
      rcases hex_pos with ⟨t, ht⟩
      let e' : Fin r → ℕ := Function.update e t (e t - 1)
      have hsum' : ∑ i : Fin r, e' i = N := by
        have hsplit := Finset.add_sum_erase Finset.univ e (Finset.mem_univ t)
        have hsplit' := Finset.add_sum_erase Finset.univ e' (Finset.mem_univ t)
        have herase : ∑ i ∈ Finset.univ.erase t, e' i = ∑ i ∈ Finset.univ.erase t, e i :=
          Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
        have ht' : e' t = e t - 1 := Function.update_self t _ e
        omega
      let F := primePowRadicalField q p e'
      let β := realRadical (p ^ e t) (q t)
      let γR := realRadical (p ^ (e t - 1)) (q t)
      have hβ_pos : 0 < β := realRadical_pos _ (hq_prime t).pos
      have hγ_pos : 0 < γR := realRadical_pos _ (hq_prime t).pos
      have hβ_pow : β ^ p = γR := by
        dsimp only [β, γR]
        rw [realRadical_eq_rpow, realRadical_eq_rpow, ← Real.rpow_natCast,
          ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1
        have heq : (p ^ e t : ℕ) = p ^ (e t - 1) * p := by
          conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ]
        rw [heq, Nat.cast_mul, mul_inv, mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero), mul_one]
      have hγ_mem : γR ∈ F := by
        have : γR = realRadical (p ^ e' t) (q t) := by simp [γR, e']
        rw [this]
        exact IntermediateField.subset_adjoin ℚ _ ⟨t, rfl⟩
      let γ : F := ⟨γR, hγ_mem⟩
      have hγ_np : ∀ u : F, u ^ p ≠ γ := by
        intro u hu
        have hres := ih e' hsum' (Pi.single t 1) 1 zero_lt_one
          (fun i => ⟨by simp [(hq_prime i).ne_one], by simp [(hq_prime i).ne_one]⟩)
          ⟨u, by
            have huR := congrArg (fun w : F => (w : ℝ)) hu
            have hprod : ∏ i : Fin r, (realRadical (p ^ e' i) (q i)) ^ (Pi.single t 1 i) = γR := by
              rw [Finset.prod_eq_single t]
              · simp [γR, e']
              · intro i _ hit; simp [Pi.single_eq_of_ne hit]
              · intro h; exact absurd (Finset.mem_univ _) h
            simpa [hprod, γ] using huR⟩
        have hdvd1 : p ∣ 1 := by simpa using hres.1 t
        exact hp.not_dvd_one hdvd1
      have hL_eq : primePowRadicalField q p e = F⟮β⟯.restrictScalars ℚ := by
        ext z
        simp only [IntermediateField.mem_restrictScalars]
        change z ∈ IntermediateField.adjoin ℚ
          (Set.range fun i : Fin r => realRadical (p ^ e i) (q i)) ↔ z ∈ F⟮β⟯
        constructor
        · intro hz
          have hsub : IntermediateField.adjoin ℚ
              (Set.range fun i : Fin r => realRadical (p ^ e i) (q i)) ≤
              F⟮β⟯.restrictScalars ℚ := by
            refine IntermediateField.adjoin_le_iff.mpr ?_
            rintro _ ⟨i, rfl⟩
            dsimp only
            by_cases hit : i = t
            · subst hit
              exact IntermediateField.mem_adjoin_simple_self F β
            · have hi : realRadical (p ^ e i) (q i) = realRadical (p ^ e' i) (q i) := by
                simp [e', hit]
              rw [hi]
              exact IntermediateField.algebraMap_mem _
                (⟨_, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : F)
          exact hsub hz
        · intro hz
          have hz' : z ∈ IntermediateField.adjoin ℚ ((F : Set ℝ) ∪ {β}) := by
            rw [← adjoin_restrictScalars_eq F {β}]
            exact hz
          have hsub : IntermediateField.adjoin ℚ ((F : Set ℝ) ∪ {β}) ≤
              primePowRadicalField q p e := by
            refine IntermediateField.adjoin_le_iff.mpr ?_
            rintro w (hw | rfl)
            · have hF_le : F ≤ primePowRadicalField q p e := by
                refine IntermediateField.adjoin_le_iff.mpr ?_
                rintro _ ⟨i, rfl⟩
                dsimp only
                by_cases hit : i = t
                · subst hit
                  have : realRadical (p ^ e' i) (q i) = β ^ p := by
                    rw [hβ_pow]; simp [γR, e']
                  rw [this]
                  exact (primePowRadicalField q p e).pow_mem
                    (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩) p
                · have hi : realRadical (p ^ e' i) (q i) = realRadical (p ^ e i) (q i) := by
                    simp [e', hit]
                  rw [hi]
                  exact IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
              exact hF_le hw
            · exact IntermediateField.subset_adjoin ℚ _ ⟨t, rfl⟩
          exact hsub hz'
      let quot := c t / p
      let rem := c t % p
      have hc_eq : p * quot + rem = c t := Nat.div_add_mod (c t) p
      have hrem_lt : rem < p := Nat.mod_lt _ hp.pos
      let x₀R : ℝ :=
        (m : ℝ) * (∏ i ∈ Finset.univ.erase t, (realRadical (p ^ e' i) (q i)) ^ c i) * γR ^ quot
      have hx₀_pos : 0 < x₀R := by
        refine mul_pos (mul_pos (Rat.cast_pos.mpr hm_pos) ?_) (pow_pos hγ_pos _)
        exact Finset.prod_pos fun i _ => pow_pos (realRadical_pos _ (hq_prime i).pos) _
      have hx₀_mem : x₀R ∈ F := by
        refine F.mul_mem (F.mul_mem (F.algebraMap_mem m) ?_) (F.pow_mem hγ_mem quot)
        exact F.prod_mem fun i _ => F.pow_mem
          (show realRadical (p ^ e' i) (q i) ∈ F from IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩)
          (c i)
      let x₀ : F := ⟨x₀R, hx₀_mem⟩
      have hprod_split : (m : ℝ) * ∏ i : Fin r, (realRadical (p ^ e i) (q i)) ^ c i =
          x₀R * β ^ rem := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t)]
        have herase : ∏ i ∈ Finset.univ.erase t, (realRadical (p ^ e i) (q i)) ^ c i =
            ∏ i ∈ Finset.univ.erase t, (realRadical (p ^ e' i) (q i)) ^ c i :=
          Finset.prod_congr rfl fun i hi => by simp [e', Finset.ne_of_mem_erase hi]
        rw [herase]
        have hβc : β ^ c t = γR ^ quot * β ^ rem := by
          rw [← hc_eq, pow_add, pow_mul, hβ_pow]
        dsimp only [x₀R, β]
        rw [hβc]
        ring
      let y' : F⟮β⟯ :=
        ⟨(y : ℝ), by rw [← IntermediateField.mem_restrictScalars ℚ, ← hL_eq]; exact y.2⟩
      have hy'_pow : (y' : ℝ) ^ p = x₀R * β ^ rem := by
        rw [← hprod_split]; exact hy
      have hβ_int : IsIntegral F β := by
        refine ⟨Polynomial.X ^ p - Polynomial.C γ, Polynomial.monic_X_pow_sub_C _ hp.ne_zero, ?_⟩
        simp [γ, hβ_pow]
      have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C γ : Polynomial F) :=
        irreducible_X_pow_sub_C_of_prime hp hγ_np
      have hmin : minpoly F β = Polynomial.X ^ p - Polynomial.C γ :=
        (minpoly.eq_of_irreducible_of_monic hirr (by simp [γ, hβ_pow])
          (Polynomial.monic_X_pow_sub_C _ hp.ne_zero)).symm
      have : FiniteDimensional F F⟮β⟯ := IntermediateField.adjoin.finiteDimensional hβ_int
      have hdeg_Fβ : Module.finrank F F⟮β⟯ = p := by
        rw [IntermediateField.adjoin.finrank hβ_int, hmin, Polynomial.natDegree_X_pow_sub_C]
      let βF : F⟮β⟯ := ⟨β, IntermediateField.mem_adjoin_simple_self F β⟩
      have hnorm_β : Algebra.norm F βF = (-1 : F) ^ (p + 1) * γ := by
        let pb := IntermediateField.adjoin.powerBasis hβ_int
        have hgen : pb.gen = βF := by
          apply Subtype.ext
          change (pb.gen : ℝ) = β
          simp [pb, IntermediateField.adjoin.powerBasis_gen]
        rw [← hgen, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb]
        have hmin_gen : minpoly F pb.gen = Polynomial.X ^ p - Polynomial.C γ :=
          (minpoly.eq_of_irreducible_of_monic hirr
            (by
              simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
              apply Subtype.ext
              change (pb.gen : ℝ) ^ p - γR = 0
              rw [hgen]; exact sub_eq_zero.mpr hβ_pow)
            (Polynomial.monic_X_pow_sub_C _ hp.ne_zero)).symm
        have hpb_dim : pb.dim = p := by
          rw [IntermediateField.adjoin.powerBasis_dim, hmin, Polynomial.natDegree_X_pow_sub_C]
        rw [hpb_dim, hmin_gen]
        simp [hp.ne_zero.symm, pow_succ]
      have hrem0 : rem = 0 := by
        have heq_Fβ : y' ^ p = algebraMap F F⟮β⟯ x₀ * βF ^ rem := by
          apply Subtype.ext
          exact hy'_pow
        have hnorm_eq := congrArg (Algebra.norm F) heq_Fβ
        rw [map_pow, map_mul, map_pow, Algebra.norm_algebraMap, hdeg_Fβ, hnorm_β] at hnorm_eq
        rcases hp.eq_two_or_odd with rfl | hodd
        · have hsq_nn : (0 : ℝ) ≤ ((Algebra.norm F y' : F) : ℝ) ^ 2 := sq_nonneg _
          have hval : ((Algebra.norm F y' : F) : ℝ) ^ 2 = x₀R ^ 2 * (-γR) ^ rem := by
            have h1 := congrArg (fun w : F => (w : ℝ)) hnorm_eq
            have h2 : ((Algebra.norm F y' : F) : ℝ) ^ 2 = x₀R ^ 2 * ((-1 : ℝ) ^ 3 * γR) ^ rem := by
              simpa [x₀, γ] using h1
            have h3 : (-1 : ℝ) ^ 3 * γR = -γR := by ring
            rwa [h3] at h2
          by_contra hne
          have hrem1 : rem = 1 := by omega
          rw [hrem1, pow_one] at hval
          have hneg : x₀R ^ 2 * (-γR) < 0 :=
            mul_neg_of_pos_of_neg (sq_pos_of_pos hx₀_pos) (neg_lt_zero.mpr hγ_pos)
          linarith
        · have heven : Even (p + 1) := ⟨(p + 1) / 2, by omega⟩
          rw [heven.neg_one_pow, one_mul] at hnorm_eq
          have hx₀_ne : x₀ ≠ 0 := by
            intro h0
            have := congrArg (fun w : F => (w : ℝ)) h0
            exact hx₀_pos.ne' this
          have hdiv : (Algebra.norm F y' / x₀) ^ p = γ ^ rem := by
            rw [div_pow, hnorm_eq, mul_div_cancel_left₀ _ (pow_ne_zero p hx₀_ne)]
          have hres := ih e' hsum' (Pi.single t rem) 1 zero_lt_one
            (fun i => ⟨by simp [(hq_prime i).ne_one], by simp [(hq_prime i).ne_one]⟩)
            ⟨Algebra.norm F y' / x₀, by
              have h1 := congrArg (fun w : F => (w : ℝ)) hdiv
              have hprod : ∏ i : Fin r, (realRadical (p ^ e' i) (q i)) ^ (Pi.single t rem i) =
                  γR ^ rem := by
                rw [Finset.prod_eq_single t]
                · simp [γR, e']
                · intro i _ hit; simp [Pi.single_eq_of_ne hit]
                · intro h; exact absurd (Finset.mem_univ _) h
              simpa [hprod, γ] using h1⟩
          have hdvd_rem : p ∣ rem := by simpa using hres.1 t
          exact Nat.eq_zero_of_dvd_of_lt hdvd_rem hrem_lt
      have hp_ct : p ∣ c t := Nat.dvd_of_mod_eq_zero hrem0
      have hy'_x₀ : (y' : ℝ) ^ p = (x₀ : ℝ) := by
        simpa [hrem0, x₀] using hy'_pow
      obtain ⟨j, u, hj_lt, hx₀_eq⟩ :=
        kummer_step_real_subfield F hp hγ_pos hγ_np hx₀_pos hβ_pow hy'_x₀
      let c' : Fin r → ℕ := Function.update c t (quot + (p - j))
      have hgu_pow : ((γ * u : F) : ℝ) ^ p =
          (m : ℝ) * ∏ i : Fin r, (realRadical (p ^ e' i) (q i)) ^ c' i := by
        have h1 : (γ * u) ^ p = x₀ * γ ^ (p - j) := by
          rw [hx₀_eq]
          calc (γ * u) ^ p = γ ^ p * u ^ p := mul_pow γ u p
            _ = γ ^ (j + (p - j)) * u ^ p := by rw [Nat.add_sub_of_le hj_lt.le]
            _ = γ ^ j * u ^ p * γ ^ (p - j) := by rw [pow_add]; ring
        have h2 := congrArg (fun w : F => (w : ℝ)) h1
        push_cast at h2 ⊢
        rw [h2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t)]
        have herase : ∏ i ∈ Finset.univ.erase t, (realRadical (p ^ e' i) (q i)) ^ c' i =
            ∏ i ∈ Finset.univ.erase t, (realRadical (p ^ e' i) (q i)) ^ c i :=
          Finset.prod_congr rfl fun i hi => by simp [c', Finset.ne_of_mem_erase hi]
        rw [herase]
        have ht_term : (realRadical (p ^ e' t) (q t)) ^ c' t = γR ^ quot * γR ^ (p - j) := by
          dsimp only [c']
          rw [Function.update_self, pow_add]
          simp [γR, e']
        rw [ht_term]
        change x₀R * γR ^ (p - j) = _
        dsimp only [x₀R]
        ring
      have hIH := ih e' hsum' c' m hm_pos hm_cop ⟨γ * u, hgu_pow⟩
      refine ⟨?_, hIH.2⟩
      intro i
      by_cases hit : i = t
      · subst hit; exact hp_ct
      · simpa [c', hit] using hIH.1 i

end Papers.arxiv_2202_07961

end
