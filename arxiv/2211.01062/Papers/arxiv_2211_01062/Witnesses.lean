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

public import Papers.arxiv_2211_01062.Generators
public import Papers.arxiv_2211_01062.Membership
public import Papers.arxiv_2211_01062.ROABP
public import Papers.arxiv_2211_01062.SetMultilinear
public import Papers.arxiv_2211_01062.Simplicial
public import Papers.arxiv_2211_01062.Sparseness
public import Papers.arxiv_2211_01062.ZSubDeriv

import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Vacuity Witnesses

This module provides concrete, non-degenerate, intended-domain joint non-vacuity witnesses over
`ℚ` for the main definitions and theorems formalized in `Papers.arxiv_2211_01062`:

1. `witness_evc_zero_one`: concrete nonzero multilinear homogeneous `EVC^0_1` polynomial in
   `rfeVanishingIdeal` on `Fin 3 → ℚ`.
2. `witness_esmvc_setMultilinear`: concrete nonzero set-multilinear `ESMVC^0_1` polynomial on
   two disjoint variable blocks of `Fin 4 → ℚ`.
3. `witness_readOnceFormula_hit`: concrete multi-gate read-once arithmetic formula
   `(x_0 + x_1) * x_2` hit by `RFE^0_1`.
4. `witness_roabp_hit`: concrete 8-monomial width-1 `Cslib.Circuits.Arithmetic.IsROABP` polynomial
   `(x_0 + 1)(x_1 + 1)(x_2 + 1)` hit by `RFE^2_3` and `SV^3`.
5. `witness_simplicial_base_char`: concrete nonzero degree-2 polynomial satisfying the base-degree
   simplicial boundary characterization `vanideal_char_base`.
6. `witness_zsub_deriv_family`: concrete instantiation of the recursive zero-substitution /
   partial-derivative hitting framework `rfe_hits_of_zsub_deriv_family` on multilinear homogeneous
   polynomials.
-/

public section

open scoped Polynomial BigOperators

namespace Papers.arxiv_2211_01062

open Finset MvPolynomial Cslib.Circuits.Arithmetic

private def ratAbscissas3 : Fin 3 → ℚ := ![0, 1, 2]

private theorem ratAbscissas3_injective : Function.Injective ratAbscissas3 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [ratAbscissas3] at h ⊢

private def ratAbscissas4 : Fin 4 → ℚ := ![0, 1, 2, 3]

private theorem ratAbscissas4_injective : Function.Injective ratAbscissas4 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [ratAbscissas4] at h ⊢

/-- Concrete intended-domain witness for `evc`, `rfeVanishingIdeal`, `evc_example_zero_one`, and
`evc_linear_dependency` over `ℚ` on 3 variables. -/
theorem witness_evc_zero_one :
    let a : Fin 3 → ℚ := ![0, 1, 2]
    let p := evc a 0 1 id
    Function.Injective a ∧ p ≠ 0 ∧ IsMultilinear p ∧ p.IsHomogeneous 2 ∧
      p ∈ rfeVanishingIdeal a 0 1 ∧
      p = C (-1 : ℚ) * X 0 * X 1 + C (-1 : ℚ) * X 1 * X 2 + C (2 : ℚ) * X 2 * X 0 := by
  refine ⟨ratAbscissas3_injective, ?_, evc_isMultilinear _ 0 1 id, evc_isHomogeneous _ 0 1 id,
    evc_mem_rfeVanishingIdeal _ 0 1 id, ?_⟩
  · exact evc_ne_zero ratAbscissas3_injective Function.injective_id
  · rw [evc_example_zero_one]
    simp only [id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num

/-- Concrete intended-domain witness for `esmvc`, `IsSetMultilinear`, and
`setMultilinear_vanishing_eq_span_esmvc` over `ℚ` on 4 variables split into two blocks
`{0, 1}` and `{2, 3}`. -/
theorem witness_esmvc_setMultilinear :
    let a : Fin 4 → ℚ := ![0, 1, 2, 3]
    let Xblk : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2, 3}]
    let B : Fin 2 → Fin 2 → Fin 4 := ![![0, 1], ![2, 3]]
    let p := esmvc a 0 1 B
    Function.Injective a ∧ (Pairwise fun i j => Disjoint (Xblk i) (Xblk j)) ∧
      p ≠ 0 ∧ IsSetMultilinear Xblk p ∧ p ∈ rfeVanishingIdeal a 0 1 ∧
      p ∈ Submodule.span ℚ (esmvcFamily a 0 1 Xblk) := by
  intro a Xblk B p
  have hdisj : Pairwise fun i j => Disjoint (Xblk i) (Xblk j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [Xblk] at hij ⊢
  have hBinj : ∀ i : Fin 2, Function.Injective (B i) := by
    intro i r₁ r₂ hr
    fin_cases i <;> fin_cases r₁ <;> fin_cases r₂ <;> simp [B] at hr ⊢
  have hBunc : Function.Injective (Function.uncurry B) := by
    rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ h
    fin_cases i₁ <;> fin_cases r₁ <;> fin_cases i₂ <;> fin_cases r₂ <;>
      simp [B, Function.uncurry] at h ⊢
  have hne : p ≠ 0 := esmvc_ne_zero ratAbscissas4_injective hBunc
  have hBmem : ∀ (i : Fin 2) (r : Fin 2), B i r ∈ Xblk i := by
    intro i r; fin_cases i <;> fin_cases r <;> simp [B, Xblk]
  have hmem_span : p ∈ Submodule.span ℚ (esmvcFamily a 0 1 Xblk) :=
    Submodule.subset_span ⟨B, hBmem, hBinj, rfl⟩
  have hchar := (setMultilinear_vanishing_eq_span_esmvc ratAbscissas4_injective hdisj p).mpr
    hmem_span
  exact ⟨ratAbscissas4_injective, hdisj, hne, hchar.1, hchar.2, hmem_span⟩

/-- Concrete intended-domain witness for `ArithFormula.IsReadOnce` and
`rfe_hits_readOnceFormula` on the multi-gate formula `(x_0 + x_1) * x_2` over `ℚ`. -/
theorem witness_readOnceFormula_hit :
    let a : Fin 3 → ℚ := ![0, 1, 2]
    let f : ArithFormula ℚ 3 := .mul (.add (.var 0) (.var 1)) (.var 2)
    Function.Injective a ∧ f.IsReadOnce ∧ f.toMvPolynomial ≠ 0 ∧
      RFEHits a 0 1 f.toMvPolynomial := by
  intro a f
  have hro : f.IsReadOnce := by
    simp [f, ArithFormula.isReadOnce_mul, ArithFormula.isReadOnce_add]
  have hne : f.toMvPolynomial ≠ 0 := by
    intro h0
    have he := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (1 : ℚ))) h0
    simp [f] at he
  exact ⟨ratAbscissas3_injective, hro, hne,
    rfe_hits_readOnceFormula ratAbscissas3_injective hro hne⟩

/-- Concrete intended-domain witness for upstream `Cslib.Circuits.Arithmetic.IsROABP`, `HasROABP`,
`rfe_hits_roabp`, and `sv_hits_isROABP` on the 8-monomial polynomial
`(x_0 + 1)(x_1 + 1)(x_2 + 1)` over `ℚ`. -/
theorem witness_roabp_hit :
    let a : Fin 3 → ℚ := ![0, 1, 2]
    let p : MvPolynomial (Fin 3) ℚ := (X 0 + 1) * (X 1 + 1) * (X 2 + 1)
    Function.Injective a ∧ p ≠ 0 ∧ IsROABP 1 1 p ∧ HasROABP 1 p ∧
      RFEHits a 2 3 p ∧ SVHits a 3 p := by
  intro a p
  have hne : p ≠ 0 := by
    intro h0
    have he := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (0 : ℚ))) h0
    simp [p] at he
  have his : IsROABP 1 1 p := by
    refine ⟨[0, 1, 2], fun _ => Matrix.of (fun _ _ => Polynomial.X + 1), 0, 0, by decide, ?_, ?_⟩
    · intro _ _ _
      simp
    · simp only [p, roabpProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply,
        Matrix.of_apply, map_add, Polynomial.aeval_X, map_one, mul_one, mul_assoc]
  have hhas : HasROABP 1 p := hasROABP_of_isROABP his
  have hdeg : ∃ m ∈ p.support, m.degree ≤ 3 + 1 := by
    refine ⟨0, MvPolynomial.mem_support_iff.mpr ?_, by simp⟩
    rw [← MvPolynomial.constantCoeff_eq]
    simp [p]
  have hw : ((1 : ℕ) : ℚ) < ((3 : ℕ) : ℚ) / 3 + 1 := by norm_num
  exact ⟨ratAbscissas3_injective, hne, his, hhas,
    rfe_hits_roabp ratAbscissas3_injective (by omega : 1 ≤ 3) hne hdeg hw hhas,
    sv_hits_isROABP ratAbscissas3_injective (by omega : 1 ≤ 3) hne hdeg hw his⟩

/-- Concrete intended-domain witness for `vanideal_char_base` on the nonzero multilinear
degree-2 polynomial `EVC^0_1[0, 1, 2]` over `ℚ`. -/
theorem witness_simplicial_base_char :
    let a : Fin 3 → ℚ := ![0, 1, 2]
    let p := evc a 0 1 id
    p ≠ 0 ∧ p ∈ rfeVanishingIdeal a 0 1 ∧
      ∀ w : ℚ[X], w.natDegree ≤ 0 →
        polyBoundary ℚ a w (simplicialEncode a 2 p : ExteriorAlgebra ℚ (Fin 3 → ℚ)) = 0 := by
  intro a p
  have hne : p ≠ 0 := evc_ne_zero ratAbscissas3_injective Function.injective_id
  have hmem : p ∈ rfeVanishingIdeal a 0 1 := evc_mem_rfeVanishingIdeal a 0 1 id
  have hbdry := (vanideal_char_base ratAbscissas3_injective
    (evc_isMultilinear a 0 1 id) (evc_isHomogeneous a 0 1 id)).mp hmem
  exact ⟨hne, hmem, hbdry⟩

/-- Concrete intended-domain witness for `rfe_hits_of_zsub_deriv_family` instantiated with
multilinear homogeneous polynomials of degree `l` with `l + k ≤ n`, hitting `X 0 * X 1 + X 1 * X 2`
in 3 variables via `RFE^1_2`. -/
theorem witness_zsub_deriv_family :
    let a : Fin 3 → ℚ := ![0, 1, 2]
    let p : MvPolynomial (Fin 3) ℚ := X 0 * X 1 + X 1 * X 2
    p ≠ 0 ∧ RFESymbolicHits a 1 2 p := by
  classical
  intro a p
  let 𝒞 : ∀ (n : ℕ), ℕ → ℕ → Set (MvPolynomial (Fin n) ℚ) :=
    fun n k l => { q | IsMultilinear q ∧ q.IsHomogeneous l ∧ l + k ≤ n }
  have hzeroSubDrop_coeff : ∀ {m : ℕ} (i0 : Fin (m + 1)) (q : MvPolynomial (Fin (m + 1)) ℚ)
      (e : Fin m →₀ ℕ),
      (zeroSubDrop i0 q).coeff e = q.coeff (e.mapDomain i0.succAbove) := by
    intro m i0 q e
    have hinj : Function.Injective i0.succAbove := fun _ _ h => i0.succAboveEmb.injective h
    induction q using MvPolynomial.induction_on' with
    | monomial d c =>
      rw [zeroSubDrop_apply, aeval_monomial, algebraMap_eq]
      by_cases hdi : d i0 = 0
      · let d' : Fin m →₀ ℕ := d.comapDomain i0.succAbove hinj.injOn
        have hd_map : d'.mapDomain i0.succAbove = d := by
          ext j
          by_cases hj : j = i0
          · rw [hj, hdi, Finsupp.mapDomain_of_notMem_range _ _
              (fun ⟨x, hx⟩ => Fin.succAbove_ne i0 x hx)]
          · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hj
            rw [Finsupp.mapDomain_apply_of_injective hinj]
            exact Finsupp.comapDomain_apply _ _ _ _
        have hprod : (d.prod fun j k =>
            (Fin.insertNth (α := fun _ => MvPolynomial (Fin m) ℚ) i0 0 X j) ^ k) =
            monomial d' 1 := by
          rw [← hd_map, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
            (fun _ _ _ => pow_add _ _ _)]
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
          refine Finset.prod_congr rfl fun u _ => by rw [Fin.insertNth_apply_succAbove]
        rw [hprod, C_mul_monomial, mul_one, coeff_monomial, coeff_monomial]
        have hiff : d' = e ↔ d = e.mapDomain i0.succAbove := by
          constructor
          · rintro rfl; exact hd_map.symm
          · intro h; ext u
            have := congrArg (fun f : Fin (m + 1) →₀ ℕ => f (i0.succAbove u)) h
            rw [Finsupp.mapDomain_apply_of_injective hinj] at this
            simpa [d'] using this
        by_cases h : d' = e
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
      · have hprod0 : (d.prod fun j k =>
            (Fin.insertNth (α := fun _ => MvPolynomial (Fin m) ℚ) i0 0 X j) ^ k) = 0 := by
          rw [Finsupp.prod]
          refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hdi) ?_
          rw [Fin.insertNth_apply_same, zero_pow hdi]
        rw [hprod0, mul_zero, mvCoeff_zero, coeff_monomial, ite_eq_right]
        intro h
        have := congrArg (fun f : Fin (m + 1) →₀ ℕ => f i0) h
        rw [Finsupp.mapDomain_of_notMem_range _ _
          (fun ⟨x, hx⟩ => Fin.succAbove_ne i0 x hx)] at this
        exact hdi this
    | add r₁ r₂ h₁ h₂ => simp [map_add, h₁, h₂]
  have hpderivDrop_coeff : ∀ {m : ℕ} (i0 : Fin (m + 1)) (q : MvPolynomial (Fin (m + 1)) ℚ)
      (e : Fin m →₀ ℕ),
      (pderivDrop i0 q).coeff e = q.coeff (e.mapDomain i0.succAbove + Finsupp.single i0 1) := by
    intro m i0 q e
    change (zeroSubDrop i0 (MvPolynomial.pderiv i0 q)).coeff e = _
    rw [hzeroSubDrop_coeff, MvPolynomial.coeff_pderiv]
    have h0 : (e.mapDomain i0.succAbove) i0 = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨x, hx⟩ => Fin.succAbove_ne i0 x hx)
    rw [h0, Nat.cast_zero, zero_add, mul_one]
  have hscale_coeff : ∀ {n : ℕ} (s : Fin n → ℚ) (q : MvPolynomial (Fin n) ℚ) (m : Fin n →₀ ℕ),
      (scaleVars s q).coeff m = q.coeff m * m.prod (fun j e => s j ^ e) := by
    intro n s q m
    induction q using MvPolynomial.induction_on' with
    | monomial e c =>
      have hval : scaleVars s (monomial e c) =
          monomial e (c * e.prod fun j d => s j ^ d) := by
        simp only [scaleVars_apply, aeval_monomial, algebraMap_eq]
        have hprod : (e.prod fun j d => (C (s j) * X j : MvPolynomial (Fin n) ℚ) ^ d) =
            monomial e (e.prod fun j d => s j ^ d) := by
          simp_rw [mul_pow, ← map_pow, Finsupp.prod, Finset.prod_mul_distrib, ← map_prod]
          rw [MvPolynomial.monomial_eq, Finsupp.prod]
        rw [hprod, C_mul_monomial]
      rw [hval, coeff_monomial, coeff_monomial]
      split_ifs with he
      · subst he; rfl
      · simp
    | add r₁ r₂ h₁ h₂ => simp [map_add, h₁, h₂, add_mul]
  have hscale : ∀ n k l (s : Fin n → ℚ), (∀ i, s i ≠ 0) →
      ∀ q ∈ 𝒞 n k l, scaleVars s q ∈ 𝒞 n k l := by
    intro n k l s _ q ⟨hmul, hhom, hle⟩
    refine ⟨isMultilinear_iff_support.mpr fun m hm i => ?_, fun m hm => ?_, hle⟩
    · rw [MvPolynomial.mem_support_iff, hscale_coeff] at hm
      exact isMultilinear_iff_support.mp hmul m
        (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)) i
    · rw [hscale_coeff] at hm
      exact hhom (left_ne_zero_of_mul hm)
  have hstep : ∀ n k l, ∀ q ∈ 𝒞 n k l, q ≠ 0 →
      (k = 0 ∧ l = 0 ∧ ∀ (b : Fin n → ℚ), Function.Injective b → RFESymbolicHits b 0 0 q) ∨
      (0 < k ∧ ∃ (m : ℕ) (hn : n = m + 1) (iStar : Fin (m + 1)),
        zeroSubDrop iStar (hn ▸ q) ≠ 0 ∧ zeroSubDrop iStar (hn ▸ q) ∈ 𝒞 m (k - 1) l) ∨
      (0 < l ∧ ∃ (m : ℕ) (hn : n = m + 1) (iStar : Fin (m + 1)),
        pderivDrop iStar (hn ▸ q) ≠ 0 ∧ pderivDrop iStar (hn ▸ q) ∈ 𝒞 m k (l - 1)) := by
    intro n k l q ⟨hmul, hhom, hle⟩ hq0
    by_cases hl : 0 < l
    · right; right
      obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hq0
      have hdeg : e.degree = l := by
        have h := hhom (MvPolynomial.mem_support_iff.mp he)
        rw [Finsupp.weight_apply, Finsupp.sum] at h
        rw [Finsupp.degree_apply]
        simpa using h
      have he_ne : e.support.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have : e.degree = 0 := by rw [Finsupp.degree_apply, hempty]; simp
        omega
      obtain ⟨i0, hi0⟩ := he_ne
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i0.2; omega⟩
      have hinj : Function.Injective i0.succAbove := fun _ _ h => i0.succAboveEmb.injective h
      refine ⟨hl, m, rfl, i0, ?_, ?_⟩
      · have he1 : e i0 = 1 := by
          have := isMultilinear_iff_support.mp hmul e he i0
          have := Finsupp.mem_support_iff.mp hi0
          omega
        let e' : Fin m →₀ ℕ := e.comapDomain i0.succAbove hinj.injOn
        have hmap : e'.mapDomain i0.succAbove + Finsupp.single i0 1 = e := by
          ext j
          by_cases hj : j = i0
          · rw [hj, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨x, hx⟩ => Fin.succAbove_ne i0 x hx),
              zero_add, he1]
          · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hj
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj, add_zero,
              Finsupp.mapDomain_apply_of_injective hinj]
            exact Finsupp.comapDomain_apply _ _ _ _
        intro h0
        have hc := hpderivDrop_coeff i0 q e'
        rw [h0, mvCoeff_zero, hmap] at hc
        exact MvPolynomial.mem_support_iff.mp he hc.symm
      · refine ⟨isMultilinear_iff_support.mpr fun d hd u => ?_, fun d hd => ?_, by omega⟩
        · rw [MvPolynomial.mem_support_iff, hpderivDrop_coeff] at hd
          have h := isMultilinear_iff_support.mp hmul _ (MvPolynomial.mem_support_iff.mpr hd)
            (i0.succAbove u)
          rwa [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective hinj,
            Finsupp.single_eq_of_ne (Fin.succAbove_ne i0 u), add_zero] at h
        · rw [hpderivDrop_coeff] at hd
          have h := hhom hd
          rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply] at h
          simp only [Pi.one_apply, smul_eq_mul, mul_one] at h
          rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl] at h
          rw [Finsupp.weight_apply]
          simp only [Pi.one_apply, smul_eq_mul, mul_one]
          omega
    · have hl0 : l = 0 := by omega
      subst hl0
      have hq_zero_supp : ∀ d : Fin n →₀ ℕ, q.coeff d ≠ 0 → d = 0 := fun d hd => by
        have h := hhom hd
        rw [Finsupp.weight_apply, Finsupp.sum] at h
        simp only [Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_eq_zero_iff] at h
        ext j
        by_cases hj : j ∈ d.support
        · exact h j hj
        · exact Finsupp.notMem_support_iff.mp hj
      by_cases hk : 0 < k
      · right; left
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        let i0 : Fin (m + 1) := 0
        refine ⟨hk, m, rfl, i0, ?_, ?_⟩
        · obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hq0
          have he0 : e = 0 := hq_zero_supp e (MvPolynomial.mem_support_iff.mp he)
          subst he0
          intro h0
          have hc := hzeroSubDrop_coeff i0 q 0
          rw [h0, mvCoeff_zero, Finsupp.mapDomain_zero] at hc
          exact MvPolynomial.mem_support_iff.mp he hc.symm
        · refine ⟨isMultilinear_iff_support.mpr fun d hd u => ?_, fun d hd => ?_, by omega⟩
          · rw [MvPolynomial.mem_support_iff, hzeroSubDrop_coeff] at hd
            have h := isMultilinear_iff_support.mp hmul _ (MvPolynomial.mem_support_iff.mpr hd)
              (i0.succAbove u)
            rwa [Finsupp.mapDomain_apply_of_injective (f := i0.succAbove)
              (fun _ _ h' => i0.succAboveEmb.injective h')] at h
          · rw [hzeroSubDrop_coeff] at hd
            have h := hhom hd
            rw [Finsupp.weight_apply] at h
            simp only [Pi.one_apply, smul_eq_mul, mul_one] at h
            rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at h
            simpa [Finsupp.weight_apply] using h
      · left
        have hk0 : k = 0 := by omega
        refine ⟨hk0, rfl, fun b _ => ?_⟩
        have hqC : q = C (q.coeff 0) := by
          ext d
          rw [coeff_C]
          by_cases hd : d = 0
          · subst hd; simp
          · rw [ite_eq_right (Ne.symm hd)]
            by_contra hne
            exact hd (hq_zero_supp d hne)
        have hqC0 : q.coeff 0 ≠ 0 := by
          intro h0; exact hq0 (by rw [hqC, h0, map_zero])
        intro hmem
        rw [mem_rfeSymbolicIdeal_iff, hqC, MvPolynomial.eval₂_C] at hmem
        exact hqC0 ((algebraMap ℚ (FractionRing (MvPolynomial (RFEParam 0 0) ℚ))).injective
          (by rw [hmem, map_zero]))
  have hne : p ≠ 0 := by
    intro h0
    have he := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (1 : ℚ))) h0
    simp [p] at he
  have hp_mem : p ∈ 𝒞 3 1 2 := by
    refine ⟨?_, ?_, by omega⟩
    · have hX_supp : ∀ (j : Fin 3) (m : Fin 3 →₀ ℕ),
          m ∈ (X j : MvPolynomial (Fin 3) ℚ).support → m = Finsupp.single j 1 := by
        intro j m hm
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm
        by_contra h
        simp [Ne.symm h] at hm
      have h01 : IsMultilinear ((X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) * X 1) :=
        (isMultilinear_X (0 : Fin 3)).mul_of_disjoint (isMultilinear_X (1 : Fin 3)) fun m₁ hm₁
            m₂ hm₂ i => by
          rw [hX_supp 0 m₁ hm₁, hX_supp 1 m₂ hm₂]
          fin_cases i <;> simp
      have h12 : IsMultilinear ((X (1 : Fin 3) : MvPolynomial (Fin 3) ℚ) * X 2) :=
        (isMultilinear_X (1 : Fin 3)).mul_of_disjoint (isMultilinear_X (2 : Fin 3)) fun m₁ hm₁
            m₂ hm₂ i => by
          rw [hX_supp 1 m₁ hm₁, hX_supp 2 m₂ hm₂]
          fin_cases i <;> simp
      exact h01.add h12
    · exact ((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 3)).mul
        (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 3))).add
        ((MvPolynomial.isHomogeneous_X ℚ (1 : Fin 3)).mul
        (MvPolynomial.isHomogeneous_X ℚ (2 : Fin 3)))
  exact ⟨hne, rfe_hits_of_zsub_deriv_family 𝒞 (fun _ _ _ _ h => h.1) hscale hstep 3 3 1 2 rfl
    a ratAbscissas3_injective p hp_mem hne⟩

end Papers.arxiv_2211_01062
