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

public import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
public import Papers.arxiv_2211_01062.Membership
public import Papers.arxiv_2211_01062.ROABPNisan

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Ingredients for Constant-Width ROABP Hitting Sets

This module formalizes the four structural ingredients of Section 7.2
(`s.constant-width-roabp.tex`):
- `roabp_coef_eqns` (`lem.application.roabp.coef-eqns`)
- `roabp_zero_out_blocks` (`prop:ROABP:zero`)
- `roabp_exists_zero_to_nonzero` (`claim:ROABP:dselect`)
- `roabp_exists_var_rank_drop` (`claim.existence`) via total regularity of Cauchy matrices.
-/

public section

open scoped Polynomial BigOperators Matrix

namespace Papers.arxiv_2211_01062

open Finset MvPolynomial Cslib.Circuits.Arithmetic

section ROABPHitting

variable {F : Type*} [Field F] {n : ℕ}

private theorem finsupp_degree_eq_weight {σ : Type*} (m : σ →₀ ℕ) :
    m.degree = Finsupp.weight 1 m := by
  simp [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum]

private theorem finsupp_degree_add {σ : Type*} (m₁ m₂ : σ →₀ ℕ) :
    (m₁ + m₂).degree = m₁.degree + m₂.degree := by
  simp [finsupp_degree_eq_weight, map_add]

/-- The multilinear monomial exponent `∑ i ∈ S, single i 1` associated to a subset `S ⊆ Fin n`. -/
@[expose] noncomputable def monoOfFinset (S : Finset (Fin n)) : Fin n →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

@[simp]
theorem monoOfFinset_apply (S : Finset (Fin n)) (i : Fin n) :
    monoOfFinset S i = if i ∈ S then 1 else 0 := by
  classical
  simp only [monoOfFinset, finsupp_finset_sum_apply]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hnot; exact absurd hi hnot
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [hji]

theorem monoOfFinset_support (S : Finset (Fin n)) : (monoOfFinset S).support = S := by
  ext i
  simp [Finsupp.mem_support_iff]

theorem monoOfFinset_degree (S : Finset (Fin n)) : (monoOfFinset S).degree = S.card := by
  rw [Finsupp.degree_apply, monoOfFinset_support]
  calc ∑ i ∈ S, monoOfFinset S i = ∑ i ∈ S, 1 := Finset.sum_congr rfl fun i hi => by simp [hi]
    _ = S.card := by simp

theorem monoOfFinset_filter (S U : Finset (Fin n)) :
    (monoOfFinset S).filter (· ∈ U) = monoOfFinset (S ∩ U) := by
  ext i
  simp only [Finsupp.filter_apply, monoOfFinset_apply, Finset.mem_inter]
  by_cases hiU : i ∈ U <;> by_cases hiS : i ∈ S <;> simp [hiU, hiS]

theorem monoOfFinset_union_of_disjoint {S T : Finset (Fin n)} (h : Disjoint S T) :
    monoOfFinset (S ∪ T) = monoOfFinset S + monoOfFinset T := by
  ext i
  simp only [Finsupp.add_apply, monoOfFinset_apply, Finset.mem_union]
  by_cases hiS : i ∈ S
  · have hiT : i ∉ T := Finset.disjoint_left.mp h hiS
    simp [hiS, hiT]
  · by_cases hiT : i ∈ T <;> simp [hiS, hiT]

theorem monoOfFinset_eq_of_isMultilinear {p : MvPolynomial (Fin n) F} (hp : IsMultilinear p)
    {m : Fin n →₀ ℕ} (hm : m ∈ p.support) :
    m = monoOfFinset m.support := by
  ext i
  simp only [monoOfFinset_apply, Finsupp.mem_support_iff]
  have hle := isMultilinear_iff_support.mp hp m hm i
  by_cases h : m i = 0
  · simp [h]
  · rw [ite_eq_left h]; omega

/-- **Proposition `lem.application.roabp.coef-eqns`**:
for a multilinear homogeneous degree-`(l + 1)` polynomial `p ∈ rfeSymbolicIdeal a (l - 1) l`,
partition `U ⊔ Uᶜ`, subsets `I ⊆ U` and `J ⊆ Uᶜ` with `|I| + |J| = l`, and any `i* ∈ I ∪ J`,
the adjacent-block entries of `C_{U, Uᶜ}(p)` satisfy the Cauchy linear equation
`∑_{i ∈ U \ I} C({i} ∪ I, J) / (a_i - a_{i*}) + ∑_{i ∈ Uᶜ \ J} C(I, {i} ∪ J) / (a_i - a_{i*}) =
  0`. -/
theorem roabp_coef_eqns {a : Fin n → F} (ha : Function.Injective a) {l : ℕ}
    {p : MvPolynomial (Fin n) F} (hp_ideal : p ∈ rfeSymbolicIdeal a (l - 1) l)
    (hp_mul : IsMultilinear p) (hp_hom : p.IsHomogeneous (l + 1))
    (U : Finset (Fin n)) {I J : Finset (Fin n)} (hIU : I ⊆ U) (hJV : J ⊆ Uᶜ)
    (hcard : I.card + J.card = l) {iStar : Fin n} (hiStar : iStar ∈ I ∪ J) :
    (∑ i ∈ U \ I, p.coeff (monoOfFinset (insert i (I ∪ J))) / (a i - a iStar)) +
    (∑ i ∈ Uᶜ \ J, p.coeff (monoOfFinset (insert i (I ∪ J))) / (a i - a iStar)) = 0 := by
  classical
  let L : Finset (Fin n) := I ∪ J
  let K : Finset (Fin n) := L.erase iStar
  have hIJ_disj : Disjoint I J := disjoint_compl_right.mono hIU hJV
  have hLcard : L.card = l := by rw [Finset.card_union_of_disjoint hIJ_disj, hcard]
  have hKcard : K.card = l - 1 := by rw [Finset.card_erase_of_mem hiStar, hLcard]
  have hKL_union : K ∪ L = L := Finset.union_eq_right.mpr (Finset.erase_subset iStar L)
  let dStar : DegreePattern (K ∪ L) := fun _ => 1
  have hdStar_ext : IsExtremal K L p dStar := by
    intro d hd _ hgeL
    ext ⟨j, hj⟩
    have hjL : j ∈ L := hKL_union ▸ hj
    have h1 : 1 ≤ d ⟨j, hj⟩ := hgeL j hjL
    obtain ⟨m, hm, hmatch⟩ := hd
    have hle1 : m j ≤ 1 := isMultilinear_iff_support.mp hp_mul m hm j
    have hdm : d ⟨j, hj⟩ = m j := (hmatch ⟨j, hj⟩).symm
    change d ⟨j, hj⟩ = 1
    omega
  -- By Zoom Lemma with z = 1, eval (rfeTestPoint a K L) (patternCoeff dStar p) = 0.
  have hev0 : eval (rfeTestPoint a K L) (patternCoeff dStar p) = 0 := by
    by_contra hne
    have hhit := zoom_lemma_symbolic ha K L hdStar_ext (z := 1) (by simpa using hne)
    rw [hKcard, hLcard] at hhit
    exact hhit hp_ideal
  -- Compute `patternCoeff dStar p = ∑ i ∈ Lᶜ, p.coeff (monoOfFinset (insert i L)) • X i`.
  have hpat_eq : patternCoeff dStar p =
      ∑ i ∈ Lᶜ, C (p.coeff (monoOfFinset (insert i L))) * X i := by
    ext m
    rw [coeff_patternCoeff, MvPolynomial.coeff_sum]
    have hsum_dStar : (∑ j : ↥(K ∪ L), Finsupp.single j.1 (dStar j)) = monoOfFinset L := by
      ext x
      rw [finsupp_finset_sum_apply, monoOfFinset_apply]
      by_cases hx : x ∈ L
      · have hxKL : x ∈ K ∪ L := hKL_union.symm ▸ hx
        rw [ite_eq_left hx, Finset.sum_eq_single ⟨x, hxKL⟩]
        · simp [dStar]
        · intro j _ hj
          have hne : j.1 ≠ x := fun h => hj (Subtype.ext h)
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [ite_eq_right hx]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hjL : j.1 ∈ L := by
          rcases Finset.mem_union.mp j.2 with h | h
          · exact Finset.erase_subset iStar L h
          · exact h
        have hne : j.1 ≠ x := fun h => hx (h ▸ hjL)
        simp [hne]
    rw [hsum_dStar]
    have hterm_X : ∀ i : Fin n,
        (C (p.coeff (monoOfFinset (insert i L))) * X i).coeff m =
          if m = Finsupp.single i 1 then p.coeff (monoOfFinset (insert i L)) else 0 :=
      fun i => by
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      by_cases hm : m = Finsupp.single i 1
      · simp [hm]
      · simp [hm, Ne.symm hm]
    simp_rw [hterm_X]
    by_cases hzero : ∀ j ∈ K ∪ L, m j = 0
    · rw [ite_eq_left hzero]
      by_cases hcoeff : p.coeff (m + monoOfFinset L) = 0
      · rw [hcoeff]
        symm
        refine Finset.sum_eq_zero fun i hi => ?_
        split_ifs with hm
        · subst hm
          have hiL : i ∉ L := Finset.mem_compl.mp hi
          have hins : monoOfFinset (insert i L) = Finsupp.single i 1 + monoOfFinset L := by
            rw [monoOfFinset, Finset.sum_insert hiL]; rfl
          rw [hins, hcoeff]
        · rfl
      · have hdeg : (m + monoOfFinset L).degree = l + 1 := by
          rw [finsupp_degree_eq_weight]; exact hp_hom hcoeff
        rw [finsupp_degree_add, monoOfFinset_degree, hLcard] at hdeg
        have hmdeg : m.degree = 1 := by omega
        -- So m = Finsupp.single i 1 for a unique i ∉ L!
        have hm_ne : m ≠ 0 := by intro h0; rw [h0, map_zero Finsupp.degree] at hmdeg; omega
        obtain ⟨i, hi_supp⟩ := Finsupp.support_nonempty_iff.mpr hm_ne
        have hmi_pos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_supp)
        have hmi_le : m i ≤ 1 := by
          have := finsupp_le_degree m i; omega
        have hmi1 : m i = 1 := by omega
        have hm_eq : m = Finsupp.single i 1 := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [hmi1]
          · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hji)]
            by_contra hmj
            have hj_supp : j ∈ m.support := Finsupp.mem_support_iff.mpr hmj
            have hsum_ge : m i + m j ≤ m.degree := by
              rw [Finsupp.degree_apply]
              have hpair : ({i, j} : Finset (Fin n)) ⊆ m.support := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx
                · exact hi_supp
                · exact (Finset.mem_singleton.mp hx) ▸ hj_supp
              calc m i + m j = ∑ x ∈ ({i, j} : Finset (Fin n)), m x := by
                    rw [Finset.sum_pair (Ne.symm hji)]
                _ ≤ ∑ x ∈ m.support, m x := Finset.sum_le_sum_of_subset hpair
            have hmj_pos : 0 < m j := Nat.pos_of_ne_zero hmj
            omega
        have hiL : i ∉ L := fun hiL => by
          have := hzero i (hKL_union.symm ▸ hiL)
          omega
        rw [Finset.sum_eq_single i]
        · rw [ite_eq_left hm_eq, hm_eq]
          have hins : monoOfFinset (insert i L) = Finsupp.single i 1 + monoOfFinset L := by
            rw [monoOfFinset, Finset.sum_insert hiL]; rfl
          rw [hins]
        · intro j _ hji
          rw [ite_eq_right]
          intro h
          rw [hm_eq] at h
          exact hji ((Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0)) h).symm
        · intro hnot; exact absurd (Finset.mem_compl.mpr hiL) hnot
    · rw [ite_eq_right hzero]
      symm
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [ite_eq_right]
      rintro rfl
      apply hzero
      intro j hj
      have hjL : j ∈ L := hKL_union ▸ hj
      have hji : j ≠ i := fun h => (Finset.mem_compl.mp hi) (h ▸ hjL)
      simp [hji.symm]
  -- Evaluate `patternCoeff dStar p` at `rfeTestPoint a K L`.
  have hpt : ∀ i ∈ Lᶜ, rfeTestPoint a K L i = (a i - a iStar)⁻¹ := fun i _ => by
    simp only [rfeTestPoint_apply]
    have hKL_diff : K \ L = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (Finset.erase_subset iStar L)
    have hLK_diff : L \ K = {iStar} := by
      ext x
      simp only [K, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨hxL, hnot⟩; by_contra hne; exact hnot ⟨hne, hxL⟩
      · rintro rfl; exact ⟨hiStar, fun h => h.1 rfl⟩
    rw [hKL_diff, hLK_diff, Finset.prod_empty, Finset.prod_singleton, one_div]
  rw [hpat_eq, map_sum] at hev0
  have hev1 : ∑ i ∈ Lᶜ, p.coeff (monoOfFinset (insert i L)) / (a i - a iStar) = 0 := by
    rw [← hev0]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, eval_C, eval_X, hpt i hi, div_eq_mul_inv]
  -- Split `Lᶜ = (U \ I) ∪ (Uᶜ \ J)` (disjoint union!).
  have hLc_eq : Lᶜ = (U \ I) ∪ (Uᶜ \ J) := by
    ext i
    simp only [L, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, not_or]
    by_cases hiU : i ∈ U
    · constructor
      · rintro ⟨hiI, _⟩; exact Or.inl ⟨hiU, hiI⟩
      · rintro (⟨_, hiI⟩ | ⟨hiUc, _⟩)
        · exact ⟨hiI, fun hiJ => (Finset.mem_compl.mp (hJV hiJ)) hiU⟩
        · exact absurd hiU hiUc
    · constructor
      · rintro ⟨_, hiJ⟩; exact Or.inr ⟨hiU, hiJ⟩
      · rintro (⟨hiU', _⟩ | ⟨_, hiJ⟩)
        · exact absurd hiU' hiU
        · exact ⟨fun hiI => hiU (hIU hiI), hiJ⟩
  have hdisj_split : Disjoint (U \ I) (Uᶜ \ J) :=
    disjoint_compl_right.mono Finset.sdiff_subset Finset.sdiff_subset
  rw [hLc_eq, Finset.sum_union hdisj_split] at hev1
  exact hev1

/-- **Proposition `prop:ROABP:zero` (Ingredient 3)**:
for a multilinear homogeneous degree-`(l + 1)` polynomial `p ∈ rfeSymbolicIdeal a (l - 1) l`,
partition `U ⊔ Uᶜ`, and two zero-block positions `d₁ ≤ d₂` in `{-1, …, l + 2}` (with sentinel
blocks `C_{-1} = C_{l+2} = 0`), zeroing out all blocks outside `[d₁, d₂]` yields a polynomial
`p' ∈ rfeSymbolicIdeal a (l - 1) l`. -/
theorem roabp_zero_out_blocks {a : Fin n → F} (ha : Function.Injective a) {l : ℕ}
    {p : MvPolynomial (Fin n) F} (hp_ideal : p ∈ rfeSymbolicIdeal a (l - 1) l)
    (hp_mul : IsMultilinear p) (hp_hom : p.IsHomogeneous (l + 1))
    (U : Finset (Fin n)) {d₁ d₂ : ℤ}
    (hzero₁ : 0 ≤ d₁ → d₁ ≤ l + 1 → splitDegreePart U d₁.toNat p = 0)
    (hzero₂ : 0 ≤ d₂ → d₂ ≤ l + 1 → splitDegreePart U d₂.toNat p = 0) :
    (∑ d ∈ (Finset.range (l + 2)).filter (fun d : ℕ => d₁ ≤ (d : ℤ) ∧ (d : ℤ) ≤ d₂),
      splitDegreePart U d p) ∈ rfeSymbolicIdeal a (l - 1) l := by
  classical
  let p' := ∑ d ∈ (Finset.range (l + 2)).filter (fun d : ℕ => d₁ ≤ (d : ℤ) ∧ (d : ℤ) ≤ d₂),
    splitDegreePart U d p
  by_cases hp'0 : p' = 0
  · change p' ∈ rfeSymbolicIdeal a (l - 1) l; rw [hp'0]; exact Submodule.zero_mem _
  have hp_ne : p ≠ 0 := by
    intro h0; apply hp'0
    refine Finset.sum_eq_zero fun d _ => ?_
    ext m; simp [coeff_splitDegreePart, h0]
  have hp'_coeff : ∀ m : Fin n →₀ ℕ,
      p'.coeff m = if d₁ ≤ ((m.filter (· ∈ U)).degree : ℤ) ∧
          ((m.filter (· ∈ U)).degree : ℤ) ≤ d₂ then p.coeff m else 0 := fun m => by
    simp only [p', MvPolynomial.coeff_sum, coeff_splitDegreePart]
    by_cases hm : p.coeff m = 0
    · simp [hm]
    · have hdegm : m.degree = l + 1 := by
        rw [finsupp_degree_eq_weight]; exact hp_hom hm
      have hUle : (m.filter (· ∈ U)).degree ≤ l + 1 := by
        calc (m.filter (· ∈ U)).degree ≤ m.degree := by
              rw [Finsupp.degree_apply, Finsupp.degree_apply]
              calc ∑ i ∈ (m.filter (· ∈ U)).support, (m.filter (· ∈ U)) i
                  ≤ ∑ i ∈ m.support, (m.filter (· ∈ U)) i :=
                    Finset.sum_le_sum_of_subset
                      (by rw [Finsupp.support_filter]; exact Finset.filter_subset _ _)
                _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ => by
                    rw [Finsupp.filter_apply]; split_ifs <;> omega
          _ = l + 1 := hdegm
      by_cases hband : d₁ ≤ ((m.filter (· ∈ U)).degree : ℤ) ∧
          ((m.filter (· ∈ U)).degree : ℤ) ≤ d₂
      · rw [ite_eq_left hband, Finset.sum_eq_single (m.filter (· ∈ U)).degree]
        · rw [ite_eq_left rfl]
        · intro d _ hne; rw [ite_eq_right hne.symm]
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hband⟩) hnot
      · rw [ite_eq_right hband]
        refine Finset.sum_eq_zero fun d hd => ?_
        rw [ite_eq_right]
        intro heq
        exact hband (heq ▸ (Finset.mem_filter.mp hd).2)
  have hp'_mul : IsMultilinear p' := by
    rw [isMultilinear_iff_support]
    intro m hm
    rw [MvPolynomial.mem_support_iff, hp'_coeff] at hm
    split_ifs at hm with hband
    · exact isMultilinear_iff_support.mp hp_mul m (MvPolynomial.mem_support_iff.mpr hm)
    · exact absurd rfl hm
  have hp'_hom : p'.IsHomogeneous (l + 1) := by
    intro m hm
    rw [hp'_coeff] at hm
    split_ifs at hm with hband
    · exact hp_hom hm
    · exact absurd rfl hm
  -- Apply membership_test_homog_symbolic!
  have hp_test := (membership_test_homog_symbolic ha hp_ne hp_mul hp_hom).mp hp_ideal
  rw [membership_test_homog_symbolic ha hp'0 hp'_mul hp'_hom]
  refine ⟨hp_test.1, fun K L hKL hK hL => ?_⟩
  let r : ℕ := (L ∩ U).card
  -- Every monomial contributing to `partialZero L K q` (for multilinear homog deg `l + 1` `q`)
  -- has `U`-degree `r + 1` (if `i ∈ U`) or `r` (if `i ∉ U`).
  have hpart_formula : ∀ (q : MvPolynomial (Fin n) F), IsMultilinear q → q.IsHomogeneous (l + 1) →
      partialZero L K q =
        ∑ i ∈ (K ∪ L)ᶜ, C (q.coeff (monoOfFinset (insert i L))) * X i := fun q hqm hqh => by
    rw [partialZero_eq_patternCoeff hKL hqm]
    ext m
    rw [coeff_patternCoeff, MvPolynomial.coeff_sum]
    have hsum_pat : (∑ j : ↥(K ∪ L), Finsupp.single j.1 (if j.1 ∈ L then 1 else 0)) =
        monoOfFinset L := by
      ext x
      rw [finsupp_finset_sum_apply, monoOfFinset_apply]
      by_cases hxL : x ∈ L
      · have hxKL : x ∈ K ∪ L := Finset.mem_union_right K hxL
        rw [ite_eq_left hxL, Finset.sum_eq_single ⟨x, hxKL⟩]
        · simp [hxL]
        · intro j _ hj
          have hne : j.1 ≠ x := fun h => hj (Subtype.ext h)
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [ite_eq_right hxL]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hjL : j.1 ∈ L
        · have hne : j.1 ≠ x := fun h => hxL (h ▸ hjL)
          simp [hjL, hne]
        · simp [hjL]
    rw [hsum_pat]
    have hterm_X : ∀ i : Fin n,
        (C (q.coeff (monoOfFinset (insert i L))) * X i).coeff m =
          if m = Finsupp.single i 1 then q.coeff (monoOfFinset (insert i L)) else 0 :=
      fun i => by
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      by_cases hm : m = Finsupp.single i 1
      · simp [hm]
      · simp [hm, Ne.symm hm]
    simp_rw [hterm_X]
    by_cases hzero : ∀ j ∈ K ∪ L, m j = 0
    · rw [ite_eq_left hzero]
      by_cases hcoeff : q.coeff (m + monoOfFinset L) = 0
      · rw [hcoeff]; symm
        refine Finset.sum_eq_zero fun i hi => ?_
        split_ifs with hm
        · subst hm
          have hiL : i ∉ L := fun h => (Finset.mem_compl.mp hi) (Finset.mem_union_right K h)
          have hins : monoOfFinset (insert i L) = Finsupp.single i 1 + monoOfFinset L := by
            rw [monoOfFinset, Finset.sum_insert hiL]; rfl
          rw [hins, hcoeff]
        · rfl
      · have hdeg : (m + monoOfFinset L).degree = l + 1 := by
          rw [finsupp_degree_eq_weight]; exact hqh hcoeff
        rw [finsupp_degree_add, monoOfFinset_degree, hL] at hdeg
        have hmdeg : m.degree = 1 := by omega
        have hm_ne : m ≠ 0 := by intro h0; rw [h0, map_zero Finsupp.degree] at hmdeg; omega
        obtain ⟨i, hi_supp⟩ := Finsupp.support_nonempty_iff.mpr hm_ne
        have hmi_pos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_supp)
        have hmi_le : m i ≤ 1 := by
          have := finsupp_le_degree m i; omega
        have hmi1 : m i = 1 := by omega
        have hm_eq : m = Finsupp.single i 1 := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [hmi1]
          · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hji)]
            by_contra hmj
            have hj_supp : j ∈ m.support := Finsupp.mem_support_iff.mpr hmj
            have hsum_ge : m i + m j ≤ m.degree := by
              rw [Finsupp.degree_apply]
              have hpair : ({i, j} : Finset (Fin n)) ⊆ m.support := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx
                · exact hi_supp
                · exact (Finset.mem_singleton.mp hx) ▸ hj_supp
              calc m i + m j = ∑ x ∈ ({i, j} : Finset (Fin n)), m x := by
                    rw [Finset.sum_pair (Ne.symm hji)]
                _ ≤ ∑ x ∈ m.support, m x := Finset.sum_le_sum_of_subset hpair
            have hmj_pos : 0 < m j := Nat.pos_of_ne_zero hmj
            omega
        have hiKL : i ∉ K ∪ L := fun hiKL => by have := hzero i hiKL; omega
        have hiL : i ∉ L := fun h => hiKL (Finset.mem_union_right K h)
        rw [Finset.sum_eq_single i]
        · rw [ite_eq_left hm_eq, hm_eq]
          have hins : monoOfFinset (insert i L) = Finsupp.single i 1 + monoOfFinset L := by
            rw [monoOfFinset, Finset.sum_insert hiL]; rfl
          rw [hins]
        · intro j _ hji
          rw [ite_eq_right]; intro h; rw [hm_eq] at h
          exact hji ((Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0)) h).symm
        · intro hnot; exact absurd (Finset.mem_compl.mpr hiKL) hnot
    · rw [ite_eq_right hzero]; symm
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [ite_eq_right]; rintro rfl; apply hzero
      intro j hj
      have hji : j ≠ i := fun h => (Finset.mem_compl.mp hi) (h ▸ hj)
      simp [hji.symm]
  -- Case split on whether `{r, r + 1}` lies inside `[d₁, d₂]` or outside!
  have hdeg_ins : ∀ i ∈ (K ∪ L)ᶜ,
      ((monoOfFinset (insert i L)).filter (· ∈ U)).degree =
        if i ∈ U then r + 1 else r := fun i hi => by
    have hiL : i ∉ L := fun h => (Finset.mem_compl.mp hi) (Finset.mem_union_right K h)
    rw [monoOfFinset_filter, monoOfFinset_degree]
    by_cases hiU : i ∈ U
    · rw [ite_eq_left hiU]
      have hins : insert i L ∩ U = insert i (L ∩ U) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxL, hxU⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxL, hxU⟩
        · rintro (rfl | ⟨hxL, hxU⟩)
          · exact ⟨Or.inl rfl, hiU⟩
          · exact ⟨Or.inr hxL, hxU⟩
      rw [hins, Finset.card_insert_of_notMem (fun h => hiL (Finset.mem_inter.mp h).1)]
    · rw [ite_eq_right hiU]
      have hins : insert i L ∩ U = L ∩ U := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxL, hxU⟩
          · exact absurd hxU hiU
          · exact ⟨hxL, hxU⟩
        · rintro ⟨hxL, hxU⟩; exact ⟨Or.inr hxL, hxU⟩
      rw [hins]
  have hzero_at : ∀ (d : ℤ) (m : Fin n →₀ ℕ),
      (∀ h : 0 ≤ d, d ≤ l + 1 → splitDegreePart U d.toNat p = 0) →
      ((m.filter (· ∈ U)).degree : ℤ) = d → p.coeff m = 0 := fun d m hz hmd => by
    by_cases hm : p.coeff m = 0
    · exact hm
    · have hdegm : m.degree = l + 1 := by
        rw [finsupp_degree_eq_weight]; exact hp_hom hm
      have hUle : (m.filter (· ∈ U)).degree ≤ l + 1 := by
        calc (m.filter (· ∈ U)).degree ≤ m.degree := by
              rw [Finsupp.degree_apply, Finsupp.degree_apply]
              calc ∑ i ∈ (m.filter (· ∈ U)).support, (m.filter (· ∈ U)) i
                  ≤ ∑ i ∈ m.support, (m.filter (· ∈ U)) i :=
                    Finset.sum_le_sum_of_subset
                      (by rw [Finsupp.support_filter]; exact Finset.filter_subset _ _)
                _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ => by
                    rw [Finsupp.filter_apply]; split_ifs <;> omega
          _ = l + 1 := hdegm
      have hd0 : 0 ≤ d := by omega
      have hdhi : d ≤ l + 1 := by omega
      have hpart0 := hz hd0 hdhi
      have hc := congrArg (fun q => q.coeff m) hpart0
      rw [coeff_splitDegreePart, mvCoeff_zero, ite_eq_left (by omega)] at hc
      exact hc
  by_cases hleft : (r : ℤ) + 1 ≤ d₁
  · -- Every term has U-degree ≤ r + 1 ≤ d₁; strictly < d₁ gives 0, = d₁ gives 0 via hzero₁.
    have hpart0 : partialZero L K p' = 0 := by
      rw [hpart_formula p' hp'_mul hp'_hom]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hp'_coeff]
      have hdi := hdeg_ins i hi
      by_cases heq : ((monoOfFinset (insert i L)).filter (· ∈ U)).degree = d₁.toNat ∧ 0 ≤ d₁
      · split_ifs
        · rw [hzero_at d₁ _ hzero₁ (by omega), map_zero, zero_mul]
        · simp
      · split_ifs with hband
        · exfalso
          apply heq
          split_ifs at hdi <;> omega
        · simp
    rw [hpart0, map_zero]
  · by_cases hright : d₂ ≤ (r : ℤ)
    · -- Every term has U-degree ≥ r ≥ d₂; strictly > d₂ gives 0, = d₂ gives 0 via hzero₂.
      have hpart0 : partialZero L K p' = 0 := by
        rw [hpart_formula p' hp'_mul hp'_hom]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [hp'_coeff]
        have hdi := hdeg_ins i hi
        by_cases heq : ((monoOfFinset (insert i L)).filter (· ∈ U)).degree = d₂.toNat ∧ 0 ≤ d₂
        · split_ifs
          · rw [hzero_at d₂ _ hzero₂ (by omega), map_zero, zero_mul]
          · simp
        · split_ifs with hband
          · exfalso
            apply heq
            split_ifs at hdi <;> omega
          · simp
      rw [hpart0, map_zero]
    · -- Both `r` and `r + 1` lie in `[d₁, d₂]`, so `partialZero L K p' = partialZero L K p`!
      have heq_part : partialZero L K p' = partialZero L K p := by
        rw [hpart_formula p' hp'_mul hp'_hom, hpart_formula p hp_mul hp_hom]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hp'_coeff]
        have hdi := hdeg_ins i hi
        rw [ite_eq_left]
        split_ifs at hdi <;> omega
      rw [heq_part]
      exact hp_test.2 K L hKL hK hL

/-- **Proposition `claim:ROABP:dselect` (Ingredient 4)**:
for any nonzero multilinear homogeneous degree-`(l + 1)` polynomial `p`, variable order `σ`, and
target position `d ∈ {-1, …, l}`, there exists a prefix cut `s : Fin (n + 1)` such that
block `d` is zero (`C_{-1} = 0` by convention) and block `d + 1` is nonzero. -/
theorem roabp_exists_zero_to_nonzero {l : ℕ} {p : MvPolynomial (Fin n) F} (hp_ne : p ≠ 0)
    (hp_mul : IsMultilinear p) (hp_hom : p.IsHomogeneous (l + 1)) (σ : Equiv.Perm (Fin n))
    {d : ℤ} (hd_lo : -1 ≤ d) (hd_hi : d ≤ l) :
    ∃ s : Fin (n + 1),
      (0 ≤ d → splitDegreePart (prefixVarSet σ s) d.toNat p = 0) ∧
      splitDegreePart (prefixVarSet σ s) (d + 1).toNat p ≠ 0 := by
  classical
  by_cases hd_neg : d = -1
  · subst hd_neg
    refine ⟨0, fun h => by omega, ?_⟩
    have hU0 : prefixVarSet σ 0 = ∅ := prefixVarSet_zero σ
    have hpart : splitDegreePart (prefixVarSet σ 0) 0 p = p := by
      ext m
      rw [coeff_splitDegreePart, hU0]
      have h0 : (m.filter (· ∈ (∅ : Finset (Fin n)))).degree = 0 := by
        have hf : m.filter (· ∈ (∅ : Finset (Fin n))) = 0 := by ext i; simp
        rw [hf, map_zero Finsupp.degree]
      rw [ite_eq_left h0]
    simpa only [Fin.val_zero, neg_add_cancel, Int.toNat_zero, hpart] using hp_ne
  · let d' : ℕ := (d + 1).toNat
    have hd'_pos : 1 ≤ d' := by omega
    have hd'_le : d' ≤ l + 1 := by omega
    have hd_eq : d.toNat = d' - 1 := by omega
    -- Let `S` be the set of cuts `s : Fin (n + 1)` where some monomial in `p.support` has
    -- `U_s`-degree strictly less than `d'`.
    let S : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun s => ∃ m ∈ p.support, (m.filter (· ∈ prefixVarSet σ s)).degree < d'
    have h0_mem : (0 : Fin (n + 1)) ∈ S := by
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hp_ne
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, m, hm, ?_⟩
      have hf : m.filter (· ∈ prefixVarSet σ (0 : Fin (n + 1))) = 0 := by ext i; simp
      rw [hf, map_zero Finsupp.degree]; omega
    have hn_not : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ∉ S := by
      intro hmem
      obtain ⟨m, hm, hlt⟩ := (Finset.mem_filter.mp hmem).2
      have hf : m.filter (· ∈ prefixVarSet σ n) = m := by ext i; simp
      have hdegm : m.degree = l + 1 := by
        rw [finsupp_degree_eq_weight]; exact hp_hom (MvPolynomial.mem_support_iff.mp hm)
      rw [hf, hdegm] at hlt
      omega
    let sMax : Fin (n + 1) := S.max' ⟨0, h0_mem⟩
    have hsMax_mem : sMax ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
    have hsMax_lt : sMax.1 < n := by
      have hne : sMax ≠ ⟨n, Nat.lt_succ_self n⟩ := fun h => hn_not (h ▸ hsMax_mem)
      have hle : sMax.1 ≤ n := Nat.le_of_lt_succ sMax.2
      exact lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
    let sStar : Fin (n + 1) := ⟨sMax.1 + 1, by omega⟩
    have hsStar_not : sStar ∉ S := by
      intro hmem
      have hle := Finset.le_max' S sStar hmem
      change sMax.1 + 1 ≤ sMax.1 at hle
      omega
    have hall_ge : ∀ m ∈ p.support, d' ≤ (m.filter (· ∈ prefixVarSet σ sStar)).degree := by
      intro m hm
      by_contra hlt
      exact hsStar_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, m, hm, by omega⟩)
    refine ⟨sStar, fun _ => ?_, ?_⟩
    · ext m
      rw [coeff_splitDegreePart, mvCoeff_zero, hd_eq]
      split_ifs with hdeg
      · by_contra hne
        have hge := hall_ge m (MvPolynomial.mem_support_iff.mpr hne)
        omega
      · rfl
    · obtain ⟨m, hm, hlt⟩ := (Finset.mem_filter.mp hsMax_mem).2
      have hge := hall_ge m hm
      -- Show `(m.filter (· ∈ U_{sStar})).degree ≤ (m.filter (· ∈ U_{sMax})).degree + 1`.
      have hUsucc : prefixVarSet σ sStar =
          insert (σ ⟨sMax.1, hsMax_lt⟩) (prefixVarSet σ sMax) := by
        ext i
        simp only [mem_prefixVarSet, sStar, Finset.mem_insert]
        constructor
        · intro h
          by_cases heq : (σ.symm i : ℕ) = sMax.1
          · exact Or.inl (by rw [← σ.apply_symm_apply i]; exact congrArg σ (Fin.ext heq))
          · exact Or.inr (by omega)
        · rintro (rfl | h)
          · simp
          · omega
      have hstep_le : (m.filter (· ∈ prefixVarSet σ sStar)).degree ≤
          (m.filter (· ∈ prefixVarSet σ sMax)).degree + 1 := by
        let x := σ ⟨sMax.1, hsMax_lt⟩
        have hx_not : x ∉ prefixVarSet σ sMax := by simp [x]
        have hfilt_eq : m.filter (· ∈ prefixVarSet σ sStar) =
            m.filter (· ∈ prefixVarSet σ sMax) + Finsupp.single x (m x) := by
          ext i
          simp only [Finsupp.add_apply, Finsupp.filter_apply, hUsucc, Finset.mem_insert]
          by_cases hix : i = x
          · subst hix; simp [x, hx_not]
          · simp [hix, show i ≠ σ ⟨sMax.1, hsMax_lt⟩ from hix]
        rw [hfilt_eq, finsupp_degree_add, Finsupp.degree_single]
        have hmx : m x ≤ 1 := isMultilinear_iff_support.mp hp_mul m hm x
        omega
      have hdeg_eq : (m.filter (· ∈ prefixVarSet σ sStar)).degree = d' := by omega
      intro h0
      have hc := congrArg (fun q => q.coeff m) h0
      rw [coeff_splitDegreePart, ite_eq_left hdeg_eq, mvCoeff_zero] at hc
      exact MvPolynomial.mem_support_iff.mp hm hc

/-- Helper: partial derivative `pderiv i* p` has coefficient matrix rank at most that of `p`. -/
private theorem coeffMatrixRank_pderiv_le (U : Finset (Fin n)) (iStar : Fin n)
    {p : MvPolynomial (Fin n) F} (hp_mul : IsMultilinear p) :
    coeffMatrixRank U (MvPolynomial.pderiv iStar p) ≤ coeffMatrixRank U p := by
  have := coeffRowSpace_finite U p
  by_cases hiU : iStar ∈ U
  · refine Submodule.finrank_mono ?_
    rw [coeffRowSpace_le_iff]
    intro mU
    by_cases hmU_i : mU iStar = 0
    · have heq : coeffRow U (MvPolynomial.pderiv iStar p) mU =
          coeffRow U p (mU + Finsupp.single iStar 1) := by
        ext mV
        rw [coeff_coeffRow, coeff_coeffRow]
        by_cases hcond : (∀ i ∈ mU.support, i ∈ U) ∧ (∀ i ∈ mV.support, i ∉ U)
        · have hcond' : (∀ i ∈ (mU + Finsupp.single iStar 1).support, i ∈ U) ∧
              (∀ i ∈ mV.support, i ∉ U) := by
            refine ⟨fun i hi => ?_, hcond.2⟩
            by_cases his : i = iStar
            · exact his ▸ hiU
            · apply hcond.1
              rw [Finsupp.mem_support_iff, Finsupp.add_apply,
                Finsupp.single_eq_of_ne his, add_zero] at hi
              exact Finsupp.mem_support_iff.mpr hi
          rw [ite_eq_left hcond, ite_eq_left hcond', MvPolynomial.coeff_pderiv]
          have hmV_i : mV iStar = 0 := by
            by_contra h; exact hcond.2 iStar (Finsupp.mem_support_iff.mpr h) hiU
          have hadd_i : (mU + mV) iStar = 0 := by simp [hmU_i, hmV_i]
          rw [hadd_i, Nat.cast_zero, zero_add, mul_one]
          congr 1; abel
        · rw [ite_eq_right hcond, ite_eq_right]
          intro hcond'
          apply hcond
          refine ⟨fun i hi => hcond'.1 i ?_, hcond'.2⟩
          rw [Finsupp.mem_support_iff, Finsupp.add_apply]
          have := Finsupp.mem_support_iff.mp hi; omega
      rw [heq]
      exact Submodule.subset_span ⟨mU + Finsupp.single iStar 1, rfl⟩
    · have h0 : coeffRow U (MvPolynomial.pderiv iStar p) mU = 0 := by
        ext mV
        rw [coeff_coeffRow, mvCoeff_zero]
        split_ifs with hcond
        · rw [MvPolynomial.coeff_pderiv]
          by_contra hne
          have hsupp : mU + mV + Finsupp.single iStar 1 ∈ p.support :=
            MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
          have hle := isMultilinear_iff_support.mp hp_mul _ hsupp iStar
          rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same] at hle
          omega
        · rfl
      rw [h0]; exact Submodule.zero_mem _
  · rw [← coeffMatrixRank_compl U, ← coeffMatrixRank_compl U]
    have hiUc : iStar ∈ Uᶜ := Finset.mem_compl.mpr hiU
    have := coeffRowSpace_finite Uᶜ p
    refine Submodule.finrank_mono ?_
    rw [coeffRowSpace_le_iff]
    intro mV
    by_cases hmV_i : mV iStar = 0
    · have heq : coeffRow Uᶜ (MvPolynomial.pderiv iStar p) mV =
          coeffRow Uᶜ p (mV + Finsupp.single iStar 1) := by
        ext mU
        rw [coeff_coeffRow, coeff_coeffRow]
        by_cases hcond : (∀ i ∈ mV.support, i ∈ Uᶜ) ∧ (∀ i ∈ mU.support, i ∉ Uᶜ)
        · have hcond' : (∀ i ∈ (mV + Finsupp.single iStar 1).support, i ∈ Uᶜ) ∧
              (∀ i ∈ mU.support, i ∉ Uᶜ) := by
            refine ⟨fun i hi => ?_, hcond.2⟩
            by_cases his : i = iStar
            · exact his ▸ hiUc
            · apply hcond.1
              rw [Finsupp.mem_support_iff, Finsupp.add_apply,
                Finsupp.single_eq_of_ne his, add_zero] at hi
              exact Finsupp.mem_support_iff.mpr hi
          rw [ite_eq_left hcond, ite_eq_left hcond', MvPolynomial.coeff_pderiv]
          have hmU_i : mU iStar = 0 := by
            by_contra h; exact hcond.2 iStar (Finsupp.mem_support_iff.mpr h) hiUc
          have hadd_i : (mV + mU) iStar = 0 := by simp [hmV_i, hmU_i]
          rw [hadd_i, Nat.cast_zero, zero_add, mul_one]
          congr 1; abel
        · rw [ite_eq_right hcond, ite_eq_right]
          intro hcond'
          apply hcond
          refine ⟨fun i hi => hcond'.1 i ?_, hcond'.2⟩
          rw [Finsupp.mem_support_iff, Finsupp.add_apply]
          have := Finsupp.mem_support_iff.mp hi; omega
      rw [heq]
      exact Submodule.subset_span ⟨mV + Finsupp.single iStar 1, rfl⟩
    · have h0 : coeffRow Uᶜ (MvPolynomial.pderiv iStar p) mV = 0 := by
        ext mU
        rw [coeff_coeffRow, mvCoeff_zero]
        split_ifs with hcond
        · rw [MvPolynomial.coeff_pderiv]
          by_contra hne
          have hsupp : mV + mU + Finsupp.single iStar 1 ∈ p.support :=
            MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
          have hle := isMultilinear_iff_support.mp hp_mul _ hsupp iStar
          rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same] at hle
          omega
        · rfl
      rw [h0]; exact Submodule.zero_mem _

/-- Helper for `claim.existence`: if no variable `i* ∈ V'` strictly drops the rank of `C_{U, V}(p)`,
then `|V'| < |U'|` (using total regularity of Cauchy matrices from `CslibFrontier`). -/
private theorem card_V'_lt_card_U'_of_no_rank_drop {a : Fin n → F} (ha : Function.Injective a)
    {l : ℕ} {p : MvPolynomial (Fin n) F}
    (hp_ideal : p ∈ rfeSymbolicIdeal a (l - 1) l) (hp_ne : p ≠ 0)
    (hp_mul : IsMultilinear p) (hp_hom : p.IsHomogeneous (l + 1))
    (U : Finset (Fin n))
    (hminU : ∀ m ∈ p.support, 1 ≤ (m.filter (· ∈ U)).degree)
    (hno_drop : ∀ iStar ∈ Uᶜ.filter (fun i => i ∈ p.vars),
      coeffMatrixRank U (MvPolynomial.pderiv iStar p) = coeffMatrixRank U p) :
    (Uᶜ.filter (fun i => i ∈ p.vars)).card < (U.filter (fun i => i ∈ p.vars)).card := by
  classical
  let U' : Finset (Fin n) := U.filter (fun i => i ∈ p.vars)
  let V' : Finset (Fin n) := Uᶜ.filter (fun i => i ∈ p.vars)
  -- Pick minimal `d` such that `splitDegreePart U d p ≠ 0`.
  let Dset : Finset ℕ := (Finset.range (l + 2)).filter fun d => splitDegreePart U d p ≠ 0
  have hDne : Dset.Nonempty := by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hp_ne
    let d0 := (m.filter (· ∈ U)).degree
    have hdegm : m.degree = l + 1 := by
      rw [finsupp_degree_eq_weight]; exact hp_hom (MvPolynomial.mem_support_iff.mp hm)
    have hd0_le : d0 ≤ l + 1 := by
      calc d0 ≤ m.degree := by
            dsimp only [d0]
            rw [Finsupp.degree_apply, Finsupp.degree_apply]
            calc ∑ i ∈ (m.filter (· ∈ U)).support, (m.filter (· ∈ U)) i
                ≤ ∑ i ∈ m.support, (m.filter (· ∈ U)) i :=
                  Finset.sum_le_sum_of_subset
                    (by rw [Finsupp.support_filter]; exact Finset.filter_subset _ _)
              _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ => by
                  rw [Finsupp.filter_apply]; split_ifs <;> omega
        _ = l + 1 := hdegm
    refine ⟨d0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun h0 => ?_⟩⟩
    have hc := congrArg (fun q => q.coeff m) h0
    rw [coeff_splitDegreePart, ite_eq_left rfl, mvCoeff_zero] at hc
    exact MvPolynomial.mem_support_iff.mp hm hc
  let d : ℕ := Dset.min' hDne
  have hd_mem : d ∈ Dset := Finset.min'_mem Dset hDne
  have hCd_ne : splitDegreePart U d p ≠ 0 := (Finset.mem_filter.mp hd_mem).2
  -- Pick a monomial `m0` in `splitDegreePart U d p` to get `I* ⊆ U` (`|I*| = d - 1`),
  -- `i0 ∈ U' \ I*`, and `J0 ⊆ Uᶜ` (`|J0| = l + 1 - d`).
  obtain ⟨m0, hm0⟩ := MvPolynomial.support_nonempty.mpr hCd_ne
  rw [MvPolynomial.mem_support_iff, coeff_splitDegreePart] at hm0
  split_ifs at hm0 with hm0_deg
  · have hm0_supp : m0 ∈ p.support := MvPolynomial.mem_support_iff.mpr hm0
    have hd_pos : 1 ≤ d := hm0_deg ▸ hminU m0 hm0_supp
    have hm0_eq : m0 = monoOfFinset m0.support :=
      monoOfFinset_eq_of_isMultilinear hp_mul hm0_supp
    have hm0_U_card : (m0.support ∩ U).card = d := by
      have h1 : (m0.filter (· ∈ U)).degree = (m0.support ∩ U).card := by
        conv_lhs => rw [hm0_eq]
        rw [monoOfFinset_filter, monoOfFinset_degree]
      omega
    have hm0_U_ne : (m0.support ∩ U).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i0, hi0⟩ := hm0_U_ne
    let IStar : Finset (Fin n) := (m0.support ∩ U).erase i0
    let J0 : Finset (Fin n) := m0.support ∩ Uᶜ
    have hIStar_sub : IStar ⊆ U := (Finset.erase_subset _ _).trans Finset.inter_subset_right
    have hJ0_sub : J0 ⊆ Uᶜ := Finset.inter_subset_right
    have hIStar_card : IStar.card = d - 1 := by
      rw [Finset.card_erase_of_mem hi0, hm0_U_card]
    have hJ0_card : J0.card = l + 1 - d := by
      have htot : m0.support.card = l + 1 := by
        have h1 : m0.degree = l + 1 := by
          rw [finsupp_degree_eq_weight]; exact hp_hom hm0
        rw [hm0_eq, monoOfFinset_degree] at h1
        exact h1
      have hpart : (m0.support ∩ U).card + (m0.support ∩ Uᶜ).card = m0.support.card := by
        rw [← Finset.card_union_of_disjoint (disjoint_compl_right.mono
          Finset.inter_subset_right Finset.inter_subset_right)]
        congr 1
        ext x; by_cases hx : x ∈ U <;> simp
      change (m0.support ∩ Uᶜ).card = l + 1 - d
      omega
    have hi0_mem : i0 ∈ U' \ IStar := by
      rw [Finset.mem_sdiff, Finset.mem_filter]
      refine ⟨⟨(Finset.mem_inter.mp hi0).2, ?_⟩, Finset.notMem_erase i0 _⟩
      exact (MvPolynomial.mem_vars_iff_mem_support i0).mpr
        ⟨m0, hm0_supp, (Finset.mem_inter.mp hi0).1⟩
    have hm0_decomp : insert i0 (IStar ∪ J0) = m0.support := by
      ext x
      simp only [IStar, J0, Finset.mem_insert, Finset.mem_union, Finset.mem_erase, Finset.mem_inter,
        Finset.mem_compl]
      constructor
      · rintro (rfl | ⟨_, hx, _⟩ | ⟨hx, _⟩)
        · exact (Finset.mem_inter.mp hi0).1
        · exact hx
        · exact hx
      · intro hx
        by_cases hxi : x = i0
        · exact Or.inl hxi
        · by_cases hxU : x ∈ U
          · exact Or.inr (Or.inl ⟨hxi, hx, hxU⟩)
          · exact Or.inr (Or.inr ⟨hx, hxU⟩)
    -- For every `iStar ∈ V'`, define the linear functional
    -- `φ iStar q := ∑ i ∈ U' \ IStar, q.coeff (monoOfFinset (insert i IStar)) / (a i - a iStar)`.
    have hφ_zero_J0 : ∀ iStar ∈ V',
        ∑ i ∈ U' \ IStar,
          p.coeff (monoOfFinset (insert i (IStar ∪ J0))) / (a i - a iStar) = 0 := by
      intro iStar hiStar
      have hiStar_Uc : iStar ∈ Uᶜ := (Finset.mem_filter.mp hiStar).1
      let φ : MvPolynomial (Fin n) F →ₗ[F] F :=
        { toFun := fun q =>
            ∑ i ∈ U' \ IStar, q.coeff (monoOfFinset (insert i IStar)) / (a i - a iStar)
          map_add' := fun q₁ q₂ => by
            simp only [mvCoeff_add, add_div, Finset.sum_add_distrib]
          map_smul' := fun c q => by
            simp only [MvPolynomial.coeff_smul, smul_eq_mul, RingHom.id_apply, mul_div_assoc,
              Finset.mul_sum] }
      -- Show `coeffRowSpace Uᶜ (pderiv iStar p) = coeffRowSpace Uᶜ p`!
      have hsub_space : coeffRowSpace Uᶜ (MvPolynomial.pderiv iStar p) ≤ coeffRowSpace Uᶜ p := by
        rw [coeffRowSpace_le_iff]
        intro mV
        by_cases hmVi : mV iStar = 0
        · have heq : coeffRow Uᶜ (MvPolynomial.pderiv iStar p) mV =
              coeffRow Uᶜ p (mV + Finsupp.single iStar 1) := by
            ext mU
            rw [coeff_coeffRow, coeff_coeffRow]
            by_cases hcond : (∀ i ∈ mV.support, i ∈ Uᶜ) ∧ (∀ i ∈ mU.support, i ∉ Uᶜ)
            · have hcond' : (∀ i ∈ (mV + Finsupp.single iStar 1).support, i ∈ Uᶜ) ∧
                  (∀ i ∈ mU.support, i ∉ Uᶜ) := by
                refine ⟨fun i hi => ?_, hcond.2⟩
                by_cases his : i = iStar
                · exact his ▸ hiStar_Uc
                · apply hcond.1
                  rw [Finsupp.mem_support_iff, Finsupp.add_apply,
                    Finsupp.single_eq_of_ne his, add_zero] at hi
                  exact Finsupp.mem_support_iff.mpr hi
              rw [ite_eq_left hcond, ite_eq_left hcond', MvPolynomial.coeff_pderiv]
              have hmUi : mU iStar = 0 := by
                by_contra h; exact hcond.2 iStar (Finsupp.mem_support_iff.mpr h) hiStar_Uc
              have hadd_i : (mV + mU) iStar = 0 := by simp [hmVi, hmUi]
              rw [hadd_i, Nat.cast_zero, zero_add, mul_one]
              congr 1; abel
            · rw [ite_eq_right hcond, ite_eq_right]
              intro hcond'; apply hcond
              refine ⟨fun i hi => hcond'.1 i ?_, hcond'.2⟩
              rw [Finsupp.mem_support_iff, Finsupp.add_apply]
              have := Finsupp.mem_support_iff.mp hi; omega
          rw [heq]; exact Submodule.subset_span ⟨mV + Finsupp.single iStar 1, rfl⟩
        · have h0 : coeffRow Uᶜ (MvPolynomial.pderiv iStar p) mV = 0 := by
            ext mU; rw [coeff_coeffRow, mvCoeff_zero]
            split_ifs with hcond
            · rw [MvPolynomial.coeff_pderiv]; by_contra hne
              have hle := isMultilinear_iff_support.mp hp_mul _
                (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)) iStar
              rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
            · rfl
          rw [h0]; exact Submodule.zero_mem _
      have := coeffRowSpace_finite Uᶜ p
      have heq_rank : Module.finrank F (coeffRowSpace Uᶜ (MvPolynomial.pderiv iStar p)) =
          Module.finrank F (coeffRowSpace Uᶜ p) := by
        change coeffMatrixRank Uᶜ (MvPolynomial.pderiv iStar p) = coeffMatrixRank Uᶜ p
        rw [coeffMatrixRank_compl, coeffMatrixRank_compl]
        exact hno_drop iStar hiStar
      have heq_space : coeffRowSpace Uᶜ (MvPolynomial.pderiv iStar p) = coeffRowSpace Uᶜ p :=
        Submodule.eq_of_le_of_finrank_eq hsub_space heq_rank
      -- Show `φ` vanishes on every generator `coeffRow Uᶜ (pderiv iStar p) mV`!
      have hφ_van : coeffRowSpace Uᶜ (MvPolynomial.pderiv iStar p) ≤ LinearMap.ker φ := by
        rw [coeffRowSpace_le_iff]
        intro mV
        rw [LinearMap.mem_ker]
        -- Look at `mV' = mV + single iStar 1` (so `iStar ∈ mV'.support`).
        by_cases hvalid : (∀ i ∈ mV.support, i ∈ Uᶜ) ∧ mV iStar = 0 ∧
            (∀ i, mV i ≤ 1) ∧ mV.degree + 1 = l + 1 - d
        · let J : Finset (Fin n) := insert iStar mV.support
          have hiStar_not_mV : iStar ∉ mV.support := Finsupp.notMem_support_iff.mpr hvalid.2.1
          have hJ_sub : J ⊆ Uᶜ := Finset.insert_subset hiStar_Uc hvalid.1
          have hJ_card : J.card = l + 1 - d := by
            rw [Finset.card_insert_of_notMem hiStar_not_mV]
            have hmV_eq : mV = monoOfFinset mV.support := by
              ext i; simp only [monoOfFinset_apply, Finsupp.mem_support_iff]
              have := hvalid.2.2.1 i
              by_cases h : mV i = 0
              · simp [h]
              · rw [ite_eq_left h]; omega
            have hmV_deg : mV.degree = mV.support.card := by
              conv_lhs => rw [hmV_eq]; exact monoOfFinset_degree _
            omega
          have hcard_IJ : IStar.card + J.card = l := by omega
          have heqn := roabp_coef_eqns ha hp_ideal hp_mul hp_hom U hIStar_sub hJ_sub hcard_IJ
            (Finset.mem_union_right IStar (Finset.mem_insert_self iStar _))
          -- The second sum in `heqn` is `0` because `C_{d-1} = 0` (by minimality of `d`)!
          have hsum2_zero :
              ∑ i ∈ Uᶜ \ J,
                p.coeff (monoOfFinset (insert i (IStar ∪ J))) / (a i - a iStar) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hi_notU : i ∉ U := Finset.mem_compl.mp (Finset.mem_sdiff.mp hi).1
            have hc0 : p.coeff (monoOfFinset (insert i (IStar ∪ J))) = 0 := by
              by_contra hne
              have hd_lt : d - 1 < d := by omega
              have hpart0 : splitDegreePart U (d - 1) p = 0 := by
                by_contra hpart_ne
                have hmem_D : d - 1 ∈ Dset :=
                  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpart_ne⟩
                have hle := Finset.min'_le Dset (d - 1) hmem_D
                omega
              have hUdeg :
                  ((monoOfFinset (insert i (IStar ∪ J))).filter (· ∈ U)).degree = d - 1 := by
                rw [monoOfFinset_filter, monoOfFinset_degree]
                have hint : insert i (IStar ∪ J) ∩ U = IStar := by
                  ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
                  constructor
                  · rintro ⟨rfl | hxI | hxJ, hxU⟩
                    · exact absurd hxU hi_notU
                    · exact hxI
                    · exact absurd hxU (Finset.mem_compl.mp (hJ_sub hxJ))
                  · intro hxI; exact ⟨Or.inr (Or.inl hxI), hIStar_sub hxI⟩
                rw [hint, hIStar_card]
              have hc := congrArg (fun q => q.coeff (monoOfFinset (insert i (IStar ∪ J)))) hpart0
              rw [coeff_splitDegreePart, ite_eq_left hUdeg, mvCoeff_zero] at hc
              exact hne hc
            rw [hc0, zero_div]
          rw [hsum2_zero, add_zero] at heqn
          -- Restrict first sum from `U \ IStar` to `U' \ IStar`, and match with `φ`!
          have hsum_restrict :
              (∑ i ∈ U' \ IStar,
                (coeffRow Uᶜ (MvPolynomial.pderiv iStar p) mV).coeff
                  (monoOfFinset (insert i IStar)) / (a i - a iStar)) =
              ∑ i ∈ U \ IStar, p.coeff (monoOfFinset (insert i (IStar ∪ J))) / (a i - a iStar) := by
            symm
            rw [← Finset.sum_subset
              (Finset.sdiff_subset_sdiff (Finset.filter_subset (fun i => i ∈ p.vars) U) Subset.rfl)]
            · refine Finset.sum_congr rfl fun i hi => ?_
              congr 1
              have hiU : i ∈ U := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1
              have hcond : (∀ x ∈ mV.support, x ∈ Uᶜ) ∧
                  (∀ x ∈ (monoOfFinset (insert i IStar)).support, x ∉ Uᶜ) := by
                refine ⟨hvalid.1, fun x hx => ?_⟩
                rw [monoOfFinset_support, Finset.mem_insert] at hx
                simp only [Finset.mem_compl, not_not]
                rcases hx with rfl | hxI
                · exact hiU
                · exact hIStar_sub hxI
              rw [coeff_coeffRow, ite_eq_left hcond, MvPolynomial.coeff_pderiv]
              have hzero_i : (mV + monoOfFinset (insert i IStar)) iStar = 0 := by
                rw [Finsupp.add_apply, hvalid.2.1, zero_add, monoOfFinset_apply, ite_eq_right]
                intro hmem
                rcases Finset.mem_insert.mp hmem with rfl | hI
                · exact (Finset.mem_compl.mp hiStar_Uc) hiU
                · exact (Finset.mem_compl.mp hiStar_Uc) (hIStar_sub hI)
              rw [hzero_i, Nat.cast_zero, zero_add, mul_one]
              congr 1
              have hmV_eq : mV = monoOfFinset mV.support := by
                ext x; simp only [monoOfFinset_apply, Finsupp.mem_support_iff]
                have := hvalid.2.2.1 x
                by_cases h : mV x = 0
                · simp [h]
                · rw [ite_eq_left h]; omega
              have hJ_eq : monoOfFinset J = mV + Finsupp.single iStar 1 := by
                rw [monoOfFinset, Finset.sum_insert hiStar_not_mV, add_comm]
                exact congrArg (· + Finsupp.single iStar 1) hmV_eq.symm
              have hdisj : Disjoint (insert i IStar) J :=
                disjoint_compl_right.mono (Finset.insert_subset hiU hIStar_sub) hJ_sub
              have hset : insert i (IStar ∪ J) = insert i IStar ∪ J := by ext x; simp
              rw [hset, monoOfFinset_union_of_disjoint hdisj, hJ_eq]
              abel
            · intro i hi hi'
              have hi_not_vars : i ∉ p.vars := by
                intro hvar
                apply hi'
                rw [Finset.mem_sdiff] at hi ⊢
                exact ⟨Finset.mem_filter.mpr ⟨hi.1, hvar⟩, hi.2⟩
              have hc0 : p.coeff (monoOfFinset (insert i (IStar ∪ J))) = 0 := by
                by_contra hne
                exact hi_not_vars ((MvPolynomial.mem_vars_iff_mem_support i).mpr
                  ⟨monoOfFinset (insert i (IStar ∪ J)), MvPolynomial.mem_support_iff.mpr hne,
                    by rw [monoOfFinset_support]; exact Finset.mem_insert_self i _⟩)
              rw [hc0, zero_div]
          exact hsum_restrict.trans heqn
        · -- Every term in `φ (coeffRow Uᶜ (pderiv iStar p) mV)` is `0`!
          refine Finset.sum_eq_zero fun i hi => ?_
          suffices hc0 : (coeffRow Uᶜ (MvPolynomial.pderiv iStar p) mV).coeff
              (monoOfFinset (insert i IStar)) = 0 by rw [hc0, zero_div]
          rw [coeff_coeffRow]
          split_ifs with hcond
          · rw [MvPolynomial.coeff_pderiv]
            by_contra hne
            have hsupp :
                mV + monoOfFinset (insert i IStar) + Finsupp.single iStar 1 ∈ p.support :=
              MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
            have hm_mul := isMultilinear_iff_support.mp hp_mul _ hsupp
            have hm_deg :
                (mV + monoOfFinset (insert i IStar) + Finsupp.single iStar 1).degree = l + 1 := by
              rw [finsupp_degree_eq_weight]; exact hp_hom (left_ne_zero_of_mul hne)
            apply hvalid
            refine ⟨hcond.1, ?_, ?_, ?_⟩
            · have := hm_mul iStar
              rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same] at this; omega
            · intro x; have := hm_mul x
              rw [Finsupp.add_apply, Finsupp.add_apply] at this; omega
            · have hi_not_I : i ∉ IStar := (Finset.mem_sdiff.mp hi).2
              rw [finsupp_degree_add, finsupp_degree_add, monoOfFinset_degree,
                Finset.card_insert_of_notMem hi_not_I, hIStar_card,
                Finsupp.degree_single] at hm_deg
              omega
          · rfl
      -- Since `coeffRow Uᶜ p (monoOfFinset J0)` lies in `coeffRowSpace Uᶜ (pderiv iStar p)`,
      -- `φ (coeffRow Uᶜ p (monoOfFinset J0)) = 0`.
      have hmem_J0 : coeffRow Uᶜ p (monoOfFinset J0) ∈ LinearMap.ker φ :=
        hφ_van (heq_space.symm ▸ Submodule.subset_span ⟨monoOfFinset J0, rfl⟩)
      rw [LinearMap.mem_ker] at hmem_J0
      rw [← hmem_J0]
      refine Finset.sum_congr rfl fun i hi => ?_
      congr 1
      have hiU : i ∈ U := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1
      have hcond : (∀ x ∈ (monoOfFinset J0).support, x ∈ Uᶜ) ∧
          (∀ x ∈ (monoOfFinset (insert i IStar)).support, x ∉ Uᶜ) := by
        refine ⟨fun x hx => hJ0_sub (monoOfFinset_support J0 ▸ hx), fun x hx => ?_⟩
        rw [monoOfFinset_support, Finset.mem_insert] at hx
        simp only [Finset.mem_compl, not_not]
        rcases hx with rfl | hxI
        · exact hiU
        · exact hIStar_sub hxI
      rw [coeff_coeffRow, ite_eq_left hcond]
      congr 1
      have hdisj : Disjoint (insert i IStar) J0 :=
        disjoint_compl_right.mono (Finset.insert_subset hiU hIStar_sub) hJ0_sub
      have hset : insert i (IStar ∪ J0) = insert i IStar ∪ J0 := by ext x; simp
      rw [hset, monoOfFinset_union_of_disjoint hdisj, add_comm]
    -- Now apply `Matrix.isTotallyRegular_cauchy` + `eq_zero_of_mulVec_eq_zero`!
    let A : Matrix ↥V' ↥(U' \ IStar) F :=
      Matrix.cauchy (fun x : ↥V' => a x.1) (fun y : ↥(U' \ IStar) => a y.1)
    have hA_reg : A.IsTotallyRegular :=
      Matrix.isTotallyRegular_cauchy
        (ha.comp Subtype.val_injective)
        (ha.comp Subtype.val_injective)
        fun x y heq => by
          have hxy : x.1 = y.1 := ha heq
          have hxUc : x.1 ∈ Uᶜ := (Finset.mem_filter.mp x.2).1
          have hyU : y.1 ∈ U := (Finset.mem_filter.mp (Finset.mem_sdiff.mp y.2).1).1
          exact (Finset.mem_compl.mp hxUc) (hxy ▸ hyU)
    let v : ↥(U' \ IStar) → F := fun y => p.coeff (monoOfFinset (insert y.1 (IStar ∪ J0)))
    have hv_ne : v ≠ 0 := by
      intro h0
      have hv0 := congrFun h0 ⟨i0, hi0_mem⟩
      simp only [v, Pi.zero_apply, hm0_decomp, ← hm0_eq] at hv0
      exact hm0 hv0
    have hAv : ∀ x ∈ (Finset.univ : Finset ↥V'), (A *ᵥ v) x = 0 := fun x _ => by
      simp only [Matrix.mulVec, dotProduct, A, Matrix.cauchy_apply, v]
      have hneg :
          (∑ y : ↥(U' \ IStar), (a x.1 - a y.1)⁻¹ *
              p.coeff (monoOfFinset (insert y.1 (IStar ∪ J0)))) =
            -(∑ y ∈ U' \ IStar,
              p.coeff (monoOfFinset (insert y (IStar ∪ J0))) / (a y - a x.1)) := by
        rw [Finset.sum_coe_sort (U' \ IStar)
            (fun y => (a x.1 - a y)⁻¹ * p.coeff (monoOfFinset (insert y (IStar ∪ J0)))),
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hsub : a x.1 - a y = -(a y - a x.1) := by ring
        rw [hsub, inv_neg, div_eq_mul_inv]; ring
      rw [hneg, hφ_zero_J0 x.1 x.2, neg_zero]
    have hlt_sdiff : V'.card < (U' \ IStar).card := by
      by_contra hge
      have hcard_le :
          (Finset.univ : Finset ↥(U' \ IStar)).card ≤ (Finset.univ : Finset ↥V').card := by
        simpa using (Nat.le_of_not_lt hge)
      exact hv_ne
        (hA_reg.eq_zero_of_mulVec_eq_zero hcard_le (fun _ h => absurd (Finset.mem_univ _) h) hAv)
    exact lt_of_lt_of_le hlt_sdiff (Finset.card_le_card Finset.sdiff_subset)
  · exact absurd rfl hm0

/-- **Claim `claim.existence`**:
for any nonzero multilinear homogeneous degree-`(l + 1)` polynomial
`p ∈ rfeSymbolicIdeal a (l - 1) l` such that every monomial depends on at least `1` variable in `U`
and at least `1` in `Uᶜ`, there exists a variable `i*` with `pderiv i* p ≠ 0` and
`rank(C_{U, V}(pderiv i* p)) + 1 ≤ rank(C_{U, V}(p))`. -/
theorem roabp_exists_var_rank_drop {a : Fin n → F} (ha : Function.Injective a) {l : ℕ}
    {p : MvPolynomial (Fin n) F} (hp_ideal : p ∈ rfeSymbolicIdeal a (l - 1) l) (hp_ne : p ≠ 0)
    (hp_mul : IsMultilinear p) (hp_hom : p.IsHomogeneous (l + 1)) (U : Finset (Fin n))
    (hminU : ∀ m ∈ p.support, 1 ≤ (m.filter (· ∈ U)).degree)
    (hminV : ∀ m ∈ p.support, 1 ≤ (m.filter (· ∉ U)).degree) :
    ∃ iStar : Fin n, MvPolynomial.pderiv iStar p ≠ 0 ∧
      coeffMatrixRank U (MvPolynomial.pderiv iStar p) + 1 ≤ coeffMatrixRank U p := by
  classical
  let U' : Finset (Fin n) := U.filter (fun i => i ∈ p.vars)
  let V' : Finset (Fin n) := Uᶜ.filter (fun i => i ∈ p.vars)
  have hpderiv_ne_of_vars : ∀ i ∈ p.vars, MvPolynomial.pderiv i p ≠ 0 := fun i hi h0 => by
    obtain ⟨m, hm, him⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp hi
    have hmi1 : m i = 1 := by
      have h1 := isMultilinear_iff_support.mp hp_mul m hm i
      have h2 := Finsupp.mem_support_iff.mp him
      omega
    have hc := congrArg (fun q => q.coeff (m.erase i)) h0
    rw [MvPolynomial.coeff_pderiv, mvCoeff_zero] at hc
    have hadd : m.erase i + Finsupp.single i 1 = m := by
      ext j; by_cases hj : j = i
      · subst hj; simp [hmi1]
      · simp [Finsupp.erase_ne hj, Ne.symm hj]
    rw [hadd, Finsupp.erase_same, Nat.cast_zero, zero_add, mul_one] at hc
    exact MvPolynomial.mem_support_iff.mp hm hc
  by_contra hnone
  push Not at hnone
  have hnoV : ∀ iStar ∈ V',
      coeffMatrixRank U (MvPolynomial.pderiv iStar p) = coeffMatrixRank U p :=
    fun iStar hi =>
      le_antisymm (coeffMatrixRank_pderiv_le U iStar hp_mul)
        (Nat.le_of_lt_succ (hnone iStar (hpderiv_ne_of_vars iStar (Finset.mem_filter.mp hi).2)))
  have hnoU : ∀ iStar ∈ U',
      coeffMatrixRank Uᶜ (MvPolynomial.pderiv iStar p) = coeffMatrixRank Uᶜ p :=
    fun iStar hi => by
      rw [coeffMatrixRank_compl, coeffMatrixRank_compl]
      exact le_antisymm (coeffMatrixRank_pderiv_le U iStar hp_mul)
        (Nat.le_of_lt_succ (hnone iStar (hpderiv_ne_of_vars iStar (Finset.mem_filter.mp hi).2)))
  have hlt1 : V'.card < U'.card :=
    card_V'_lt_card_U'_of_no_rank_drop ha hp_ideal hp_ne hp_mul hp_hom U hminU hnoV
  have hminU_compl : ∀ m ∈ p.support, 1 ≤ (m.filter (· ∈ Uᶜ)).degree := fun m hm => by
    have heq : m.filter (· ∈ Uᶜ) = m.filter (· ∉ U) := by ext i; simp [Finsupp.filter_apply]
    rw [heq]; exact hminV m hm
  have hlt2 : U'.card < V'.card := by
    have h := card_V'_lt_card_U'_of_no_rank_drop ha hp_ideal hp_ne hp_mul hp_hom Uᶜ hminU_compl
      (fun iStar hi => by
        rw [Finset.mem_filter, compl_compl] at hi
        exact hnoU iStar (Finset.mem_filter.mpr hi))
    simpa [compl_compl, U', V'] using h
  omega


end ROABPHitting

end Papers.arxiv_2211_01062
