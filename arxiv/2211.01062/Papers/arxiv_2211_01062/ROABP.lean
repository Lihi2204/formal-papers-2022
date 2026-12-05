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

public import Papers.arxiv_2211_01062.EquivSV
public import Papers.arxiv_2211_01062.ROABPPrep
public import Papers.arxiv_2211_01062.ZSubDeriv

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hitting Sets for Constant-Width ROABPs via RFE and SV Generators

This module completes Section 7.2 (`s.constant-width-roabp.tex`) and Theorem 6 (`thm.roabp` in
`s.intro.tex`): `roabp_core_rank_bound`, `roabp_hardpart`, `rfe_hits_roabp`, `sv_hits_roabp`,
and `sv_hits_isROABP`.
-/

public section

open scoped Polynomial BigOperators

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

private theorem succAbove_injective {m : ℕ} (i : Fin (m + 1)) :
    Function.Injective i.succAbove :=
  fun _ _ h => i.succAboveEmb.injective h

/-- Helper: if `p ∈ rfeSymbolicIdeal a (l - 1) l` is multilinear homogeneous of degree `l + 1`
with `l ≥ 2`, then for every variable `i*`, `pderiv i* p ∈ rfeSymbolicIdeal a (l - 2) (l - 1)`. -/
private theorem pderiv_mem_rfeSymbolicIdeal_pred {a : Fin n → F} (ha : Function.Injective a)
    {l : ℕ} (hl : 2 ≤ l) {p : MvPolynomial (Fin n) F}
    (hp_ideal : p ∈ rfeSymbolicIdeal a (l - 1) l)
    (hp_mul : IsMultilinear p) (hp_hom : p.IsHomogeneous (l + 1)) (iStar : Fin n) :
    MvPolynomial.pderiv iStar p ∈ rfeSymbolicIdeal a (l - 2) (l - 1) := by
  classical
  -- Obtain `m` with `n = m + 1` (since `iStar : Fin n`).
  cases n with
  | zero => exact Fin.elim0 iStar
  | succ m =>
    let q : MvPolynomial (Fin m) F := pderivDrop iStar p
    by_cases hq0 : q = 0
    · -- Then `pderiv iStar p = 0`!
      have hp0 : MvPolynomial.pderiv iStar p = 0 := by
        ext e
        by_cases hei : e iStar = 0
        · let e' := e.comapDomain iStar.succAbove (succAbove_injective iStar).injOn
          have hc := congrArg (fun q => q.coeff e') hq0
          rw [mvCoeff_zero] at hc
          rw [mvCoeff_zero, ← hc]
          -- Compute `(zeroSubDrop iStar (pderiv iStar p)).coeff e' = (pderiv iStar p).coeff e`.
          have hcoeff_drop : ∀ (r : MvPolynomial (Fin (m + 1)) F),
              (∀ d ∈ r.support, d iStar = 0) →
              (zeroSubDrop iStar r).coeff e' = r.coeff e := fun r hr => by
            rw [r.as_sum, map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
            refine Finset.sum_congr rfl fun d hd => ?_
            have hdi : d iStar = 0 := hr d hd
            rw [zeroSubDrop_apply, aeval_monomial, algebraMap_eq]
            have hprod : (d.prod fun i k =>
                (Fin.insertNth (α := fun _ => MvPolynomial (Fin m) F) iStar 0 X i) ^ k) =
                monomial (d.comapDomain iStar.succAbove (succAbove_injective iStar).injOn)
                  (1 : F) := by
              rw [Finsupp.prod, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
              symm
              refine Finset.prod_bij (fun j _ => iStar.succAbove j) ?_ ?_ ?_ ?_
              · intro j hj
                rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at hj
                exact Finsupp.mem_support_iff.mpr hj
              · intro _ _ _ _ h; exact succAbove_injective iStar h
              · intro i hi
                have hne : i ≠ iStar := fun h => (Finsupp.mem_support_iff.mp hi) (h ▸ hdi)
                obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
                refine ⟨j, ?_, rfl⟩
                rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
                exact Finsupp.mem_support_iff.mp hi
              · intro j _
                rw [Fin.insertNth_apply_succAbove, Finsupp.comapDomain_apply]
            rw [hprod, C_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
              MvPolynomial.coeff_monomial]
            have hiff : d.comapDomain iStar.succAbove (succAbove_injective iStar).injOn = e' ↔
                d = e := by
              constructor
              · intro h; ext x
                refine Fin.succAboveCases iStar (by rw [hdi, hei]) (fun j => ?_) x
                simpa [e', Finsupp.comapDomain_apply] using congrFun (congrArg DFunLike.coe h) j
              · rintro rfl; rfl
            by_cases hde : d = e
            · rw [ite_eq_left (hiff.mpr hde), ite_eq_left hde]
            · rw [ite_eq_right (mt hiff.mp hde), ite_eq_right hde]
          exact (hcoeff_drop (MvPolynomial.pderiv iStar p) (fun d hd => by
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hd
            have hle := isMultilinear_iff_support.mp hp_mul _
              (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hd)) iStar
            rw [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega)).symm
        · rw [MvPolynomial.coeff_pderiv, mvCoeff_zero]
          by_contra hne
          have hle := isMultilinear_iff_support.mp hp_mul _
            (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)) iStar
          rw [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
      exact hp0.symm ▸ Submodule.zero_mem _
    · -- First prove `q ∈ rfeSymbolicIdeal (a ∘ iStar.succAbove) (l - 2) (l - 1)` via
      -- `membership_test_homog_symbolic` + `zoom_lemma_symbolic` with `K' = insert iStar K_lift`,
      -- `L' = insert iStar L_lift`!
      have hpderiv_no_i : ∀ d ∈ (MvPolynomial.pderiv iStar p).support, d iStar = 0 := fun d hd => by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hd
        have hle := isMultilinear_iff_support.mp hp_mul _
          (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hd)) iStar
        rw [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
      have hrename_q : MvPolynomial.rename iStar.succAbove q = MvPolynomial.pderiv iStar p := by
        have hcomp : ∀ r : MvPolynomial (Fin (m + 1)) F,
            (∀ d ∈ r.support, d iStar = 0) →
            MvPolynomial.rename iStar.succAbove (zeroSubDrop iStar r) = r := fun r hr => by
          rw [r.as_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdi : d iStar = 0 := hr d hd
          have halg : (MvPolynomial.rename iStar.succAbove).comp (zeroSubDrop iStar) =
              MvPolynomial.aeval
                (Fin.insertNth (α := fun _ => MvPolynomial (Fin (m + 1)) F) iStar 0
                  (fun j => X (iStar.succAbove j))) := by
            apply MvPolynomial.algHom_ext
            intro x
            refine Fin.succAboveCases iStar ?_ ?_ x
            · simp
            · intro j; simp
          change ((MvPolynomial.rename iStar.succAbove).comp (zeroSubDrop iStar))
              (monomial d (r.coeff d)) = _
          rw [halg, aeval_monomial, algebraMap_eq, MvPolynomial.monomial_eq, Finsupp.prod,
            Finsupp.prod]
          congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ iStar := fun h => (Finsupp.mem_support_iff.mp hi) (h ▸ hdi)
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
          rw [Fin.insertNth_apply_succAbove]
        exact hcomp (MvPolynomial.pderiv iStar p) hpderiv_no_i
      have hq_mul : IsMultilinear q := by
        rw [isMultilinear_iff_support]
        intro e he j
        have hmem : e.mapDomain iStar.succAbove ∈ (MvPolynomial.pderiv iStar p).support := by
          rw [← hrename_q, MvPolynomial.mem_support_iff, MvPolynomial.coeff_rename_mapDomain
            _ (succAbove_injective iStar)]
          exact MvPolynomial.mem_support_iff.mp he
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hmem
        have hle := isMultilinear_iff_support.mp hp_mul _
          (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hmem)) (iStar.succAbove j)
        rw [Finsupp.add_apply,
          Finsupp.mapDomain_apply_of_injective (succAbove_injective iStar)] at hle
        omega
      have hq_hom : q.IsHomogeneous l := by
        intro e he
        have hmem : (MvPolynomial.pderiv iStar p).coeff (e.mapDomain iStar.succAbove) ≠ 0 := by
          rw [← hrename_q, MvPolynomial.coeff_rename_mapDomain _ (succAbove_injective iStar)]
          exact he
        rw [MvPolynomial.coeff_pderiv] at hmem
        have hdeg : (e.mapDomain iStar.succAbove + Finsupp.single iStar 1).degree = l + 1 := by
          rw [finsupp_degree_eq_weight]; exact hp_hom (left_ne_zero_of_mul hmem)
        rw [finsupp_degree_add, Finsupp.degree_single] at hdeg
        have hmap_deg : (e.mapDomain iStar.succAbove).degree = e.degree := by
          change (e.mapDomain iStar.succAbove).sum (fun _ n => n) = e.sum (fun _ n => n)
          exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
        rw [← finsupp_degree_eq_weight]
        omega
      have hp_ne : p ≠ 0 := by
        intro h0; apply hq0; simp [q, h0]
      have hp_test := (membership_test_homog_symbolic ha hp_ne hp_mul hp_hom).mp hp_ideal
      have hq_ideal : q ∈ rfeSymbolicIdeal (a ∘ iStar.succAbove) (l - 2) (l - 1) := by
        rw [membership_test_homog_symbolic (ha.comp (succAbove_injective iStar)) hq0 hq_mul hq_hom]
        refine ⟨⟨by omega, by omega⟩, fun K L hKL hK hL => ?_⟩
        let K_lift := K.map iStar.succAboveEmb
        let L_lift := L.map iStar.succAboveEmb
        let K' := insert iStar K_lift
        let L' := insert iStar L_lift
        have hK'card : K'.card = l - 1 := by
          rw [Finset.card_insert_of_notMem (by simp [K_lift, Fin.succAbove_ne]),
            Finset.card_map, hK]; omega
        have hL'card : L'.card = l := by
          rw [Finset.card_insert_of_notMem (by simp [L_lift, Fin.succAbove_ne]),
            Finset.card_map, hL]; omega
        let dStar : DegreePattern (K' ∪ L') := fun j => if j.1 ∈ L' then 1 else 0
        have hdStar_ext : IsExtremal K' L' p dStar := by
          intro d hd hleK hgeL
          ext ⟨x, hx⟩
          obtain ⟨e, he, hmatch⟩ := hd
          have he1 : e x ≤ 1 := isMultilinear_iff_support.mp hp_mul e he x
          have hde : d ⟨x, hx⟩ = e x := (hmatch ⟨x, hx⟩).symm
          by_cases hxL : x ∈ L'
          · have h1 : dStar ⟨x, hx⟩ ≤ d ⟨x, hx⟩ := hgeL x hxL
            simp only [dStar, ite_eq_left hxL] at h1 ⊢
            omega
          · have hxK : x ∈ K' := (Finset.mem_union.mp hx).resolve_right hxL
            have h0 : d ⟨x, hx⟩ ≤ dStar ⟨x, hx⟩ := hleK x hxK
            simp only [dStar, ite_eq_right hxL] at h0 ⊢
            omega
        have hev_p : eval (rfeTestPoint a K' L') (patternCoeff dStar p) = 0 := by
          by_contra hne
          have hhit := zoom_lemma_symbolic ha K' L' hdStar_ext (z := 1) (by simpa using hne)
          rw [hK'card, hL'card] at hhit
          exact hhit hp_ideal
        -- Show `rename iStar.succAbove (partialZero L K q) = patternCoeff dStar p` and
        -- `rfeTestPoint a K' L' (iStar.succAbove j) = rfeTestPoint (a ∘ iStar.succAbove) K L j`!
        have hpt_eq : ∀ j : Fin m,
            rfeTestPoint a K' L' (iStar.succAbove j) =
              rfeTestPoint (a ∘ iStar.succAbove) K L j := by
          intro j
          simp only [rfeTestPoint_apply, K', L']
          have hKL_diff : K' \ L' = (K \ L).map iStar.succAboveEmb := by
            ext x
            simp only [K', L', K_lift, L_lift, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_map]
            refine Fin.succAboveCases iStar (by simp) (fun u => ?_) x
            constructor
            · rintro ⟨h1 | ⟨v, hv, heq⟩, hnot⟩
              · exact absurd h1 (Fin.succAbove_ne iStar u)
              · have hvu : v = u := (succAbove_injective iStar) heq; subst hvu
                exact ⟨v, ⟨hv, fun hvL => hnot (Or.inr ⟨v, hvL, rfl⟩)⟩, rfl⟩
            · rintro ⟨v, hv, heq⟩
              have hvu : v = u := (succAbove_injective iStar) heq; subst hvu
              obtain ⟨hvK, hvL⟩ := hv
              refine ⟨Or.inr ⟨v, hvK, rfl⟩, fun h => ?_⟩
              rcases h with h1 | ⟨w, hwL, heqw⟩
              · exact Fin.succAbove_ne iStar v h1
              · exact hvL ((succAbove_injective iStar) heqw ▸ hwL)
          have hLK_diff : L' \ K' = (L \ K).map iStar.succAboveEmb := by
            ext x
            simp only [K', L', K_lift, L_lift, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_map]
            refine Fin.succAboveCases iStar (by simp) (fun u => ?_) x
            constructor
            · rintro ⟨h1 | ⟨v, hv, heq⟩, hnot⟩
              · exact absurd h1 (Fin.succAbove_ne iStar u)
              · have hvu : v = u := (succAbove_injective iStar) heq; subst hvu
                exact ⟨v, ⟨hv, fun hvK => hnot (Or.inr ⟨v, hvK, rfl⟩)⟩, rfl⟩
            · rintro ⟨v, hv, heq⟩
              have hvu : v = u := (succAbove_injective iStar) heq; subst hvu
              obtain ⟨hvL, hvK⟩ := hv
              refine ⟨Or.inr ⟨v, hvL, rfl⟩, fun h => ?_⟩
              rcases h with h1 | ⟨w, hwK, heqw⟩
              · exact Fin.succAbove_ne iStar v h1
              · exact hvK ((succAbove_injective iStar) heqw ▸ hwK)
          rw [hKL_diff, hLK_diff, Finset.prod_map, Finset.prod_map]
          rfl
        have hpat_rename : MvPolynomial.rename iStar.succAbove (partialZero L K q) =
            patternCoeff dStar p := by
          rw [partialZero_eq_patternCoeff hKL hq_mul]
          ext e
          rw [coeff_patternCoeff]
          by_cases hei : e iStar = 0
          · let e' := e.comapDomain iStar.succAbove (succAbove_injective iStar).injOn
            have he_eq : e'.mapDomain iStar.succAbove = e := by
              ext x
              refine Fin.succAboveCases iStar ?_ ?_ x
              · rw [hei, Finsupp.mapDomain_of_notMem_range
                  (h := by rintro ⟨j, hj⟩; exact Fin.succAbove_ne iStar j hj)]
              · intro j; simp [e', Finsupp.mapDomain_apply_of_injective (succAbove_injective iStar),
                  Finsupp.comapDomain_apply]
            rw [← he_eq, MvPolynomial.coeff_rename_mapDomain _ (succAbove_injective iStar),
              coeff_patternCoeff]
            have hzero_iff : (∀ j ∈ K ∪ L, e' j = 0) ↔ (∀ x ∈ K' ∪ L', e x = 0) := by
              constructor
              · intro h x hx
                refine Fin.succAboveCases iStar (fun _ => hei) (fun j hj => ?_) x hx
                apply h j
                rcases Finset.mem_union.mp hj with h1 | h2
                · rcases Finset.mem_insert.mp h1 with h1' | h1'
                  · exact absurd h1' (Fin.succAbove_ne iStar j)
                  · obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp h1'
                    exact Finset.mem_union_left L ((succAbove_injective iStar) heq ▸ hv)
                · rcases Finset.mem_insert.mp h2 with h2' | h2'
                  · exact absurd h2' (Fin.succAbove_ne iStar j)
                  · obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp h2'
                    exact Finset.mem_union_right K ((succAbove_injective iStar) heq ▸ hv)
              · intro h j hj
                have hj' : iStar.succAbove j ∈ K' ∪ L' := by
                  rcases Finset.mem_union.mp hj with h1 | h2
                  · exact Finset.mem_union_left L'
                      (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ h1))
                  · exact Finset.mem_union_right K'
                      (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ h2))
                simpa [e', Finsupp.comapDomain_apply] using h (iStar.succAbove j) hj'
            by_cases hz : ∀ j ∈ K ∪ L, e' j = 0
            · rw [ite_eq_left hz, he_eq, ite_eq_left (hzero_iff.mp hz)]
              have hcoeff_q := MvPolynomial.coeff_rename_mapDomain iStar.succAbove
                (succAbove_injective iStar) q (e' +
                  ∑ j : ↥(K ∪ L), Finsupp.single j.1 (if j.1 ∈ L then 1 else 0))
              rw [← hcoeff_q, hrename_q, MvPolynomial.coeff_pderiv]
              have hmap_sum :
                  (e' + ∑ j : ↥(K ∪ L), Finsupp.single j.1 (if j.1 ∈ L then 1 else 0)).mapDomain
                    iStar.succAbove + Finsupp.single iStar 1 =
                  e + ∑ j : ↥(K' ∪ L'), Finsupp.single j.1 (dStar j) := by
                ext x
                rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.mapDomain_add, Finsupp.add_apply,
                  he_eq]
                refine Fin.succAboveCases iStar ?_ ?_ x
                · rw [Finsupp.mapDomain_of_notMem_range
                    (h := by rintro ⟨j, hj⟩; exact Fin.succAbove_ne iStar j hj),
                    add_zero, Finsupp.single_eq_same, finsupp_finset_sum_apply]
                  have hi_mem : iStar ∈ K' ∪ L' :=
                    Finset.mem_union_right K' (Finset.mem_insert_self _ _)
                  rw [Finset.sum_eq_single ⟨iStar, hi_mem⟩]
                  · simp [dStar, L']
                  · intro j _ hj
                    have hne : j.1 ≠ iStar := fun h => hj (Subtype.ext h)
                    simp [hne]
                  · intro hnot; exact absurd (Finset.mem_univ _) hnot
                · intro j
                  rw [Finsupp.single_apply, ite_eq_right (Fin.succAbove_ne iStar j).symm, add_zero,
                    Finsupp.mapDomain_apply_of_injective (succAbove_injective iStar),
                    finsupp_finset_sum_apply, finsupp_finset_sum_apply]
                  congr 1
                  by_cases hjL : j ∈ L
                  · have hjKL : j ∈ K ∪ L := Finset.mem_union_right K hjL
                    have hjL' : iStar.succAbove j ∈ L' :=
                      Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hjL)
                    have hjKL' : iStar.succAbove j ∈ K' ∪ L' := Finset.mem_union_right K' hjL'
                    rw [Finset.sum_eq_single ⟨j, hjKL⟩, Finset.sum_eq_single ⟨iStar.succAbove j,
                      hjKL'⟩]
                    · simp [dStar, hjL, hjL']
                    · intro u _ hu
                      have hne : u.1 ≠ iStar.succAbove j := fun h => hu (Subtype.ext h)
                      simp [hne]
                    · intro hnot; exact absurd (Finset.mem_univ _) hnot
                    · intro u _ hu
                      have hne : u.1 ≠ j := fun h => hu (Subtype.ext h)
                      simp [hne]
                    · intro hnot; exact absurd (Finset.mem_univ _) hnot
                  · have h1 :
                        ∑ u : ↥(K ∪ L), (Finsupp.single u.1 (if u.1 ∈ L then 1 else 0)) j = 0 :=
                      Finset.sum_eq_zero fun u _ => by
                        by_cases hu : u.1 ∈ L
                        · have hne : u.1 ≠ j := fun h => hjL (h ▸ hu)
                          simp [hu, hne]
                        · simp [hu]
                    have hjL' : iStar.succAbove j ∉ L' := by
                      simp [L', L_lift, Fin.succAbove_ne, hjL]
                    have h2 :
                        ∑ u : ↥(K' ∪ L'), (Finsupp.single u.1 (dStar u)) (iStar.succAbove j) = 0 :=
                      Finset.sum_eq_zero fun u _ => by
                        by_cases hu : u.1 ∈ L'
                        · have hne : u.1 ≠ iStar.succAbove j := fun h => hjL' (h ▸ hu)
                          simp [dStar, hu, hne]
                        · simp [dStar, hu]
                    rw [h1, h2]
              have hzero_i :
                  (e' + ∑ j : ↥(K ∪ L), Finsupp.single j.1 (if j.1 ∈ L then 1 else 0)).mapDomain
                    iStar.succAbove iStar = 0 :=
                Finsupp.mapDomain_of_notMem_range _ _
                  (by rintro ⟨j, hj⟩; exact Fin.succAbove_ne iStar j hj)
              rw [hmap_sum, hzero_i, Nat.cast_zero, zero_add, mul_one]
            · rw [ite_eq_right hz, he_eq, ite_eq_right (mt hzero_iff.mpr hz)]
          · have hnot_zero : ¬ (∀ x ∈ K' ∪ L', e x = 0) := fun h =>
              hei (h iStar (Finset.mem_union_right K' (Finset.mem_insert_self _ _)))
            rw [ite_eq_right hnot_zero, MvPolynomial.coeff_rename_eq_zero]
            intro d hd
            have h1 := congrArg (fun f : Fin (m + 1) →₀ ℕ => f iStar) hd
            rw [Finsupp.mapDomain_of_notMem_range
              (h := by rintro ⟨j, hj⟩; exact Fin.succAbove_ne iStar j hj)] at h1
            exact absurd h1.symm hei
        rw [← hev_p, ← hpat_rename, MvPolynomial.eval_rename]
        exact congrArg (fun f => eval f (partialZero L K q)) (funext fun j => (hpt_eq j).symm)
      -- Finally transfer `q ∈ rfeSymbolicIdeal (a ∘ iStar.succAbove) (l - 2) (l - 1)` back to
      -- `pderiv iStar p = rename iStar.succAbove q ∈ rfeSymbolicIdeal a (l - 2) (l - 1)`!
      rw [← hrename_q, mem_rfeSymbolicIdeal_iff, MvPolynomial.eval₂_rename]
      have hgen_comp : genericRFE a (l - 2) (l - 1) ∘ iStar.succAbove =
          genericRFE (a ∘ iStar.succAbove) (l - 2) (l - 1) := by
        funext j
        rfl
      rw [hgen_comp]
      exact (mem_rfeSymbolicIdeal_iff (a := a ∘ iStar.succAbove) (k := l - 2) (l := l - 1)
        (p := q)).mp hq_ideal

/-- **Lemma `claim.application.roabp.core` (Ingredient 2)**:
for `l ≥ 1`, any nonzero multilinear homogeneous degree-`(l + 1)` polynomial
`p ∈ rfeSymbolicIdeal a (l - 1) l`, partition `U ⊔ Uᶜ`, and `t : ℕ`, if every monomial of `p`
depends on at least `t` variables in `U` and at least `t` variables in `Uᶜ`, then
`rank(C_{U, Uᶜ}(p)) ≥ t + 1`. -/
theorem roabp_core_rank_bound {a : Fin n → F} (ha : Function.Injective a) (t : ℕ) :
    ∀ {l : ℕ} (_hl : 1 ≤ l) {p : MvPolynomial (Fin n) F},
      p ∈ rfeSymbolicIdeal a (l - 1) l → p ≠ 0 →
      IsMultilinear p → p.IsHomogeneous (l + 1) →
      ∀ (U : Finset (Fin n)),
      (∀ m ∈ p.support, t ≤ (m.filter (· ∈ U)).degree) →
      (∀ m ∈ p.support, t ≤ (m.filter (· ∉ U)).degree) →
      t + 1 ≤ coeffMatrixRank U p := by
  induction t with
  | zero =>
    intro l _ p _ hp_ne _ _ U _ _
    exact one_le_coeffMatrixRank U hp_ne
  | succ t ih =>
    intro l hl p hp_ideal hp_ne hp_mul hp_hom U hminU hminV
    have hminU1 : ∀ m ∈ p.support, 1 ≤ (m.filter (· ∈ U)).degree := fun m hm =>
      le_trans (Nat.succ_le_succ (Nat.zero_le t)) (hminU m hm)
    have hminV1 : ∀ m ∈ p.support, 1 ≤ (m.filter (· ∉ U)).degree := fun m hm =>
      le_trans (Nat.succ_le_succ (Nat.zero_le t)) (hminV m hm)
    obtain ⟨iStar, hpderiv_ne, hrank_drop⟩ :=
      roabp_exists_var_rank_drop ha hp_ideal hp_ne hp_mul hp_hom U hminU1 hminV1
    cases t with
    | zero =>
      -- `t = 0`: `t + 1 = 1`, need `2 ≤ rank(p)`, directly from `rank(pderiv iStar p) ≥ 1`!
      have h1 : 1 ≤ coeffMatrixRank U (MvPolynomial.pderiv iStar p) :=
        one_le_coeffMatrixRank U hpderiv_ne
      omega
    | succ t' =>
      -- `t + 1 = t' + 2 ≥ 2`: every monomial has `≥ 2` vars in `U` and `≥ 2` in `Uᶜ`, so `l + 1 ≥
      -- 4`,
      -- hence `l ≥ 3` and `l - 1 ≥ 2`!
      obtain ⟨m0, hm0⟩ := MvPolynomial.support_nonempty.mpr hp_ne
      have hdegm0 : m0.degree = l + 1 := by
        rw [finsupp_degree_eq_weight]; exact hp_hom (MvPolynomial.mem_support_iff.mp hm0)
      have hsplit_deg : m0.degree = (m0.filter (· ∈ U)).degree + (m0.filter (· ∉ U)).degree := by
        have hsum : m0.filter (· ∈ U) + m0.filter (· ∉ U) = m0 := by
          ext i; rw [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.filter_apply]
          by_cases hi : i ∈ U <;> simp [hi]
        rw [← finsupp_degree_add, hsum]
      have h1 := hminU m0 hm0
      have h2 := hminV m0 hm0
      have hl_ge2 : 2 ≤ l := by omega
      have hpderiv_ideal : MvPolynomial.pderiv iStar p ∈ rfeSymbolicIdeal a (l - 2) (l - 1) :=
        pderiv_mem_rfeSymbolicIdeal_pred ha hl_ge2 hp_ideal hp_mul hp_hom iStar
      have hpderiv_mul : IsMultilinear (MvPolynomial.pderiv iStar p) := by
        rw [isMultilinear_iff_support]
        intro e he j
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at he
        have hle := isMultilinear_iff_support.mp hp_mul _
          (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul he)) j
        rw [Finsupp.add_apply] at hle; omega
      have hpderiv_hom : (MvPolynomial.pderiv iStar p).IsHomogeneous ((l - 1) + 1) := by
        intro e he
        rw [MvPolynomial.coeff_pderiv] at he
        have hdeg : (e + Finsupp.single iStar 1).degree = l + 1 := by
          rw [finsupp_degree_eq_weight]; exact hp_hom (left_ne_zero_of_mul he)
        rw [finsupp_degree_add, Finsupp.degree_single] at hdeg
        rw [← finsupp_degree_eq_weight]
        omega
      have hminU' : ∀ m ∈ (MvPolynomial.pderiv iStar p).support,
          t' + 1 ≤ (m.filter (· ∈ U)).degree := fun m hm => by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
        have hge := hminU (m + Finsupp.single iStar 1)
          (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm))
        have hadd : (m + Finsupp.single iStar 1).filter (· ∈ U) =
            m.filter (· ∈ U) + (Finsupp.single iStar 1).filter (· ∈ U) := by
          ext i; rw [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.filter_apply,
            Finsupp.filter_apply, Finsupp.add_apply]
          split_ifs <;> simp
        rw [hadd, finsupp_degree_add] at hge
        have hsing : ((Finsupp.single iStar 1).filter (· ∈ U)).degree ≤ 1 := by
          have : ((Finsupp.single iStar 1).filter (· ∈ U)) ≤ Finsupp.single iStar 1 := by
            intro i; rw [Finsupp.filter_apply]; split_ifs <;> omega
          calc ((Finsupp.single iStar 1).filter (· ∈ U)).degree
              ≤ (Finsupp.single iStar 1).degree := by
                rw [Finsupp.degree_apply, Finsupp.degree_apply]
                calc ∑ i ∈ ((Finsupp.single iStar 1).filter (· ∈ U)).support, _
                    ≤ ∑ i ∈ (Finsupp.single iStar 1).support, _ :=
                      Finset.sum_le_sum_of_subset
                        (by rw [Finsupp.support_filter]; exact Finset.filter_subset _ _)
                  _ ≤ ∑ i ∈ (Finsupp.single iStar 1).support, _ :=
                      Finset.sum_le_sum fun i _ => this i
            _ = 1 := Finsupp.degree_single _ _
        omega
      have hminV' : ∀ m ∈ (MvPolynomial.pderiv iStar p).support,
          t' + 1 ≤ (m.filter (· ∉ U)).degree := fun m hm => by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
        have hge := hminV (m + Finsupp.single iStar 1)
          (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm))
        have hadd : (m + Finsupp.single iStar 1).filter (· ∉ U) =
            m.filter (· ∉ U) + (Finsupp.single iStar 1).filter (· ∉ U) := by
          ext i; rw [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.filter_apply,
            Finsupp.filter_apply, Finsupp.add_apply]
          split_ifs <;> simp
        rw [hadd, finsupp_degree_add] at hge
        have hsing : ((Finsupp.single iStar 1).filter (· ∉ U)).degree ≤ 1 := by
          have : ((Finsupp.single iStar 1).filter (· ∉ U)) ≤ Finsupp.single iStar 1 := by
            intro i; rw [Finsupp.filter_apply]; split_ifs <;> omega
          calc ((Finsupp.single iStar 1).filter (· ∉ U)).degree
              ≤ (Finsupp.single iStar 1).degree := by
                rw [Finsupp.degree_apply, Finsupp.degree_apply]
                calc ∑ i ∈ ((Finsupp.single iStar 1).filter (· ∉ U)).support, _
                    ≤ ∑ i ∈ (Finsupp.single iStar 1).support, _ :=
                      Finset.sum_le_sum_of_subset
                        (by rw [Finsupp.support_filter]; exact Finset.filter_subset _ _)
                  _ ≤ ∑ i ∈ (Finsupp.single iStar 1).support, _ :=
                      Finset.sum_le_sum fun i _ => this i
            _ = 1 := Finsupp.degree_single _ _
        omega
      have hih := ih (l := l - 1) (by omega)
        (by simpa [show (l - 1) - 1 = l - 2 by omega] using hpderiv_ideal)
        hpderiv_ne hpderiv_mul hpderiv_hom U hminU' hminV'
      omega

/-- **Theorem `claim.application.roabp.hardpart` (symbolic form over any field `F`)**:
for `l ≥ 1`, `RFE^{l-1}_l` symbolically hits every nonzero multilinear homogeneous degree-`(l + 1)`
polynomial computed by an ROABP of width `w < (l / 3) + 1`. -/
theorem roabp_hardpart_symbolic {a : Fin n → F} (ha : Function.Injective a) {l : ℕ} (hl : 1 ≤ l)
    {p : MvPolynomial (Fin n) F} (hp_ne : p ≠ 0) (hp_mul : IsMultilinear p)
    (hp_hom : p.IsHomogeneous (l + 1)) {w : ℕ} (hw : (w : ℚ) < (l : ℚ) / 3 + 1)
    (hroabp : HasROABP w p) :
    RFESymbolicHits a (l - 1) l p := by
  classical
  have hw_nat : 3 * w < l + 3 := by
    have h : (3 * w : ℚ) < (l + 3 : ℚ) := by linarith
    exact_mod_cast h
  intro hp_ideal
  obtain ⟨σ, hσ⟩ := hroabp
  have hrank_le : ∀ s : Fin (n + 1), coeffMatrixRank (prefixVarSet σ s) p ≤ w :=
    (hasOrderedROABP_iff_coeffMatrixRank_le σ p).mp hσ
  -- Set `d₁ = ⌊(l - 1) / 3⌋` and choose `s` via Ingredient 4 (`claim:ROABP:dselect`).
  let d₁ : ℕ := (l - 1) / 3
  have hd₁_le : (d₁ : ℤ) ≤ l := by omega
  obtain ⟨s, hzero_d₁, hne_d₁_succ⟩ :=
    roabp_exists_zero_to_nonzero hp_ne hp_mul hp_hom σ (d := (d₁ : ℤ)) (by omega) hd₁_le
  let U := prefixVarSet σ s
  have hCd₁_zero : splitDegreePart U d₁ p = 0 := by simpa [U] using hzero_d₁ (by omega)
  have hCd₁_succ_ne : splitDegreePart U (d₁ + 1) p ≠ 0 := by
    have htoNat : ((d₁ : ℤ) + 1).toNat = d₁ + 1 := by omega
    simpa [U, htoNat] using hne_d₁_succ
  -- Choose `d₂` to be the smallest index `> d₁` (up to sentinel `l + 2`) with block `d₂` zero.
  let Z : Finset ℕ := (Finset.range (l + 3)).filter fun d =>
    d₁ < d ∧ (d = l + 2 ∨ splitDegreePart U d p = 0)
  have hZne : Z.Nonempty := ⟨l + 2, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by omega, Or.inl rfl⟩⟩
  let d₂ : ℕ := Z.min' hZne
  have hd₂_mem : d₂ ∈ Z := Finset.min'_mem Z hZne
  have hd₁_lt_d₂ : d₁ < d₂ := (Finset.mem_filter.mp hd₂_mem).2.1
  have hd₂_le : d₂ ≤ l + 2 := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hd₂_mem).1; omega
  have hd₂_gt_succ : d₁ + 1 < d₂ := by
    by_contra hle
    have heq : d₂ = d₁ + 1 := by omega
    rcases (Finset.mem_filter.mp hd₂_mem).2.2 with hsent | h0
    · omega
    · exact hCd₁_succ_ne (heq ▸ h0)
  -- Ingredient 1 bound: `d₂ - d₁ - 1 ≤ coeffMatrixRank U p`.
  have hbound1 : d₂ - d₁ - 1 ≤ coeffMatrixRank U p := by
    have hsub : Finset.Ioo d₁ d₂ ⊆
        (Finset.range (l + 2)).filter (fun d => splitDegreePart U d p ≠ 0) := by
      intro d hd
      rw [Finset.mem_Ioo] at hd
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun h0 => ?_⟩
      have hdZ : d ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hd.1, Or.inr h0⟩
      have hmin := Finset.min'_le Z d hdZ
      omega
    calc d₂ - d₁ - 1 = (Finset.Ioo d₁ d₂).card := by simp [Nat.card_Ioo]
      _ ≤ ((Finset.range (l + 2)).filter fun d => splitDegreePart U d p ≠ 0).card :=
          Finset.card_le_card hsub
      _ ≤ coeffMatrixRank U p := card_nonzero_blocks_le_coeffMatrixRank U hp_hom
  -- Ingredients 2 + 3 bound: `min (d₁ + 1) (l + 2 - d₂) + 1 ≤ coeffMatrixRank U p`.
  let p' := ∑ d ∈ (Finset.range (l + 2)).filter
      (fun d : ℕ => (d₁ : ℤ) ≤ (d : ℤ) ∧ (d : ℤ) ≤ (d₂ : ℤ)),
    splitDegreePart U d p
  have hp'_ideal : p' ∈ rfeSymbolicIdeal a (l - 1) l :=
    roabp_zero_out_blocks ha hp_ideal hp_mul hp_hom U (d₁ := (d₁ : ℤ)) (d₂ := (d₂ : ℤ))
      (fun _ _ => by simpa using hCd₁_zero)
      (fun _ hle => by
        rcases (Finset.mem_filter.mp hd₂_mem).2.2 with hsent | h0
        · omega
        · simpa using h0)
  have hp'_coeff : ∀ m : Fin n →₀ ℕ,
      p'.coeff m = if d₁ ≤ (m.filter (· ∈ U)).degree ∧ (m.filter (· ∈ U)).degree ≤ d₂
        then p.coeff m else 0 := fun m => by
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
      by_cases hband : d₁ ≤ (m.filter (· ∈ U)).degree ∧ (m.filter (· ∈ U)).degree ≤ d₂
      · rw [ite_eq_left hband, Finset.sum_eq_single (m.filter (· ∈ U)).degree]
        · rw [ite_eq_left rfl]
        · intro d _ hne; rw [ite_eq_right hne.symm]
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            by omega, by omega⟩) hnot
      · rw [ite_eq_right hband]
        refine Finset.sum_eq_zero fun d hd => ?_
        rw [ite_eq_right]; intro heq
        have hb := (Finset.mem_filter.mp hd).2
        exact hband ⟨by omega, by omega⟩
  have hp'_ne : p' ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hCd₁_succ_ne
    rw [MvPolynomial.mem_support_iff, coeff_splitDegreePart] at hm
    split_ifs at hm with hdeg
    · intro h0
      have hc := congrArg (fun q => q.coeff m) h0
      rw [hp'_coeff, ite_eq_left (by omega), mvCoeff_zero] at hc
      exact hm hc
    · exact absurd rfl hm
  have hp'_mul : IsMultilinear p' := by
    rw [isMultilinear_iff_support]; intro m hm
    rw [MvPolynomial.mem_support_iff, hp'_coeff] at hm
    split_ifs at hm with hband
    · exact isMultilinear_iff_support.mp hp_mul m (MvPolynomial.mem_support_iff.mpr hm)
    · exact absurd rfl hm
  have hp'_hom : p'.IsHomogeneous (l + 1) := by
    intro m hm; rw [hp'_coeff] at hm
    split_ifs at hm with hband
    · exact hp_hom hm
    · exact absurd rfl hm
  let t : ℕ := min (d₁ + 1) (l + 2 - d₂)
  have hp'_minU : ∀ m ∈ p'.support, t ≤ (m.filter (· ∈ U)).degree := fun m hm => by
    rw [MvPolynomial.mem_support_iff, hp'_coeff] at hm
    split_ifs at hm with hband
    · have hne_d₁ : (m.filter (· ∈ U)).degree ≠ d₁ := fun heq => by
        have hc := congrArg (fun q => q.coeff m) hCd₁_zero
        rw [coeff_splitDegreePart, ite_eq_left heq, mvCoeff_zero] at hc
        exact hm hc
      have : d₁ + 1 ≤ (m.filter (· ∈ U)).degree := by omega
      exact (min_le_left _ _).trans this
    · exact absurd rfl hm
  have hp'_minV : ∀ m ∈ p'.support, t ≤ (m.filter (· ∉ U)).degree := fun m hm => by
    rw [MvPolynomial.mem_support_iff, hp'_coeff] at hm
    split_ifs at hm with hband
    · have hne_d₂ : (m.filter (· ∈ U)).degree ≠ d₂ := fun heq => by
        rcases (Finset.mem_filter.mp hd₂_mem).2.2 with hsent | h0
        · have hdegm : m.degree = l + 1 := by
            rw [finsupp_degree_eq_weight]; exact hp_hom hm
          have hUle : (m.filter (· ∈ U)).degree ≤ m.degree := by
            rw [Finsupp.degree_apply, Finsupp.degree_apply]
            calc ∑ i ∈ (m.filter (· ∈ U)).support, _
                ≤ ∑ i ∈ m.support, _ :=
                  Finset.sum_le_sum_of_subset
                    (by rw [Finsupp.support_filter]; exact Finset.filter_subset _ _)
              _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ => by
                  rw [Finsupp.filter_apply]; split_ifs <;> omega
          omega
        · have hc := congrArg (fun q => q.coeff m) h0
          rw [coeff_splitDegreePart, ite_eq_left heq, mvCoeff_zero] at hc
          exact hm hc
      have hdegm : m.degree = l + 1 := by
        rw [finsupp_degree_eq_weight]; exact hp_hom hm
      have hsplit_deg : m.degree = (m.filter (· ∈ U)).degree + (m.filter (· ∉ U)).degree := by
        have hsum : m.filter (· ∈ U) + m.filter (· ∉ U) = m := by
          ext i; rw [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.filter_apply]
          by_cases hi : i ∈ U <;> simp [hi]
        rw [← finsupp_degree_add, hsum]
      have : l + 2 - d₂ ≤ (m.filter (· ∉ U)).degree := by omega
      exact (min_le_right _ _).trans this
    · exact absurd rfl hm
  have hbound2 : t + 1 ≤ coeffMatrixRank U p := by
    calc t + 1 ≤ coeffMatrixRank U p' :=
          roabp_core_rank_bound ha t hl hp'_ideal hp'_ne hp'_mul hp'_hom U hp'_minU hp'_minV
      _ ≤ coeffMatrixRank U p := coeffMatrixRank_filter_blocks_le U hp_hom _
  have hw_ge : coeffMatrixRank U p ≤ w := hrank_le s
  -- Combine `hbound1`, `hbound2`, and `d₁ = (l - 1) / 3`!
  omega

/-- **Theorem `claim.application.roabp.hardpart` (pointwise form over infinite fields)**. -/
theorem roabp_hardpart [Infinite F] {a : Fin n → F} (ha : Function.Injective a) {l : ℕ}
    (hl : 1 ≤ l) {p : MvPolynomial (Fin n) F} (hp_ne : p ≠ 0) (hp_mul : IsMultilinear p)
    (hp_hom : p.IsHomogeneous (l + 1)) {w : ℕ} (hw : (w : ℚ) < (l : ℚ) / 3 + 1)
    (hroabp : HasROABP w p) :
    RFEHits a (l - 1) l p :=
  rfeHits_iff_rfeSymbolicHits.mpr (roabp_hardpart_symbolic ha hl hp_ne hp_mul hp_hom hw hroabp)

/-- **Theorem 6 (`thm.roabp`, RFE symbolic form over any field `F`)**:
for `l ≥ 1`, `RFE^{l-1}_l` symbolically hits every nonzero polynomial `p` that contains a monomial
of degree at most `l + 1` and is computed by an ROABP of width `< (l / 3) + 1`. -/
theorem rfe_hits_roabp_symbolic {a : Fin n → F} (ha : Function.Injective a) {l : ℕ} (hl : 1 ≤ l)
    {p : MvPolynomial (Fin n) F} (hp_ne : p ≠ 0)
    (hdeg : ∃ m ∈ p.support, m.degree ≤ l + 1)
    {w : ℕ} (hw : (w : ℚ) < (l : ℚ) / 3 + 1) (hroabp : HasROABP w p) :
    RFESymbolicHits a (l - 1) l p := by
  classical
  let pLo := lowestHomogPart p
  let D := lowestHomogDeg p
  have hpLo_ne : pLo ≠ 0 := lowestHomogPart_ne_zero hp_ne
  have hpLo_hom : pLo.IsHomogeneous D := lowestHomogPart_isHomogeneous p
  have hD_le : D ≤ l + 1 := by
    obtain ⟨m, hm, hmd⟩ := hdeg
    exact (lowestHomogDeg_le_degree hm).trans hmd
  suffices hhit_lo : RFESymbolicHits a (l - 1) l pLo by
    intro hp_ideal
    exact hhit_lo (rfe_homog_iff_symbolic.mp hp_ideal D)
  -- Case 1: Some monomial in `pLo` depends on at most `l` variables.
  by_cases hlow : ∃ m ∈ pLo.support, m.support.card ≤ l
  · obtain ⟨m, hm, hm_card⟩ := hlow
    let L : Finset (Fin n) := m.support
    let dStar : DegreePattern (∅ ∪ L) := fun j => m j.1
    have hdStar_ext : IsExtremal ∅ L pLo dStar := by
      intro d hd _ hgeL
      obtain ⟨m', hm', hmatch⟩ := hd
      have hdeg_m : m.degree = D := by
        rw [finsupp_degree_eq_weight]; exact hpLo_hom (MvPolynomial.mem_support_iff.mp hm)
      have hdeg_m' : m'.degree = D := by
        rw [finsupp_degree_eq_weight]; exact hpLo_hom (MvPolynomial.mem_support_iff.mp hm')
      have hsum_le : ∑ j : ↥L, m j.1 ≤ ∑ j : ↥L, m' j.1 :=
        Finset.sum_le_sum fun j _ => by
          have := hgeL j.1 j.2
          rw [hmatch ⟨j.1, Finset.mem_union_right ∅ j.2⟩]
          exact this
      have hsum_m : ∑ j : ↥L, m j.1 = D := by
        rw [← hdeg_m, Finsupp.degree_apply, ← Finset.sum_coe_sort L]
      have hsum_m'_le : ∑ j : ↥L, m' j.1 ≤ D := by
        rw [← hdeg_m', Finsupp.degree_apply, Finset.sum_coe_sort L (fun i => m' i)]
        calc ∑ i ∈ L, m' i = ∑ i ∈ L ∩ m'.support, m' i := by
              symm
              refine Finset.sum_subset Finset.inter_subset_left fun i hi hnot => ?_
              exact Finsupp.notMem_support_iff.mp fun h => hnot (Finset.mem_inter.mpr ⟨hi, h⟩)
          _ ≤ ∑ i ∈ m'.support, m' i := Finset.sum_le_sum_of_subset Finset.inter_subset_right
      ext ⟨j, hj⟩
      have hjL : j ∈ L := (Finset.mem_union.mp hj).resolve_left (Finset.notMem_empty j)
      have hle : m j ≤ m' j := by
        have := hgeL j hjL
        rw [hmatch ⟨j, hj⟩]
        exact this
      change d ⟨j, hj⟩ = m j
      rw [← hmatch ⟨j, hj⟩]
      by_contra hne
      have hlt : m j < m' j := lt_of_le_of_ne hle (Ne.symm hne)
      have hstrict : ∑ x : ↥L, m x.1 < ∑ x : ↥L, m' x.1 :=
        Finset.sum_lt_sum (fun x _ => by
          have := hgeL x.1 x.2
          rw [hmatch ⟨x.1, Finset.mem_union_right ∅ x.2⟩]; exact this)
          ⟨⟨j, hjL⟩, Finset.mem_univ _, hlt⟩
      omega
    -- `patternCoeff dStar pLo` is the nonzero constant `C (pLo.coeff m)`!
    have hpat_eq : patternCoeff dStar pLo = C (pLo.coeff m) := by
      ext e
      rw [coeff_patternCoeff, MvPolynomial.coeff_C]
      have hsum_m : (∑ j : ↥(∅ ∪ L), Finsupp.single j.1 (dStar j)) = m := by
        ext i
        rw [finsupp_finset_sum_apply]
        by_cases hi : i ∈ L
        · have hi' : i ∈ ∅ ∪ L := Finset.mem_union_right ∅ hi
          rw [Finset.sum_eq_single ⟨i, hi'⟩]
          · simp [dStar]
          · intro x _ hx
            have hne : x.1 ≠ i := fun h => hx (Subtype.ext h)
            simp [hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · have hi0 : m i = 0 := Finsupp.notMem_support_iff.mp hi
          rw [hi0]
          refine Finset.sum_eq_zero fun x _ => ?_
          have hxL : x.1 ∈ L := (Finset.mem_union.mp x.2).resolve_left (Finset.notMem_empty _)
          have hne : x.1 ≠ i := fun h => hi (h ▸ hxL)
          simp [hne]
      rw [hsum_m]
      by_cases he : e = 0
      · subst he
        simp
      · rw [ite_eq_right (Ne.symm he)]
        split_ifs with hzero
        · by_contra hne
          have hdeg_e : (e + m).degree = D := by
            rw [finsupp_degree_eq_weight]; exact hpLo_hom hne
          have hdeg_m : m.degree = D := by
            rw [finsupp_degree_eq_weight]; exact hpLo_hom (MvPolynomial.mem_support_iff.mp hm)
          rw [finsupp_degree_add, hdeg_m] at hdeg_e
          have he_pos : 0 < e.degree := by
            obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr he
            have : 0 < e i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
            have := finsupp_le_degree e i; omega
          omega
        · rfl
    have hev_ne : eval (fun i => (1 : F) * rfeTestPoint a ∅ L i) (patternCoeff dStar pLo) ≠ 0 := by
      rw [hpat_eq, eval_C]
      exact MvPolynomial.mem_support_iff.mp hm
    have hhit := zoom_lemma_symbolic ha ∅ L hdStar_ext hev_ne
    intro hmem
    exact hhit (rfeSymbolicIdeal_antitone (by simp) hm_card hmem)
  · -- Case 2: Every monomial in `pLo` depends on `≥ l + 1` variables; since `D ≤ l + 1`,
    -- `D = l + 1` and `pLo` is multilinear!
    push Not at hlow
    have hD_eq : D = l + 1 := by
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hpLo_ne
      have hcard_gt : l < m.support.card := hlow m hm
      have hdeg_ge : m.support.card ≤ m.degree := by
        rw [Finsupp.degree_apply]
        calc m.support.card = ∑ _i ∈ m.support, 1 := by simp
          _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i hi =>
              Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hdeg_eq : m.degree = D := by
        rw [finsupp_degree_eq_weight]; exact hpLo_hom (MvPolynomial.mem_support_iff.mp hm)
      omega
    have hpLo_mul : IsMultilinear pLo := by
      rw [isMultilinear_iff_support]
      intro m hm i
      have hcard_gt : l < m.support.card := hlow m hm
      have hdeg_eq : m.degree = l + 1 := by
        rw [finsupp_degree_eq_weight, ← hD_eq]
        exact hpLo_hom (MvPolynomial.mem_support_iff.mp hm)
      by_cases hi : i ∈ m.support
      · have hrest : m.support.card - 1 ≤ ∑ j ∈ m.support.erase i, m j := by
          calc m.support.card - 1 = (m.support.erase i).card := (Finset.card_erase_of_mem hi).symm
            _ = ∑ _j ∈ m.support.erase i, 1 := by simp
            _ ≤ ∑ j ∈ m.support.erase i, m j := Finset.sum_le_sum fun j hj =>
                Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_erase.mp hj).2)
        have hsum : m i + ∑ j ∈ m.support.erase i, m j = m.degree := by
          rw [Finsupp.degree_apply]
          exact Finset.add_sum_erase m.support m hi
        omega
      · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le 1
    exact roabp_hardpart_symbolic ha hl hpLo_ne hpLo_mul (hD_eq ▸ hpLo_hom) hw
      (hasROABP_lowestHomogPart hroabp)

/-- **Theorem 6 (`thm.roabp`, RFE pointwise form over infinite fields)**. -/
theorem rfe_hits_roabp [Infinite F] {a : Fin n → F} (ha : Function.Injective a) {l : ℕ}
    (hl : 1 ≤ l) {p : MvPolynomial (Fin n) F} (hp_ne : p ≠ 0)
    (hdeg : ∃ m ∈ p.support, m.degree ≤ l + 1)
    {w : ℕ} (hw : (w : ℚ) < (l : ℚ) / 3 + 1) (hroabp : HasROABP w p) :
    RFEHits a (l - 1) l p :=
  rfeHits_iff_rfeSymbolicHits.mpr (rfe_hits_roabp_symbolic ha hl hp_ne hdeg hw hroabp)

/-- **Theorem 6 (`thm.roabp`, Shpilka–Volkovich symbolic form over any field `F`)**:
for `l ≥ 1`, `SV^l` symbolically hits every nonzero polynomial `p` that contains a monomial of
degree at most `l + 1` and is computed by an ROABP of width `< (l / 3) + 1`. -/
theorem sv_hits_roabp_symbolic {a : Fin n → F} (ha : Function.Injective a) {l : ℕ} (hl : 1 ≤ l)
    {p : MvPolynomial (Fin n) F} (hp_ne : p ≠ 0)
    (hdeg : ∃ m ∈ p.support, m.degree ≤ l + 1)
    {w : ℕ} (hw : (w : ℚ) < (l : ℚ) / 3 + 1) (hroabp : HasROABP w p) :
    SVSymbolicHits a l p := by
  rw [svSymbolicHits_iff_rfeSymbolicHits ha hl]
  let q := svRescale ha p
  have hq_coeff : ∀ m : Fin n →₀ ℕ,
      q.coeff m = p.coeff m * m.prod (fun i k => (svDiagFactor a i)⁻¹ ^ k) := fun m => by
    have haux : ∀ r : MvPolynomial (Fin n) F,
        (svRescale ha r).coeff m = r.coeff m * m.prod (fun i k => (svDiagFactor a i)⁻¹ ^ k) := by
      intro r
      induction r using MvPolynomial.induction_on' with
      | monomial e c =>
        have hval : svRescale ha (monomial e c) =
            monomial e (c * e.prod fun i k => (svDiagFactor a i)⁻¹ ^ k) := by
          change MvPolynomial.aeval (fun i => C (svDiagFactor a i)⁻¹ * X i) (monomial e c) = _
          rw [aeval_monomial, algebraMap_eq]
          have hprod :
              (e.prod fun i k =>
                (C (svDiagFactor a i)⁻¹ * X i : MvPolynomial (Fin n) F) ^ k) =
              monomial e (e.prod fun i k => (svDiagFactor a i)⁻¹ ^ k) := by
            simp_rw [mul_pow, ← map_pow, Finsupp.prod, Finset.prod_mul_distrib, ← map_prod]
            rw [MvPolynomial.monomial_eq, Finsupp.prod]
          rw [hprod, C_mul_monomial]
        rw [hval, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        split_ifs with he
        · subst he; rfl
        · simp
      | add r₁ r₂ h₁ h₂ => simp [map_add, h₁, h₂, add_mul]
    exact haux p
  have hq_supp : q.support = p.support := by
    ext m
    simp only [MvPolynomial.mem_support_iff, hq_coeff]
    have hprod_ne : (m.prod fun i k => (svDiagFactor a i)⁻¹ ^ k) ≠ 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_ne_zero_iff.mpr fun i _ =>
        pow_ne_zero _ (inv_ne_zero (svDiagFactor_ne_zero ha i))
    exact ⟨fun h => left_ne_zero_of_mul h, fun h => mul_ne_zero h hprod_ne⟩
  have hq_ne : q ≠ 0 := by
    intro h0; exact hp_ne (by rw [← MvPolynomial.support_eq_empty, ← hq_supp, h0, support_zero])
  have hq_deg : ∃ m ∈ q.support, m.degree ≤ l + 1 := by
    rwa [hq_supp]
  have hq_roabp : HasROABP w q := hasROABP_scaleVars (fun i => (svDiagFactor a i)⁻¹) hroabp
  exact rfe_hits_roabp_symbolic ha hl hq_ne hq_deg hw hq_roabp

/-- **Theorem 6 (`thm.roabp`, Shpilka–Volkovich pointwise form over infinite fields)**. -/
theorem sv_hits_roabp [Infinite F] {a : Fin n → F} (ha : Function.Injective a) {l : ℕ}
    (hl : 1 ≤ l) {p : MvPolynomial (Fin n) F} (hp_ne : p ≠ 0)
    (hdeg : ∃ m ∈ p.support, m.degree ≤ l + 1)
    {w : ℕ} (hw : (w : ℚ) < (l : ℚ) / 3 + 1) (hroabp : HasROABP w p) :
    SVHits a l p :=
  svHits_iff_svSymbolicHits.mpr (sv_hits_roabp_symbolic ha hl hp_ne hdeg hw hroabp)

/-- **Theorem 6 (`thm.roabp`) for upstream `Cslib.Circuits.Arithmetic.IsROABP`** (symbolic form). -/
theorem sv_hits_isROABP_symbolic {a : Fin n → F} (ha : Function.Injective a) {l : ℕ} (hl : 1 ≤ l)
    {p : MvPolynomial (Fin n) F} (hp_ne : p ≠ 0)
    (hdeg : ∃ m ∈ p.support, m.degree ≤ l + 1)
    {w δ : ℕ} (hw : (w : ℚ) < (l : ℚ) / 3 + 1) (hroabp : IsROABP w δ p) :
    SVSymbolicHits a l p :=
  sv_hits_roabp_symbolic ha hl hp_ne hdeg hw (hasROABP_of_isROABP hroabp)

/-- **Theorem 6 (`thm.roabp`) for upstream `Cslib.Circuits.Arithmetic.IsROABP`** (pointwise form
over infinite fields). -/
theorem sv_hits_isROABP [Infinite F] {a : Fin n → F} (ha : Function.Injective a) {l : ℕ}
    (hl : 1 ≤ l) {p : MvPolynomial (Fin n) F} (hp_ne : p ≠ 0)
    (hdeg : ∃ m ∈ p.support, m.degree ≤ l + 1)
    {w δ : ℕ} (hw : (w : ℚ) < (l : ℚ) / 3 + 1) (hroabp : IsROABP w δ p) :
    SVHits a l p :=
  sv_hits_roabp ha hl hp_ne hdeg hw (hasROABP_of_isROABP hroabp)

end ROABPHitting

end Papers.arxiv_2211_01062
