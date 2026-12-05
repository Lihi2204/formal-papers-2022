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

public import Papers.lipics_itcs_2022_119.ROABPCore
public import Papers.lipics_itcs_2022_119.Corollaries
public import Papers.lipics_itcs_2022_119.SetMultilinear
public import CslibFrontier.Computability.Circuit.Arithmetic.ROABP

import Papers.lipics_itcs_2022_119.Appendix
import Papers.lipics_itcs_2022_119.GeneratingSet
import Papers.lipics_itcs_2022_119.MembershipTest

/-!
# Hitting Sets and Width Lower Bounds for ROABPs (Theorem 4)

This module proves **Theorem 4** of van Melkebeek and Morgan (ITCS 2022): for every `l : ℕ`, the
Shpilka–Volkovich generator `SV^l` (and equivalently `RFE_l^{l-1}`) hits every polynomial `p`
computed by a read-once oblivious algebraic branching program (ROABP) of width `w < 1 + l / 3`
(i.e. `3 * w < l + 3`) that contains a monomial of degree at most `l + 1`.

## Proof architecture

1. **Reduction to a Cauchy system (`cauchySystem_of_mem_rfeVanishingIdeal`)**: Every homogeneous
   multilinear degree-`(l + 1)` polynomial `q ∈ Van[RFE_l^{l-1}]` satisfies
   `SatisfiesCauchySystem a l Finset.univ` via the non-disjoint Zoom Lemma (`lemma13_zoom`).
2. **Block rank sum bound (`roabp_blockRank_sum_le`)**: For every prefix/suffix split `(X, Y)` of
   the variable list `π`, the degree-`(l + 1)` blocks of `roabpProd M π s₀ t₀ ∈ Van[RFE_l^{l-1}]`
   satisfy `∑ k, blockRank ≤ w` by a telescoping rank-nullity filtration in `Fin w → F`.
3. **Well-chosen partition (`theorem4_rfe_hits_roabp`, `theorem4_sv_hits_roabp`)**: Assuming
   `3 * w < l + 3`, discrete IVT on the largest nonzero block index `maxBlock t` finds a cut `t*`
   with `maxBlock t* = 2 * w - 1`, yielding a contiguous interior run `[a₀, b₀]` contradicting
   `core_bipartite_rank_impossible`.
4. **Width lower bounds**: Every ROABP computing `EVC_l^{l-1}` (`evc_roabp_width_lower_bound`),
   `ESMVC_l^{l-1}` (`esmvc_roabp_width_lower_bound`), or any nonzero polynomial in
   `Van[RFE_l^{l-1}]` with a monomial of degree `≤ l + 1` (`roabp_width_lower_bound_of_mem_rfe`)
   has width `w ≥ 1 + l / 3`.
-/

public section

open scoped Polynomial Matrix
open Cslib.Circuits.Arithmetic

namespace Papers.lipics_itcs_2022_119

universe u

variable {F : Type u} [Field F] {n : ℕ}

/-! ### Section 1: From `Van[RFE_l^{l-1}]` and `IsROABP` to the core bound -/

/-- Monomial exponent `∑ i ∈ T, single i 1` corresponding to a variable subset
`T : Finset (Fin n)`. -/
@[expose] noncomputable def setMonomial (T : Finset (Fin n)) : Fin n →₀ ℕ :=
  T.sum fun i => Finsupp.single i 1

private theorem setMonomial_apply (T : Finset (Fin n)) (i : Fin n) :
    setMonomial T i = if i ∈ T then 1 else 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [setMonomial]
  | insert a s ha ih =>
    rw [setMonomial, Finset.sum_insert ha]
    change (Finsupp.single a 1 + setMonomial s : Fin n →₀ ℕ) i = _
    rw [Finsupp.add_apply, ih]
    by_cases hia : i = a
    · subst hia; simp [ha]
    · simp [hia]

private theorem setMonomial_support (T : Finset (Fin n)) : (setMonomial T).support = T := by
  classical
  ext i
  rw [Finsupp.mem_support_iff, setMonomial_apply]
  split_ifs with h <;> simp [h]

private theorem setMonomial_degree (T : Finset (Fin n)) : (setMonomial T).degree = T.card := by
  classical
  change ∑ i ∈ (setMonomial T).support, setMonomial T i = T.card
  rw [setMonomial_support, Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun i hi => by rw [setMonomial_apply, ite_eq_left hi]

private theorem setMonomial_eq_of_isMultilinear {d : Fin n →₀ ℕ} (hml : ∀ i, d i ≤ 1) :
    setMonomial d.support = d := by
  ext i
  rw [setMonomial_apply]
  by_cases hi : i ∈ d.support
  · rw [ite_eq_left hi]
    have hpos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hle := hml i
    omega
  · rw [ite_eq_right hi]
    exact (Finsupp.notMem_support_iff.mp hi).symm

/-- Every homogeneous multilinear polynomial of degree `l + 1` in `Van[RFE_l^{l-1}]` satisfies the
Cauchy system `SatisfiesCauchySystem a l Finset.univ` (via the non-disjoint Zoom Lemma). -/
theorem cauchySystem_of_mem_rfeVanishingIdeal {a : Fin n → F} (ha : Function.Injective a)
    {l : ℕ} {q : MvPolynomial (Fin n) F}
    (hq_hom : q.IsHomogeneous (l + 1)) (hq_ml : IsMultilinear q)
    (hq_mem : q ∈ rfeVanishingIdeal a (l - 1) l) :
    SatisfiesCauchySystem a l Finset.univ
      (fun T => if T.card = l + 1 then q.coeff (setMonomial T) else 0) := by
  classical
  refine ⟨fun T hT => ?_, fun S _ hScard z hz => ?_⟩
  · rcases hT with hcard | hsub
    · exact ite_eq_right hcard
    · exact absurd (Finset.subset_univ T) hsub
  · -- Apply `lemma13_zoom` with `K := S.erase z` (`|K| = l - 1`), `L := S` (`|L| = l`),
    -- and `mStar := setMonomial S`.
    let K := S.erase z
    let L := S
    have hKL : K ∪ L = S := Finset.union_eq_right.mpr (Finset.erase_subset z S)
    have hK_sdiff_L : K \ L = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (Finset.erase_subset z S)
    have hL_sdiff_K : L \ K = {z} := by
      ext x; simp only [K, L, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, not_and]
      constructor
      · rintro ⟨hxS, h⟩; by_contra hxz; exact h hxz hxS
      · rintro rfl; exact ⟨hz, fun h _ => h rfl⟩
    have hunm : IsUnminored K L (setMonomial S) q := by
      refine ⟨fun i hi => by rw [hKL] at hi; rw [setMonomial_apply, ite_eq_right hi],
        fun d hd => ?_⟩
      have hd_ml : ∀ i, d i ≤ 1 := fun i => (MvPolynomial.degreeOf_le_iff.mp (hq_ml i)) d hd
      by_cases hall : ∀ i ∈ S, 1 ≤ d i
      · left
        intro i hi
        rw [hKL] at hi
        rw [setMonomial_apply, ite_eq_left hi]
        have h1 := hd_ml i
        have h2 := hall i hi
        omega
      · right; right
        push Not at hall
        rcases hall with ⟨i, hiS, hlt⟩
        exact ⟨i, hiS, by rw [setMonomial_apply, ite_eq_left hiS]; exact hlt⟩
    have hcardK : K.card = l - 1 := by rw [Finset.card_erase_of_mem hz, hScard]
    have heval0 : MvPolynomial.eval (zoomPoint a K L 1) (proj (K ∪ L) (setMonomial S) q) = 0 := by
      by_contra hne
      have hhit := lemma13_zoom ha hunm hne
      rw [hcardK, hScard] at hhit
      exact hhit hq_mem
    -- Compute `MvPolynomial.eval (zoomPoint a K L 1) (proj S (setMonomial S) q)`.
    have hzp : ∀ i : Fin n, zoomPoint a K L 1 i = (a i - a z)⁻¹ := fun i => by
      simp only [zoomPoint_apply, hK_sdiff_L, hL_sdiff_K, Finset.prod_empty, Finset.prod_singleton,
        mul_one, one_div]
    rw [hKL] at heval0
    have hproj_eval : MvPolynomial.eval (zoomPoint a K L 1) (proj S (setMonomial S) q) =
        ∑ i ∈ Finset.univ \ S,
          (if (insert i S).card = l + 1 then q.coeff (setMonomial (insert i S)) else 0) /
            (a i - a z) := by
      rw [MvPolynomial.eval_eq]
      have hcoeff_proj : ∀ m : Fin n →₀ ℕ,
          (proj S (setMonomial S) q).coeff m =
            if (∀ i ∈ S, m i = 0) then q.coeff (m + setMonomial S) else 0 := fun m => by
        simp only [proj_eq_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        by_cases hmS : ∀ i ∈ S, m i = 0
        · rw [ite_eq_left hmS]
          have hadd_eq : ∀ d : Fin n →₀ ℕ,
              (∀ i ∈ S, d i = setMonomial S i) →
              (Finsupp.filter (fun i => i ∉ S) d = m ↔ d = m + setMonomial S) := fun d hd => by
            constructor
            · intro h
              ext i
              rw [Finsupp.add_apply]
              by_cases hi : i ∈ S
              · rw [hmS i hi, zero_add, hd i hi]
              · have := congrArg (fun f : Fin n →₀ ℕ => f i) h
                rw [Finsupp.filter_apply_pos (fun x => x ∉ S) d hi] at this
                rw [this, setMonomial_apply, ite_eq_right hi, add_zero]
            · intro h
              ext i
              by_cases hi : i ∈ S
              · rw [Finsupp.filter_apply_neg (fun x => x ∉ S) d (not_not.mpr hi), hmS i hi]
              · rw [Finsupp.filter_apply_pos (fun x => x ∉ S) d hi, h, Finsupp.add_apply,
                  setMonomial_apply, ite_eq_right hi, add_zero]
          by_cases hsupp : m + setMonomial S ∈ q.support
          · have hfilt : m + setMonomial S ∈
                q.support.filter (fun d => ∀ i ∈ S, d i = setMonomial S i) :=
              Finset.mem_filter.mpr ⟨hsupp, fun i hi => by
                rw [Finsupp.add_apply, hmS i hi, zero_add]⟩
            rw [Finset.sum_eq_single (m + setMonomial S)]
            · rw [ite_eq_left ((hadd_eq _ (Finset.mem_filter.mp hfilt).2).mpr rfl)]
            · intro d hd hne
              rw [ite_eq_right fun h => hne ((hadd_eq d (Finset.mem_filter.mp hd).2).mp h)]
            · intro hnot; exact absurd hfilt hnot
          · rw [MvPolynomial.notMem_support_iff.mp hsupp]
            exact Finset.sum_eq_zero fun d hd =>
              ite_eq_right fun h => hsupp ((hadd_eq d (Finset.mem_filter.mp hd).2).mp h ▸
                (Finset.mem_filter.mp hd).1)
        · rw [ite_eq_right hmS]
          refine Finset.sum_eq_zero fun d _ => ite_eq_right fun h => hmS fun i hi => by
            rw [← h, Finsupp.filter_apply_neg (fun x => x ∉ S) d (not_not.mpr hi)]
      have hsupp_sub : (proj S (setMonomial S) q).support ⊆
          (Finset.univ \ S).image (fun i => Finsupp.single i 1) := by
        intro m hm
        have hc := MvPolynomial.mem_support_iff.mp hm
        rw [hcoeff_proj] at hc
        split_ifs at hc with hmS
        · have hdeg : (m + setMonomial S).degree = l + 1 := by
            have := hq_hom hc
            simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one,
              Finsupp.degree_apply] using this
          have hdeg_add : (m + setMonomial S).degree = m.degree + (setMonomial S).degree := by
            have hdeq : ∀ f : Fin n →₀ ℕ, f.degree = ∑ i : Fin n, f i := fun f =>
              Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
                Finsupp.notMem_support_iff.mp hi
            rw [hdeq, hdeq, hdeq, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => Finsupp.add_apply _ _ i
          rw [hdeg_add, setMonomial_degree, hScard] at hdeg
          have hmdeg : m.degree = 1 := by omega
          have hmne : m ≠ 0 := fun h0 => by
            rw [h0] at hmdeg; exact absurd hmdeg (by simp [Finsupp.degree])
          rcases Finsupp.support_nonempty_iff.mpr hmne with ⟨i, hi⟩
          have hmi1 : m i = 1 := by
            have hpos : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
            have hle : m i ≤ m.degree :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
            omega
          have hm_single : m = Finsupp.single i 1 := by
            ext j
            by_cases hji : j = i
            · subst hji; rw [hmi1, Finsupp.single_eq_same]
            · rw [Finsupp.single_eq_of_ne hji]
              by_contra hne0
              have hj : j ∈ m.support := Finsupp.mem_support_iff.mpr hne0
              have hle2 : m i + m j ≤ m.degree := by
                have hpair : ({i, j} : Finset (Fin n)) ⊆ m.support := by
                  intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
                  · exact hi
                  · rw [Finset.mem_singleton.mp hx]; exact hj
                have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => m x) hpair
                  fun _ _ _ => Nat.zero_le _
                rw [Finset.sum_pair (Ne.symm hji)] at hsum
                exact hsum
              omega
          have hiS : i ∉ S := fun hiS => by
            have := hmS i hiS; omega
          exact Finset.mem_image.mpr
            ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩, hm_single.symm⟩
        · exact absurd rfl hc
      rw [Finset.sum_subset hsupp_sub fun m _ hm => by
        rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]]
      rw [Finset.sum_image fun i _ j _ h => by
        by_contra hne
        have := congrArg (fun f : Fin n →₀ ℕ => f i) h
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at this
        exact one_ne_zero this]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      have hcard_ins : (insert i S).card = l + 1 := by
        rw [Finset.card_insert_of_notMem hiS, hScard]
      have hsingle_add : Finsupp.single i 1 + setMonomial S = setMonomial (insert i S) := by
        rw [setMonomial, setMonomial, Finset.sum_insert hiS]
      rw [hcoeff_proj,
        ite_eq_left (fun j hj => Finsupp.single_eq_of_ne fun (h : j = i) => hiS (h ▸ hj)),
        hsingle_add, ite_eq_left hcard_ins]
      have hprod_single : (∏ j ∈ (Finsupp.single i 1).support,
          zoomPoint a K L 1 j ^ (Finsupp.single i 1) j) = (a i - a z)⁻¹ := by
        have hsupp : (Finsupp.single i 1).support = {i} := by
          ext j; simp [eq_comm]
        rw [hsupp, Finset.prod_singleton, Finsupp.single_eq_same, pow_one, hzp i]
      rw [hprod_single, div_eq_mul_inv]
    rw [← hproj_eval]
    exact heval0

/-- Rescaling variables preserves `IsROABP w δ`. -/
theorem isROABP_rescaleHom {w δ : ℕ} {p : MvPolynomial (Fin n) F}
    (hp : IsROABP w δ p) (c : Fin n → F) : IsROABP w δ (rescaleHom c p) := by
  rcases hp with ⟨π, M, s, t, hnd, hdeg, rfl⟩
  let M' : Fin n → Matrix (Fin w) (Fin w) F[X] := fun i =>
    (M i).map fun q => q.comp (Polynomial.C (c i) * Polynomial.X)
  refine ⟨π, M', s, t, hnd, fun i u v => ?_, ?_⟩
  · simp only [M', Matrix.map_apply]
    have hdeg1 : (Polynomial.C (c i) * Polynomial.X).natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_C, Polynomial.natDegree_X])
    exact (Polynomial.natDegree_comp_le).trans
      ((Nat.mul_le_mul_left _ hdeg1).trans (by simpa using hdeg i u v))
  · have hmat : (rescaleHom c).toRingHom.mapMatrix (roabpProd M π) = roabpProd M' π := by
      rw [roabpProd, roabpProd, map_list_prod, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
      ext u v
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, M', Function.comp_apply]
      induction M i u v using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => simp [Polynomial.add_comp, map_add, h₁, h₂]
      | monomial e r =>
        simp only [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Polynomial.monomial_comp,
          map_mul, map_pow, rescaleHom_apply, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          Polynomial.aeval_C, Polynomial.aeval_X]
    exact congrFun (congrFun hmat s) t

/-- **Block Rank Sum Bound for ROABPs**: for any polynomial `p₁ = roabpProd M π s₀ t₀` with
`p₁ ∈ Van[RFE_l^{l-1}]`, at every prefix/suffix split `(X, Y)` of `π`, the sum of
ranks of the degree-`(l + 1)` blocks of `p₁` is at most the ROABP width `w`. -/
private theorem roabp_blockRank_sum_le {a : Fin n → F} (ha : Function.Injective a) {l w : ℕ}
    {π : List (Fin n)} (hnd : π.Nodup)
    (M : Fin n → Matrix (Fin w) (Fin w) F[X]) (s₀ t₀ : Fin w)
    (hvan : roabpProd M π s₀ t₀ ∈ rfeVanishingIdeal a (l - 1) l)
    (t : ℕ) :
    let X := (π.take t).toFinset
    let Y := (π.drop t).toFinset
    let qFun : Finset (Fin n) → F := fun T =>
      if T.card = l + 1 then (roabpProd M π s₀ t₀).coeff (setMonomial T) else 0
    ∑ k ∈ Finset.range (l + 2), blockRank qFun X Y l k ≤ w := by
  classical
  intro X Y qFun
  have hdisj : Disjoint X Y := by
    refine Finset.disjoint_left.mpr fun x hxX hxY => ?_
    rw [List.mem_toFinset] at hxX hxY
    have hsplit : π.take t ++ π.drop t = π := List.take_append_drop t π
    rw [← hsplit, List.nodup_append] at hnd
    exact hnd.2.2 x hxX x hxY rfl
  -- Define left row vectors `rVec A ∈ Fin w → F` and right column vectors `cVec B ∈ Fin w → F`.
  let rVec : Finset (Fin n) → (Fin w → F) := fun A u =>
    ((π.take t).map fun i => layerCoeff M i (if i ∈ A then 1 else 0)).prod s₀ u
  let cVec : Finset (Fin n) → (Fin w → F) := fun B u =>
    ((π.drop t).map fun i => layerCoeff M i (if i ∈ B then 1 else 0)).prod u t₀
  have hpair : ∀ (A B : Finset (Fin n)), A ⊆ X → B ⊆ Y →
      dotProduct (rVec A) (cVec B) = (roabpProd M π s₀ t₀).coeff (setMonomial (A ∪ B)) := by
    intro A B hAX hBY
    have hsupp_in : ∀ i ∉ π, setMonomial (A ∪ B) i = 0 := fun i hi => by
      rw [setMonomial_apply, ite_eq_right]
      intro hmem
      apply hi
      rcases Finset.mem_union.mp hmem with hA | hB
      · exact List.mem_of_mem_take (List.mem_toFinset.mp (hAX hA))
      · exact List.mem_of_mem_drop (List.mem_toFinset.mp (hBY hB))
    rw [coeff_roabpProd M hnd (setMonomial (A ∪ B)) hsupp_in s₀ t₀]
    conv_rhs => rw [← List.take_append_drop t π]
    rw [List.map_append, List.prod_append, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hLmap : (π.take t).map (fun i => layerCoeff M i (setMonomial (A ∪ B) i)) =
        (π.take t).map (fun i => layerCoeff M i (if i ∈ A then 1 else 0)) :=
      List.map_congr_left fun i hi => by
        have hiX : i ∈ X := List.mem_toFinset.mpr hi
        have hiB : i ∉ B := fun h => Finset.disjoint_left.mp hdisj hiX (hBY h)
        rw [setMonomial_apply]
        by_cases hiA : i ∈ A <;> simp [hiA, hiB]
    have hRmap : (π.drop t).map (fun i => layerCoeff M i (setMonomial (A ∪ B) i)) =
        (π.drop t).map (fun i => layerCoeff M i (if i ∈ B then 1 else 0)) :=
      List.map_congr_left fun i hi => by
        have hiY : i ∈ Y := List.mem_toFinset.mpr hi
        have hiA : i ∉ A := fun h => Finset.disjoint_right.mp hdisj hiY (hAX h)
        rw [setMonomial_apply]
        by_cases hiB : i ∈ B <;> simp [hiA, hiB]
    rw [hLmap, hRmap]
  -- Define `U k = span { rVec A | A ∈ X.powersetCard k } ≤ (Fin w → F)` and filtration `Filt m`.
  let U : ℕ → Submodule F (Fin w → F) := fun k =>
    Submodule.span F (Set.range fun A : {A : Finset (Fin n) // A ∈ X.powersetCard k} => rVec A.1)
  let Filt : ℕ → Submodule F (Fin w → F) := fun m =>
    (Finset.range m).sup U
  -- For each `k ≤ l + 1`, define `ψ k : (Fin w → F) →ₗ[F] (Y.powersetCard (l + 1 - k) → F)`.
  let ψ : ∀ k : ℕ, (Fin w → F) →ₗ[F]
      ({B : Finset (Fin n) // B ∈ Y.powersetCard (l + 1 - k)} → F) := fun k =>
    { toFun := fun v B => dotProduct v (cVec B.1)
      map_add' := fun v₁ v₂ => funext fun B => add_dotProduct v₁ v₂ (cVec B.1)
      map_smul' := fun r v => funext fun B => smul_dotProduct r v (cVec B.1) }
  -- Step A: `Filt k ≤ ker (ψ k)` because `j < k` gives `|A ∪ B| = j + (l + 1 - k) < l + 1`.
  have hFilt_ker : ∀ k ≤ l + 1, Filt k ≤ LinearMap.ker (ψ k) := by
    intro k hk
    simp only [Filt, Finset.sup_le_iff]
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    rw [Submodule.span_le]
    rintro _ ⟨A, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    ext B
    have hAX : A.1 ⊆ X := (Finset.mem_powersetCard.mp A.2).1
    have hBY : B.1 ⊆ Y := (Finset.mem_powersetCard.mp B.2).1
    have hcard : (A.1 ∪ B.1).card < l + 1 := by
      rw [Finset.card_union_of_disjoint (hdisj.mono hAX hBY),
        (Finset.mem_powersetCard.mp A.2).2, (Finset.mem_powersetCard.mp B.2).2]
      omega
    change dotProduct (rVec A.1) (cVec B.1) = 0
    rw [hpair A.1 B.1 hAX hBY]
    by_contra hne
    have hsupp := rfeVanishingIdeal_min_monomial_support ha hvan (setMonomial (A.1 ∪ B.1))
      (MvPolynomial.mem_support_iff.mpr hne)
    rw [setMonomial_support] at hsupp
    omega
  -- Step B: `blockRank qFun X Y l k ≤ finrank (range ((ψ k).domRestrict (Filt (k + 1))))`.
  have hrank_le : ∀ k ≤ l + 1,
      blockRank qFun X Y l k ≤
        Module.finrank F (LinearMap.range ((ψ k).domRestrict (Filt (k + 1)))) := by
    intro k hk
    rw [blockRank_eq_rank, ← Matrix.rank_transpose, Matrix.rank]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨wVec, rfl⟩
    let v : Fin w → F :=
      ∑ A : {A : Finset (Fin n) // A ∈ X.powersetCard k}, wVec A • rVec A.1
    have hv : v ∈ Filt (k + 1) := by
      have hUle : U k ≤ Filt (k + 1) :=
        Finset.le_sup (f := U) (Finset.mem_range.mpr (Nat.lt_succ_self k))
      exact hUle (Submodule.sum_mem _ fun A _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, rfl⟩))
    refine ⟨⟨v, hv⟩, ?_⟩
    ext B
    simp only [LinearMap.domRestrict_apply, ψ, LinearMap.coe_mk, AddHom.coe_mk, v,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, blockMatrix_apply,
      qFun]
    have hLHS :
        ∑ u : Fin w,
            (∑ A : {A : Finset (Fin n) // A ∈ X.powersetCard k}, wVec A • rVec A.1) u *
              cVec B.1 u =
          ∑ A : {A : Finset (Fin n) // A ∈ X.powersetCard k},
            wVec A * dotProduct (rVec A.1) (cVec B.1) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hLHS]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hAX : A.1 ⊆ X := (Finset.mem_powersetCard.mp A.2).1
    have hBY : B.1 ⊆ Y := (Finset.mem_powersetCard.mp B.2).1
    have hcard : (A.1 ∪ B.1).card = l + 1 := by
      rw [Finset.card_union_of_disjoint (hdisj.mono hAX hBY),
        (Finset.mem_powersetCard.mp A.2).2, (Finset.mem_powersetCard.mp B.2).2]
      omega
    rw [hpair A.1 B.1 hAX hBY, ite_eq_left hcard, mul_comm]
  -- Step C: Telescoping via rank-nullity on `(ψ k).domRestrict (Filt (k + 1))`.
  have hstep : ∀ k ≤ l + 1,
      blockRank qFun X Y l k + Module.finrank F (Filt k) ≤ Module.finrank F (Filt (k + 1)) := by
    intro k hk
    have hrn := LinearMap.finrank_range_add_finrank_ker ((ψ k).domRestrict (Filt (k + 1)))
    have hFle : Filt k ≤ Filt (k + 1) :=
      Finset.sup_mono (Finset.range_mono (Nat.le_succ k))
    have hker_ge : Module.finrank F (Filt k) ≤
        Module.finrank F (LinearMap.ker ((ψ k).domRestrict (Filt (k + 1)))) := by
      let emb : Filt k →ₗ[F] LinearMap.ker ((ψ k).domRestrict (Filt (k + 1))) :=
        { toFun := fun x => ⟨⟨x.1, hFle x.2⟩, by
            rw [LinearMap.mem_ker, LinearMap.domRestrict_apply]
            exact LinearMap.mem_ker.mp (hFilt_ker k hk x.2)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective emb := fun x y h =>
        Subtype.ext (congrArg (fun z => z.1.1) h)
      exact LinearMap.finrank_le_finrank_of_injective hinj
    have hrk := hrank_le k hk
    omega
  have htelesc : ∀ m ≤ l + 2,
      ∑ k ∈ Finset.range m, blockRank qFun X Y l k ≤ Module.finrank F (Filt m) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ihm =>
      intro hm
      rw [Finset.sum_range_succ]
      have h1 := ihm (by omega)
      have h2 := hstep m (by omega)
      omega
  have hfin_le : Module.finrank F (Filt (l + 2)) ≤ w := by
    calc Module.finrank F (Filt (l + 2))
        ≤ Module.finrank F (Fin w → F) := Submodule.finrank_le _
      _ = w := by simp
  exact (htelesc (l + 2) le_rfl).trans hfin_le

/-! ### Section 2: Theorem 4 and ROABP width lower bounds -/

/-- **Theorem 4 (RFE form)**: For every `l ≥ 1`, `RFE_l^{l-1}` hits every polynomial `p` computed
by a width-`w` ROABP with `3 * w < l + 3` (i.e. `w < 1 + l / 3`) that contains a monomial of
degree at most `l + 1`. -/
theorem theorem4_rfe_hits_roabp {a : Fin n → F} (ha : Function.Injective a)
    {l w δ : ℕ} (hl : 1 ≤ l) (hw : 3 * w < l + 3) {p : MvPolynomial (Fin n) F}
    (hroabp : IsROABP w δ p) (hdeg : ∃ d ∈ p.support, d.degree ≤ l + 1) :
    rfeHits a (l - 1) l p := by
  classical
  intro hp_van
  rcases hroabp with ⟨π, M, s₀, t₀, hnd, _, rfl⟩
  have hw_pos : 1 ≤ w := by
    by_contra h0
    have hw0 : w = 0 := by omega
    subst hw0
    exact Fin.elim0 s₀
  -- Every monomial in `p` has support `≥ l + 1`, hence degree `≥ l + 1`.
  -- So `q := homogeneousComponent (l + 1) p` is nonzero, homogeneous of degree `l + 1`,
  -- multilinear, and in `Van[RFE_l^{l-1}]`.
  let q : MvPolynomial (Fin n) F := MvPolynomial.homogeneousComponent (l + 1) (roabpProd M π s₀ t₀)
  have hq_hom : q.IsHomogeneous (l + 1) := MvPolynomial.homogeneousComponent_isHomogeneous _ _
  have hq_mem : q ∈ rfeVanishingIdeal a (l - 1) l :=
    (prop15_mem_rfeVanishingIdeal_iff_homogeneousComponent a (l - 1) l _).mp hp_van (l + 1)
  have hq_ml : IsMultilinear q := by
    intro i
    rw [MvPolynomial.degreeOf_le_iff]
    intro d hd
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hd
    split_ifs at hd with hdeg_d
    · have hsupp := rfeVanishingIdeal_min_monomial_support ha hp_van d
        (MvPolynomial.mem_support_iff.mpr hd)
      have hcard_le : d.support.card ≤ d.degree := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun j hj => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      by_cases hi : i ∈ d.support
      · have hsum_er := Finset.add_sum_erase d.support (fun j => d j) hi
        have hge_er : (d.support.erase i).card ≤ ∑ j ∈ d.support.erase i, d j := by
          rw [Finset.card_eq_sum_ones]
          exact Finset.sum_le_sum fun j hj =>
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_of_mem_erase hj))
        rw [Finset.card_erase_of_mem hi] at hge_er
        change ∑ j ∈ d.support, d j = l + 1 at hdeg_d
        omega
      · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le 1
    · exact absurd rfl hd
  -- `q` is nonzero (the degree-`≤ l + 1` monomial of `p` has degree exactly `l + 1`).
  have hq_ne_T : ∃ T : Finset (Fin n), T.card = l + 1 ∧ T ⊆ π.toFinset ∧
      (roabpProd M π s₀ t₀).coeff (setMonomial T) ≠ 0 := by
    rcases hdeg with ⟨d, hd_supp, hd_le⟩
    have hsupp := rfeVanishingIdeal_min_monomial_support ha hp_van d hd_supp
    have hcard_le : d.support.card ≤ d.degree := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun j hj => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    have hdeg_eq : d.degree = l + 1 := by omega
    have hcard_eq : d.support.card = l + 1 := by omega
    have hd_ml : ∀ i, d i ≤ 1 := fun i => by
      by_cases hi : i ∈ d.support
      · have hsum_er := Finset.add_sum_erase d.support (fun j => d j) hi
        have hge_er : (d.support.erase i).card ≤ ∑ j ∈ d.support.erase i, d j := by
          rw [Finset.card_eq_sum_ones]
          exact Finset.sum_le_sum fun j hj =>
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_of_mem_erase hj))
        rw [Finset.card_erase_of_mem hi] at hge_er
        change ∑ j ∈ d.support, d j = l + 1 at hdeg_eq
        omega
      · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le 1
    have hd_sub : d.support ⊆ π.toFinset := fun i hi => by
      rw [List.mem_toFinset]
      by_contra hnot
      exact MvPolynomial.mem_support_iff.mp hd_supp
        (coeff_roabpProd_eq_zero M π hnot (Finsupp.mem_support_iff.mp hi) s₀ t₀)
    refine ⟨d.support, hcard_eq, hd_sub, ?_⟩
    rw [setMonomial_eq_of_isMultilinear hd_ml]
    exact MvPolynomial.mem_support_iff.mp hd_supp
  -- Define `qFun` and show it satisfies `SatisfiesCauchySystem a l π.toFinset qFun`.
  let qFun : Finset (Fin n) → F := fun T =>
    if T.card = l + 1 then (roabpProd M π s₀ t₀).coeff (setMonomial T) else 0
  have hqFun_eq : qFun = fun T => if T.card = l + 1 then q.coeff (setMonomial T) else 0 := by
    ext T
    simp only [qFun, q, MvPolynomial.coeff_homogeneousComponent, setMonomial_degree]
    split_ifs <;> rfl
  have hcs_univ := cauchySystem_of_mem_rfeVanishingIdeal ha hq_hom hq_ml hq_mem
  rw [← hqFun_eq] at hcs_univ
  have hqFun_out : ∀ T, ¬ T ⊆ π.toFinset → qFun T = 0 := fun T hnot => by
    simp only [qFun]
    split_ifs
    · have hex : ∃ i ∈ T, i ∉ π := by
        by_contra hnone; push Not at hnone
        exact hnot fun i hi => List.mem_toFinset.mpr (hnone i hi)
      rcases hex with ⟨i, hiT, hiπ⟩
      exact coeff_roabpProd_eq_zero M π hiπ
        (by rw [setMonomial_apply, ite_eq_left hiT]; exact one_ne_zero) s₀ t₀
    · rfl
  have hcs_π : SatisfiesCauchySystem a l π.toFinset qFun := by
    refine ⟨fun T hT => ?_, fun S hS hScard z hz => ?_⟩
    · rcases hT with hcard | hsub
      · exact hcs_univ.1 T (Or.inl hcard)
      · exact hqFun_out T hsub
    · have h := hcs_univ.2 S (Finset.subset_univ S) hScard z hz
      rw [← h]
      refine Finset.sum_subset (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl)
        fun i hiU hi => ?_
      have hiπ : i ∉ π.toFinset := fun h =>
        hi (Finset.mem_sdiff.mpr ⟨h, (Finset.mem_sdiff.mp hiU).2⟩)
      have hnot_sub : ¬ insert i S ⊆ π.toFinset := fun h => hiπ (h (Finset.mem_insert_self i S))
      rw [hqFun_out (insert i S) hnot_sub, zero_div]
  -- For every cut `t ≤ π.length`, track `maxBlock t = max { k ≤ l + 1 | M_k(t) ≠ 0 }`.
  let Xof : ℕ → Finset (Fin n) := fun t => (π.take t).toFinset
  let Yof : ℕ → Finset (Fin n) := fun t => (π.drop t).toFinset
  have hXY_union : ∀ t, Xof t ∪ Yof t = π.toFinset := fun t => by
    ext x; simp only [Xof, Yof, Finset.mem_union, List.mem_toFinset]
    conv_rhs => rw [← List.take_append_drop t π]
    exact List.mem_append.symm
  have hXY_disj : ∀ t, Disjoint (Xof t) (Yof t) := fun t => by
    refine Finset.disjoint_left.mpr fun x hxX hxY => ?_
    rw [List.mem_toFinset] at hxX hxY
    have hsplit : π.take t ++ π.drop t = π := List.take_append_drop t π
    rw [← hsplit, List.nodup_append] at hnd
    exact hnd.2.2 x hxX x hxY rfl
  let nonzBlocks : ℕ → Finset ℕ := fun t =>
    (Finset.range (l + 2)).filter fun k => blockMatrix qFun (Xof t) (Yof t) l k ≠ 0
  have hnonz_ne : ∀ t, (nonzBlocks t).Nonempty := fun t => by
    rcases hq_ne_T with ⟨T, hTcard, hTsub, hTne⟩
    let k := (T ∩ Xof t).card
    have hTX : T ∩ Xof t ∈ (Xof t).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩
    have hpart : (T ∩ Xof t).card + (T ∩ Yof t).card = T.card := by
      rw [← Finset.card_union_of_disjoint
        ((hXY_disj t).mono Finset.inter_subset_right Finset.inter_subset_right)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        rcases Finset.mem_union.mp (hXY_union t ▸ hTsub hx) with hX | hY
        · exact Or.inl ⟨hx, hX⟩
        · exact Or.inr ⟨hx, hY⟩
    have hk_le : k ≤ l + 1 := by omega
    have hTY : T ∩ Yof t ∈ (Yof t).powersetCard (l + 1 - k) :=
      Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by omega⟩
    have hunionT : (T ∩ Xof t) ∪ (T ∩ Yof t) = T := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        rcases Finset.mem_union.mp (hXY_union t ▸ hTsub hx) with hX | hY
        · exact Or.inl ⟨hx, hX⟩
        · exact Or.inr ⟨hx, hY⟩
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun h0 => ?_⟩⟩
    have hent := congrFun (congrFun h0 ⟨_, hTX⟩) ⟨_, hTY⟩
    simp only [blockMatrix_apply, Matrix.zero_apply, hunionT, qFun,
      ite_eq_left hTcard] at hent
    exact hTne hent
  let maxBlock : ℕ → ℕ := fun t => (nonzBlocks t).max' (hnonz_ne t)
  have hmax0 : maxBlock 0 = 0 := by
    have hmem := Finset.max'_mem (nonzBlocks 0) (hnonz_ne 0)
    have hne0 := (Finset.mem_filter.mp hmem).2
    by_contra hpos
    apply hne0
    ext A B
    have hAcard : A.1.card = maxBlock 0 := (Finset.mem_powersetCard.mp A.2).2
    have hAsub : A.1 ⊆ ∅ := by simpa [Xof] using (Finset.mem_powersetCard.mp A.2).1
    have hA0 : A.1 = ∅ := Finset.subset_empty.mp hAsub
    rw [hA0, Finset.card_empty] at hAcard
    exact False.elim (hpos hAcard.symm)
  have hmaxEnd : maxBlock π.length = l + 1 := by
    have hmem := Finset.max'_mem (nonzBlocks π.length) (hnonz_ne π.length)
    have hlt : maxBlock π.length < l + 2 := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
    have hneE := (Finset.mem_filter.mp hmem).2
    by_contra hne
    apply hneE
    ext A B
    have hBcard : B.1.card = l + 1 - maxBlock π.length := (Finset.mem_powersetCard.mp B.2).2
    have hBsub : B.1 ⊆ ∅ := by simpa [Yof] using (Finset.mem_powersetCard.mp B.2).1
    have hB0 : B.1 = ∅ := Finset.subset_empty.mp hBsub
    rw [hB0, Finset.card_empty] at hBcard
    exact False.elim (by omega)
  -- `maxBlock (t + 1) ≤ maxBlock t + 1`: moving 1 element increases `|T ∩ X|` by at most 1.
  have hmax_step : ∀ t, maxBlock (t + 1) ≤ maxBlock t + 1 := by
    intro t
    have hmem := Finset.max'_mem (nonzBlocks (t + 1)) (hnonz_ne (t + 1))
    have hne1 := (Finset.mem_filter.mp hmem).2
    have hexAB : ∃ A B, blockMatrix qFun (Xof (t + 1)) (Yof (t + 1)) l
        (maxBlock (t + 1)) A B ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hne1 (Matrix.ext fun A B => hnone A B)
    rcases hexAB with ⟨A, B, hAB⟩
    let T := A.1 ∪ B.1
    have hAX : A.1 ⊆ Xof (t + 1) := (Finset.mem_powersetCard.mp A.2).1
    have hBY : B.1 ⊆ Yof (t + 1) := (Finset.mem_powersetCard.mp B.2).1
    have hTcard : T.card = l + 1 := by
      rw [Finset.card_union_of_disjoint ((hXY_disj (t + 1)).mono hAX hBY),
        (Finset.mem_powersetCard.mp A.2).2, (Finset.mem_powersetCard.mp B.2).2]
      have hlt : maxBlock (t + 1) < l + 2 := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
      omega
    have hTsub : T ⊆ π.toFinset := (Finset.union_subset_union hAX hBY).trans
      (le_of_eq (hXY_union (t + 1)))
    have hXdiff_card : (Xof (t + 1) \ Xof t).card ≤ 1 := by
      by_cases ht : t < π.length
      · have htake : π.take (t + 1) = π.take t ++ [π[t]] := List.take_succ_eq_append_getElem ht
        have hsub : Xof (t + 1) \ Xof t ⊆ {π[t]} := fun x hx => by
          dsimp only [Xof] at hx
          rw [Finset.mem_sdiff, List.mem_toFinset, List.mem_toFinset, htake,
            List.mem_append, List.mem_singleton] at hx
          exact Finset.mem_singleton.mpr (hx.1.resolve_left hx.2)
        exact (Finset.card_le_card hsub).trans (by simp)
      · have htake : π.take (t + 1) = π.take t := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        simp [Xof, htake]
    let k' := (T ∩ Xof t).card
    have hcard_step : A.1.card ≤ k' + 1 := by
      have hsub : A.1 ⊆ (T ∩ Xof t) ∪ (Xof (t + 1) \ Xof t) := fun x hx => by
        by_cases hxt : x ∈ Xof t
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx, hxt⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hAX hx, hxt⟩)
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hXdiff_card _))
    have hk'_mem : k' ∈ nonzBlocks t := by
      have hTX : T ∩ Xof t ∈ (Xof t).powersetCard k' :=
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩
      have hpart : (T ∩ Xof t).card + (T ∩ Yof t).card = T.card := by
        rw [← Finset.card_union_of_disjoint
          ((hXY_disj t).mono Finset.inter_subset_right Finset.inter_subset_right)]
        congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          rcases Finset.mem_union.mp (hXY_union t ▸ hTsub hx) with hX | hY
          · exact Or.inl ⟨hx, hX⟩
          · exact Or.inr ⟨hx, hY⟩
      have hk'_le : k' ≤ l + 1 := by omega
      have hTY : T ∩ Yof t ∈ (Yof t).powersetCard (l + 1 - k') :=
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by omega⟩
      have hunionT : (T ∩ Xof t) ∪ (T ∩ Yof t) = T := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          rcases Finset.mem_union.mp (hXY_union t ▸ hTsub hx) with hX | hY
          · exact Or.inl ⟨hx, hX⟩
          · exact Or.inr ⟨hx, hY⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun h0 => ?_⟩
      have hent := congrFun (congrFun h0 ⟨_, hTX⟩) ⟨_, hTY⟩
      simp only [blockMatrix_apply, Matrix.zero_apply, hunionT] at hent
      exact hAB hent
    have hk'_le_max : k' ≤ maxBlock t := Finset.le_max' (nonzBlocks t) k' hk'_mem
    have hAcard : A.1.card = maxBlock (t + 1) := (Finset.mem_powersetCard.mp A.2).2
    omega
  -- Discrete intermediate value theorem: find `t* ≤ π.length` with `maxBlock t* = 2 * w - 1`.
  have htarget_le : 2 * w - 1 ≤ l + 1 := by omega
  have hex_cut : ∀ m, m ≤ π.length → 2 * w - 1 ≤ maxBlock m →
      ∃ t ≤ m, maxBlock t = 2 * w - 1 := by
    intro m
    induction m with
    | zero =>
      intro _ hge; rw [hmax0] at hge; omega
    | succ m ihm =>
      intro hm hge
      by_cases hle : 2 * w - 1 ≤ maxBlock m
      · rcases ihm (by omega) hle with ⟨t, htm, ht⟩
        exact ⟨t, by omega, ht⟩
      · have hst := hmax_step m
        exact ⟨m + 1, le_rfl, by omega⟩
  rcases hex_cut π.length le_rfl (hmaxEnd ▸ htarget_le) with ⟨tStar, _, htStar⟩
  -- At cut `tStar`, let `b₀ := 2 * w - 1`, and let `a₀` be the start of the contiguous run
  -- ending at `b₀`.
  let b₀ := 2 * w - 1
  let X := Xof tStar
  let Y := Yof tStar
  have hdisj : Disjoint X Y := hXY_disj tStar
  have hcs_XY : SatisfiesCauchySystem a l (X ∪ Y) qFun := by rwa [hXY_union tStar]
  have hrank_sum : ∑ k ∈ Finset.range (l + 2), blockRank qFun X Y l k ≤ w :=
    roabp_blockRank_sum_le ha hnd M s₀ t₀ hp_van tStar
  have hb₀_ne : blockMatrix qFun X Y l b₀ ≠ 0 := by
    have hmem := Finset.max'_mem (nonzBlocks tStar) (hnonz_ne tStar)
    rw [show (nonzBlocks tStar).max' (hnonz_ne tStar) = b₀ from htStar] at hmem
    exact (Finset.mem_filter.mp hmem).2
  have hgt_zero : ∀ k ≤ l + 1, b₀ < k → blockMatrix qFun X Y l k = 0 := fun k hkl hgt => by
    by_contra hne
    have hmem : k ∈ nonzBlocks tStar :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
    have hle := Finset.le_max' (nonzBlocks tStar) k hmem
    change k ≤ maxBlock tStar at hle
    omega
  -- Find the largest `k₀ < b₀` with `M_{k₀} = 0`; since `∑ rank ≤ w` and `b₀ = 2 * w - 1`,
  -- such `k₀` exists with `w - 1 ≤ k₀ < b₀`!
  let zerosBelow := (Finset.range b₀).filter fun k => blockMatrix qFun X Y l k = 0
  have hzeros_ne : zerosBelow.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ k ∈ Finset.Icc (b₀ - w) b₀, 1 ≤ blockRank qFun X Y l k := fun k hk => by
      have h2 := (Finset.mem_Icc.mp hk).2
      rcases lt_or_eq_of_le h2 with hlt | rfl
      · have hne : blockMatrix qFun X Y l k ≠ 0 := fun h0 => by
          have : k ∈ zerosBelow := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, h0⟩
          rw [hemp] at this; exact Finset.notMem_empty k this
        exact Nat.pos_of_ne_zero fun h => hne ((blockRank_eq_zero_iff _ _ _ _ _).mp h)
      · exact Nat.pos_of_ne_zero fun h => hb₀_ne ((blockRank_eq_zero_iff _ _ _ _ _).mp h)
    have hcard_le : (Finset.Icc (b₀ - w) b₀).card ≤
        ∑ k ∈ Finset.Icc (b₀ - w) b₀, blockRank qFun X Y l k := by
      rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum hall
    have hsub : Finset.Icc (b₀ - w) b₀ ⊆ Finset.range (l + 2) := fun k hk =>
      Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
    have hsum_le := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _).trans
      hrank_sum
    rw [Nat.card_Icc] at hcard_le
    omega
  let k₀ := zerosBelow.max' hzeros_ne
  have hk₀_mem : k₀ ∈ zerosBelow := Finset.max'_mem zerosBelow hzeros_ne
  have hk₀_lt : k₀ < b₀ := Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1
  have hk₀_zero : blockMatrix qFun X Y l k₀ = 0 := (Finset.mem_filter.mp hk₀_mem).2
  let a₀ := k₀ + 1
  have hall_run : ∀ k ∈ Finset.Icc a₀ b₀, blockMatrix qFun X Y l k ≠ 0 := fun k hk => by
    have h1 := (Finset.mem_Icc.mp hk).1
    have h2 := (Finset.mem_Icc.mp hk).2
    rcases lt_or_eq_of_le h2 with hlt | rfl
    · intro h0
      have hmem : k ∈ zerosBelow := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, h0⟩
      have hle := Finset.le_max' zerosBelow k hmem
      omega
    · exact hb₀_ne
  have ha₀_ge : w ≤ a₀ := by
    have hcard_le : (Finset.Icc a₀ b₀).card ≤ ∑ k ∈ Finset.Icc a₀ b₀, blockRank qFun X Y l k := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun k hk =>
        Nat.pos_of_ne_zero fun h => hall_run k hk ((blockRank_eq_zero_iff _ _ _ _ _).mp h)
    have hsub : Finset.Icc a₀ b₀ ⊆ Finset.range (l + 2) := fun k hk =>
      Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
    have hsum_le := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _).trans
      hrank_sum
    rw [Nat.card_Icc] at hcard_le
    omega
  -- Truncate `qFun` from the right on `(Y, X)` at `l + 1 - k₀` (killing all blocks `≤ k₀`)!
  have hcs_swap : SatisfiesCauchySystem a l (Y ∪ X) qFun := by rwa [Finset.union_comm Y X]
  have hk₀_swap_zero : blockMatrix qFun Y X l (l + 1 - k₀) = 0 := by
    rwa [blockMatrix_swap_eq_zero_iff qFun X Y (by omega)]
  have htr := cauchySystem_truncate_left hdisj.symm hcs_swap (by omega : l + 1 - k₀ ≤ l + 1)
    hk₀_swap_zero
  dsimp only at htr
  let qRun : Finset (Fin n) → F := fun T => if (T ∩ Y).card < l + 1 - k₀ then qFun T else 0
  have hcs_run : SatisfiesCauchySystem a l (X ∪ Y) qRun := by
    have := htr.1; rwa [Finset.union_comm Y X] at this
  have hrun_rank : ∀ k ∈ Finset.Icc a₀ b₀, blockRank qRun X Y l k = blockRank qFun X Y l k := by
    intro k hk
    have hkl : k ≤ l + 1 := by have := (Finset.mem_Icc.mp hk).2; omega
    have hlt : l + 1 - k < l + 1 - k₀ := by have := (Finset.mem_Icc.mp hk).1; omega
    rw [← blockRank_swap qRun X Y hkl, ← blockRank_swap qFun X Y hkl, blockRank_eq_rank,
      blockRank_eq_rank, htr.2.1 (l + 1 - k) hlt]
  have hrun_out : ∀ k ≤ l + 1, (k < a₀ ∨ b₀ < k) → blockMatrix qRun X Y l k = 0 := by
    intro k hkl hk
    rcases hk with hlt | hgt
    · rw [← blockMatrix_swap_eq_zero_iff qRun X Y hkl]
      exact htr.2.2 (l + 1 - k) (by omega)
    · rw [← blockMatrix_swap_eq_zero_iff qRun X Y hkl, htr.2.1 (l + 1 - k) (by omega),
        blockMatrix_swap_eq_zero_iff qFun X Y hkl]
      exact hgt_zero k hkl hgt
  have hrun_ne : blockMatrix qRun X Y l b₀ ≠ 0 := fun h0 => by
    have hr0 : blockRank qRun X Y l b₀ = 0 := (blockRank_eq_zero_iff _ _ _ _ _).mpr h0
    rw [hrun_rank b₀ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩), blockRank_eq_zero_iff] at hr0
    exact hb₀_ne hr0
  have hrun_sum : ∑ k ∈ Finset.Icc a₀ b₀, blockRank qRun X Y l k ≤ w := by
    rw [Finset.sum_congr rfl hrun_rank]
    have hsub : Finset.Icc a₀ b₀ ⊆ Finset.range (l + 2) := fun k hk =>
      Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _).trans hrank_sum
  exact core_bipartite_rank_impossible ha w l a₀ b₀ X Y qRun hdisj hcs_run
    (by omega) (by omega) (by omega) hrun_out
    ⟨b₀, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hrun_ne⟩ hrun_sum ha₀_ge (by omega)

/-- **Theorem 4 (SV form)**: For every `l : ℕ`, `SV^l` hits every polynomial `p` computed by an
ROABP of width `w < 1 + l / 3` (i.e. `3 * w < l + 3`) that contains a monomial of degree at most
`l + 1`. -/
theorem theorem4_sv_hits_roabp {a : Fin n → F} (ha : Function.Injective a)
    {l w δ : ℕ} (hw : 3 * w < l + 3) {p : MvPolynomial (Fin n) F}
    (hroabp : IsROABP w δ p) (hdeg : ∃ d ∈ p.support, d.degree ≤ l + 1) :
    svHits a l p := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rcases hroabp with ⟨_, _, s₀, _, _, _, _⟩
    have hw0 : w = 0 := by omega
    subst hw0
    exact Fin.elim0 s₀
  · intro hp_van
    rw [lemma23_sv_iff_rfe ha hl p] at hp_van
    have hroabp' := isROABP_rescaleHom hroabp (svRescaleCoeff a)
    have hsc_ne : ∀ i : Fin n, svRescaleCoeff a i ≠ 0 := fun i => by
      rw [svRescaleCoeff_apply]
      exact inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (ha h).symm)
    have hdeg' : ∃ d ∈ (rescaleHom (svRescaleCoeff a) p).support, d.degree ≤ l + 1 := by
      rcases hdeg with ⟨d, hd, hle⟩
      refine ⟨d, MvPolynomial.mem_support_iff.mpr ?_, hle⟩
      have hcoeff : (rescaleHom (svRescaleCoeff a) p).coeff d =
          p.coeff d * ∏ i ∈ d.support, (svRescaleCoeff a i) ^ d i := by
        have h : rescaleHom (svRescaleCoeff a) p =
            ∑ m ∈ p.support, MvPolynomial.monomial m
              (p.coeff m * ∏ i ∈ m.support, (svRescaleCoeff a i) ^ m i) := by
          conv_lhs => rw [p.as_sum]
          rw [map_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [MvPolynomial.monomial_eq, map_mul, rescaleHom_apply, MvPolynomial.aeval_C,
            MvPolynomial.algebraMap_eq, Finsupp.prod, map_prod]
          have hprod : (∏ i ∈ m.support, rescaleHom (svRescaleCoeff a)
              ((MvPolynomial.X i : MvPolynomial (Fin n) F) ^ m i)) =
            MvPolynomial.C (∏ i ∈ m.support, svRescaleCoeff a i ^ m i) *
              ∏ i ∈ m.support, (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ m i := by
            simp only [map_pow, rescaleHom_X, mul_pow, Finset.prod_mul_distrib, map_prod]
          rw [hprod, ← mul_assoc, ← map_mul, MvPolynomial.monomial_eq, Finsupp.prod]
        rw [h, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single d]
        · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
        · intro m _ hne; rw [MvPolynomial.coeff_monomial, ite_eq_right hne]
        · intro hnot; exact absurd hd hnot
      rw [hcoeff]
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hd)
        (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hsc_ne i))
    exact theorem4_rfe_hits_roabp ha hl hw hroabp' hdeg' hp_van

/-- **Lower bound corollary (general)**: every ROABP computing a nonzero polynomial in
`Van[RFE_l^{l-1}]` that contains a monomial of degree at most `l + 1` has width `w ≥ 1 + l / 3`
(i.e. `l + 3 ≤ 3 * w`). -/
theorem roabp_width_lower_bound_of_mem_rfe {a : Fin n → F} (ha : Function.Injective a)
    {l w δ : ℕ} (hl : 1 ≤ l) {p : MvPolynomial (Fin n) F}
    (hp_mem : p ∈ rfeVanishingIdeal a (l - 1) l)
    (hdeg : ∃ d ∈ p.support, d.degree ≤ l + 1) (hroabp : IsROABP w δ p) :
    l + 3 ≤ 3 * w := by
  by_contra hlt
  push Not at hlt
  exact theorem4_rfe_hits_roabp ha hl hlt hroabp hdeg hp_mem

/-- **Lower bound corollary (`EVC_l^{l-1}`)**: every ROABP computing an injective instantiation of
`EVC_l^{l-1}` (`l ≥ 1`) has width at least `1 + l / 3` (`l + 3 ≤ 3 * w`). -/
theorem evc_roabp_width_lower_bound {a : Fin n → F} (ha : Function.Injective a)
    {l w δ : ℕ} (hl : 1 ≤ l) {idx : Fin (l - 1 + l + 2) → Fin n}
    (hidx : Function.Injective idx) (hroabp : IsROABP w δ (evc a (l - 1) l idx)) :
    l + 3 ≤ 3 * w := by
  have hne := evc_ne_zero_of_injective ha hidx
  rcases MvPolynomial.support_nonempty.mpr hne with ⟨d, hd⟩
  have hdeg : d.degree ≤ l + 1 := by
    have h := prop6_evc_isHomogeneous a (l - 1) l idx (MvPolynomial.mem_support_iff.mp hd)
    have heq : d.degree = l + 1 := by
      simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one,
        Finsupp.degree_apply] using h
    exact le_of_eq heq
  exact roabp_width_lower_bound_of_mem_rfe ha hl (claim5_evc_mem_rfeVanishingIdeal a (l - 1) l idx)
    ⟨d, hd, hdeg⟩ hroabp

/-- **Lower bound corollary (`ESMVC_l^{l-1}`)**: every ROABP computing `ESMVC_l^{l-1}` (`l ≥ 1`,
with every block of size at least `l + 1`) has width at least `1 + l / 3` (`l + 3 ≤ 3 * w`). -/
theorem esmvc_roabp_width_lower_bound {a : Fin n → F} (ha : Function.Injective a)
    {l w δ : ℕ} (hl : 1 ≤ l) {blk : Fin n → Fin (l + 1)}
    (hcard : ∀ b : Fin (l + 1), l + 1 ≤ Fintype.card {i : Fin n // blk i = b})
    (hroabp : IsROABP w δ (esmvc a blk)) :
    l + 3 ≤ 3 * w := by
  classical
  have hcard' : ∀ b : Fin (l + 1), (l - 1) + 2 ≤ Fintype.card {i : Fin n // blk i = b} :=
    fun b => by have := hcard b; omega
  have hmem := esmvc_mem_rfeVanishingIdeal ha hcard'
  have hnonempty : ∀ b : Fin (l + 1), Nonempty {i : Fin n // blk i = b} := fun b =>
    Fintype.card_pos_iff.mp (by have := hcard b; omega)
  let x : MvPolynomial.BlockChoice blk Finset.univ := fun b => Classical.choice (hnonempty b.1)
  have hne : (esmvc a blk).coeff (MvPolynomial.blockMonomial blk Finset.univ x) ≠ 0 := by
    rw [esmvc_coeff_blockMonomial]
    exact esmvcCoeff_ne_zero ha blk x
  have hd_supp : MvPolynomial.blockMonomial blk Finset.univ x ∈ (esmvc a blk).support :=
    MvPolynomial.mem_support_iff.mpr hne
  have hdeg : (MvPolynomial.blockMonomial blk Finset.univ x).degree ≤ l + 1 := by
    let m := MvPolynomial.blockMonomial blk Finset.univ x
    have hsupp_eq : m.support =
        (Finset.univ : Finset (Fin (l + 1))).image fun b => (x ⟨b, Finset.mem_univ b⟩).1 := by
      ext i
      rw [Finsupp.mem_support_iff, MvPolynomial.blockMonomial_apply,
        dite_eq_left (Finset.mem_univ _), Finset.mem_image]
      constructor
      · intro hne0
        split_ifs at hne0 with h
        · exact ⟨blk i, Finset.mem_univ _, h⟩
        · exact absurd rfl hne0
      · rintro ⟨b, _, rfl⟩
        have hb : blk (x ⟨b, Finset.mem_univ b⟩).1 = b := (x ⟨b, Finset.mem_univ b⟩).2
        have hidx : (⟨blk (x ⟨b, Finset.mem_univ b⟩).1, Finset.mem_univ _⟩ :
            {c : Fin (l + 1) // c ∈ (Finset.univ : Finset (Fin (l + 1)))}) =
            ⟨b, Finset.mem_univ b⟩ := Subtype.ext hb
        have hval : (x ⟨blk (x ⟨b, Finset.mem_univ b⟩).1, Finset.mem_univ _⟩).1 =
            (x ⟨b, Finset.mem_univ b⟩).1 := by
          generalize (⟨blk (x ⟨b, Finset.mem_univ b⟩).1, Finset.mem_univ _⟩ :
            {c : Fin (l + 1) // c ∈ (Finset.univ : Finset (Fin (l + 1)))}) = c at hidx ⊢
          rw [hidx]
        rw [ite_eq_left hval]
        exact one_ne_zero
    have hval1 : ∀ i ∈ m.support, m i = 1 := fun i hi => by
      rw [Finsupp.mem_support_iff, MvPolynomial.blockMonomial_apply,
        dite_eq_left (Finset.mem_univ _)] at hi
      rw [MvPolynomial.blockMonomial_apply, dite_eq_left (Finset.mem_univ _)]
      split_ifs at hi ⊢ with h
      · rfl
      · exact absurd rfl hi
    have hdeg_eq : m.degree = m.support.card := by
      change ∑ i ∈ m.support, m i = m.support.card
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl hval1
    rw [hdeg_eq, hsupp_eq]
    exact Finset.card_image_le.trans (by simp)
  exact roabp_width_lower_bound_of_mem_rfe ha hl hmem ⟨_, hd_supp, hdeg⟩ hroabp

end Papers.lipics_itcs_2022_119
