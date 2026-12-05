module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming-Deh A. Huang, "On product
   decomposition", arXiv:2201.00653, https://arxiv.org/abs/2201.00653. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_00653.LastFallDegree

import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.RingTheory.MvPolynomial.Groebner.Basic
import TauCeti.RingTheory.MvPolynomial.Groebner.Finite

/-!
# Disjoint-Variables Last Fall Degree Theorem

This module proves that the last fall degree of a union of polynomial systems in disjoint finite
variable blocks is bounded above by the maximum of the individual block last fall degrees
($d_{S_1 \cup S_2} \le \max(d_{S_1}, d_{S_2})$, and inductively for $n$ blocks `Fin n × τ`), via
`degLex` Gröbner remainders and quotient tensor products under standard Lean axioms, supporting the
proof of Theorem 3.5(2) in Ming-Deh A. Huang, *On product decomposition* (`arXiv:2201.00653v1`).

## Main declarations

* `Papers.«arxiv-2201.00653».lastFallDegree_disjoint_union_le`: disjoint two-block bound
  $d_{S_1 \cup S_2} \le \max(d_{S_1}, d_{S_2})$.
* `Papers.«arxiv-2201.00653».lastFallDegree_disjoint_blocks_le`: finite family bound over
  `Fin n × τ`.
-/

public section

namespace Papers.arxiv_2201_00653

open scoped BigOperators TensorProduct

noncomputable section

section DisjointVariables

private lemma exists_degLex_remainder {σ K : Type*} [Field K] [LinearOrder σ] [WellFoundedGT σ]
    {I : Ideal (MvPolynomial σ K)} {G : Finset (MvPolynomial σ K)}
    (hG : MonomialOrder.degLex.IsGroebnerBasis (G : Set (MvPolynomial σ K)) I)
    (u : MvPolynomial σ K) :
    ∃ r : MvPolynomial σ K,
      u - r ∈ I ∧
      r.totalDegree ≤ u.totalDegree ∧
      (u - r).totalDegree ≤ u.totalDegree ∧
      ∀ c ∈ r.support, ∀ g ∈ G, g ≠ 0 → ¬ MonomialOrder.degLex.degree g ≤ c := by
  have hunit : ∀ b ∈ (G : Set (MvPolynomial σ K)), b ≠ 0 →
      IsUnit (MonomialOrder.degLex.leadingCoeff b) :=
    fun b _ hb ↦ isUnit_iff_ne_zero.mpr (MonomialOrder.leadingCoeff_ne_zero_iff.mpr hb)
  obtain ⟨r, hr⟩ := MonomialOrder.exists_isRemainder (m := MonomialOrder.degLex) hunit u
  have hsubI : u - r ∈ I := Ideal.span_le.mpr hG.subset hr.sub_mem_span
  have hred : ∀ c ∈ r.support, ∀ g ∈ G, g ≠ 0 → ¬ MonomialOrder.degLex.degree g ≤ c :=
    fun c hc g hg hg0 ↦ hr.not_degree_le hc hg hg0
  rcases eq_or_ne u 0 with rfl | hu0
  · have hr0 : r = 0 := (MonomialOrder.isRemainder_zero_left_iff).mp hr
    subst hr0; exact ⟨0, by simp, le_rfl, by simp, by simp⟩
  · obtain ⟨q, hqu, hqdeg⟩ := hr.exists_linearCombination
    have hsub_eq : u - r = ∑ b ∈ q.support, q b * (b : MvPolynomial σ K) := by
      rw [hqu, add_sub_cancel_right, Finsupp.linearCombination_apply, Finsupp.sum]
      simp [smul_eq_mul]
    have hsub_deg : (u - r).totalDegree ≤ u.totalDegree := by
      rw [hsub_eq]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun b _ ↦ ?_)
      rcases eq_or_ne (q b * (b : MvPolynomial σ K)) 0 with hmul0 | hmul0
      · rw [hmul0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
      have hqb0 : q b ≠ 0 := left_ne_zero_of_mul hmul0
      have hb0 : (b : MvPolynomial σ K) ≠ 0 := right_ne_zero_of_mul hmul0
      have hle_syn :=
        (MonomialOrder.toWithBotSyn_withBotDegree_add_le_iff hb0 hqb0 hu0).mp (hqdeg b)
      have hmul_deg :
          MonomialOrder.degLex.toSyn (MonomialOrder.degLex.degree (q b * (b : MvPolynomial σ K))) ≤
            MonomialOrder.degLex.toSyn (MonomialOrder.degLex.degree u) :=
        MonomialOrder.degLex.toSyn_degree_mul_le.trans ((add_comm _ _).trans_le hle_syn)
      exact MvPolynomial.degLex_totalDegree_monotone hmul_deg
    have hr_deg : r.totalDegree ≤ u.totalDegree := by
      have hr_eq : r = u - (u - r) := by ring
      rw [hr_eq]
      exact (MvPolynomial.totalDegree_sub _ _).trans (max_le le_rfl hsub_deg)
    exact ⟨r, hsubI, hr_deg, hsub_deg, hred⟩

private lemma linearIndependent_reduced_monomials {σ K : Type*} [Field K] [LinearOrder σ]
    [WellFoundedGT σ] {I : Ideal (MvPolynomial σ K)} {G : Finset (MvPolynomial σ K)}
    (hG : MonomialOrder.degLex.IsGroebnerBasis (G : Set (MvPolynomial σ K)) I) :
    LinearIndependent K
      (fun α : {c : σ →₀ ℕ // ∀ g ∈ G, g ≠ 0 → ¬ MonomialOrder.degLex.degree g ≤ c} ↦
        Ideal.Quotient.mk I (MvPolynomial.monomial α.1 (1 : K))) := by
  classical
  let Red : (σ →₀ ℕ) → Prop :=
    fun c ↦ ∀ g ∈ G, g ≠ 0 → ¬ MonomialOrder.degLex.degree g ≤ c
  change LinearIndependent K
    (fun α : {c : σ →₀ ℕ // Red c} ↦
      Ideal.Quotient.mk I (MvPolynomial.monomial α.1 (1 : K)))
  rw [linearIndependent_iff]
  intro l hl
  let u : MvPolynomial σ K := ∑ α ∈ l.support, MvPolynomial.monomial α.1 (l α)
  have hu_mk : Ideal.Quotient.mk I u = 0 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl
    rw [← hl, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hsm : l α • Ideal.Quotient.mk I (MvPolynomial.monomial α.1 (1 : K)) =
        Ideal.Quotient.mk I (MvPolynomial.C (l α) * MvPolynomial.monomial α.1 1) := by
      rw [Algebra.smul_def, map_mul]; rfl
    rw [hsm, MvPolynomial.C_mul_monomial, mul_one]
  have huI : u ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hu_mk
  have hu_coeff : ∀ c : σ →₀ ℕ,
      u.coeff c = if hc : Red c then l ⟨c, hc⟩ else 0 := by
    intro c
    simp only [u, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    split_ifs with hc
    · by_cases hmem : (⟨c, hc⟩ : {c : σ →₀ ℕ // Red c}) ∈ l.support
      · rw [Finset.sum_eq_single ⟨c, hc⟩]
        · simp
        · intro b _ hne
          have hval : b.1 ≠ c := fun h ↦ hne (Subtype.ext h)
          simp [hval]
        · intro h; exact absurd hmem h
      · rw [Finsupp.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        split_ifs with hbc
        · subst hbc; exact absurd (by assumption) hmem
        · rfl
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with hbc
      · exact absurd (hbc ▸ b.2) hc
      · rfl
  have hrem_self : MonomialOrder.degLex.IsRemainder u (G : Set (MvPolynomial σ K)) u := by
    rw [MonomialOrder.isRemainder_self_iff]
    intro c hc b hb hb0
    rw [MvPolynomial.mem_support_iff, hu_coeff] at hc
    split_ifs at hc with hok
    · exact hok b hb hb0
    · exact absurd rfl hc
  have hrem_zero : MonomialOrder.degLex.IsRemainder u (G : Set (MvPolynomial σ K)) 0 :=
    hG.isRemainder_zero_iff_mem.mpr huI
  have hu0 : u = 0 := hG.eq_of_isRemainder hrem_self hrem_zero
  ext α
  have h0 : u.coeff α.1 = 0 := by simp [hu0]
  rw [hu_coeff] at h0
  split_ifs at h0 with hok
  · exact h0
  · exact absurd α.2 hok

private lemma rename_mem_fallSubspace {σ τ R : Type*} [CommSemiring R] (f : σ → τ)
    {S₁ : Set (MvPolynomial σ R)} {S : Set (MvPolynomial τ R)}
    (hsub : MvPolynomial.rename f '' S₁ ⊆ S) {t : ℕ} {q : MvPolynomial σ R}
    (hq : q ∈ fallSubspace S₁ t) :
    MvPolynomial.rename f q ∈ fallSubspace S t := by
  refine fallSubspace_induction (F := S₁) (i := t)
    (P := fun p ↦ MvPolynomial.rename f p ∈ fallSubspace S t)
    (by simp)
    (fun a b _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha)
    (fun g hg hdeg ↦ subset_fallSubspace (hsub ⟨g, hg, rfl⟩)
      ((MvPolynomial.totalDegree_rename_le f g).trans hdeg))
    (fun g _ hg h hdeg ↦ by
      rw [map_mul]
      exact mul_mem_fallSubspace hg (MvPolynomial.rename f h)
        (by rw [← map_mul]; exact (MvPolynomial.totalDegree_rename_le f _).trans hdeg))
    hq

private def splitLeft {σ₁ σ₂ : Type*} (s : (σ₁ ⊕ σ₂) →₀ ℕ) : σ₁ →₀ ℕ :=
  s.comapDomain Sum.inl Sum.inl_injective.injOn

private def splitRight {σ₁ σ₂ : Type*} (s : (σ₁ ⊕ σ₂) →₀ ℕ) : σ₂ →₀ ℕ :=
  s.comapDomain Sum.inr Sum.inr_injective.injOn

private lemma split_eq_add {σ₁ σ₂ : Type*} (s : (σ₁ ⊕ σ₂) →₀ ℕ) :
    s = (splitLeft s).mapDomain Sum.inl + (splitRight s).mapDomain Sum.inr := by
  ext x
  cases x with
  | inl a =>
    simp only [Finsupp.add_apply, splitLeft, splitRight,
      Finsupp.mapDomain_apply_of_injective Sum.inl_injective, Finsupp.comapDomain_apply]
    have h0 : ((s.comapDomain Sum.inr Sum.inr_injective.injOn).mapDomain Sum.inr) (Sum.inl a) = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ (by simp)
    rw [h0, add_zero]
  | inr b =>
    simp only [Finsupp.add_apply, splitLeft, splitRight,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.comapDomain_apply]
    have h0 : ((s.comapDomain Sum.inl Sum.inl_injective.injOn).mapDomain Sum.inl) (Sum.inr b) = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ (by simp)
    rw [h0, zero_add]

private lemma split_degree {σ₁ σ₂ : Type*} (s : (σ₁ ⊕ σ₂) →₀ ℕ) :
    (splitLeft s).degree + (splitRight s).degree = s.degree := by
  conv_rhs => rw [split_eq_add s]
  rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain]

private lemma monomial_split {σ₁ σ₂ R : Type*} [CommSemiring R] (s : (σ₁ ⊕ σ₂) →₀ ℕ) (c : R) :
    MvPolynomial.monomial s c =
      MvPolynomial.rename Sum.inl (MvPolynomial.monomial (splitLeft s) c) *
      MvPolynomial.rename Sum.inr (MvPolynomial.monomial (splitRight s) (1 : R)) := by
  rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, ← split_eq_add]

private lemma disjoint_union_step1 {σ₁ σ₂ K : Type*} [Field K] [Finite σ₁]
    [LinearOrder σ₁] [WellFoundedGT σ₁]
    {S₁ : Set (MvPolynomial σ₁ K)} {S₂ : Set (MvPolynomial σ₂ K)}
    {G₁ : Finset (MvPolynomial σ₁ K)}
    (hG₁ : MonomialOrder.degLex.IsGroebnerBasis (G₁ : Set (MvPolynomial σ₁ K)) (Ideal.span S₁))
    {t : ℕ} (ht₁ : lastFallDegree S₁ ≤ t) (P : MvPolynomial (σ₁ ⊕ σ₂) K)
    (hPdeg : P.totalDegree ≤ t) :
    ∃ P₁ : MvPolynomial (σ₁ ⊕ σ₂) K,
      ModFall (MvPolynomial.rename Sum.inl '' S₁ ∪ MvPolynomial.rename Sum.inr '' S₂) t P P₁ ∧
      P₁.totalDegree ≤ t ∧
      ∀ w ∈ P₁.support, ∀ g ∈ G₁, g ≠ 0 → ¬ MonomialOrder.degLex.degree g ≤ splitLeft w := by
  classical
  let S : Set (MvPolynomial (σ₁ ⊕ σ₂) K) :=
    MvPolynomial.rename Sum.inl '' S₁ ∪ MvPolynomial.rename Sum.inr '' S₂
  let Red₁ : (σ₁ →₀ ℕ) → Prop :=
    fun c ↦ ∀ g ∈ G₁, g ≠ 0 → ¬ MonomialOrder.degLex.degree g ≤ c
  have hmon : ∀ s : (σ₁ ⊕ σ₂) →₀ ℕ, ∃ q : MvPolynomial (σ₁ ⊕ σ₂) K, s ∈ P.support →
      ModFall S t (MvPolynomial.monomial s (P.coeff s)) q ∧
      q.totalDegree ≤ t ∧ ∀ w ∈ q.support, Red₁ (splitLeft w) := by
    intro s
    by_cases hs : s ∈ P.support
    · have hsdeg : (splitLeft s).degree + (splitRight s).degree ≤ t := by
        rw [split_degree]; exact (MvPolynomial.le_totalDegree hs).trans hPdeg
      let u : MvPolynomial σ₁ K := MvPolynomial.monomial (splitLeft s) (P.coeff s)
      have hu_deg : u.totalDegree ≤ (splitLeft s).degree := MvPolynomial.totalDegree_monomial_le _ _
      obtain ⟨r, hurI, hrdeg, hurdeg, hrred⟩ := exists_degLex_remainder hG₁ u
      have hur_fall : u - r ∈ fallSubspace S₁ t := by
        rw [fallSubspace_eq_idealDeg_of_lastFallDegree_le ht₁]
        exact ⟨hurI, mem_polyDegLe_iff.mpr (hurdeg.trans (hu_deg.trans (by omega)))⟩
      have hren_fall : MvPolynomial.rename Sum.inl (u - r) ∈ fallSubspace S t :=
        rename_mem_fallSubspace Sum.inl Set.subset_union_left hur_fall
      let m₂ : MvPolynomial (σ₁ ⊕ σ₂) K :=
        MvPolynomial.rename Sum.inr (MvPolynomial.monomial (splitRight s) (1 : K))
      have hm₂_deg : m₂.totalDegree ≤ (splitRight s).degree :=
        (MvPolynomial.totalDegree_rename_le _ _).trans (MvPolynomial.totalDegree_monomial_le _ _)
      let q : MvPolynomial (σ₁ ⊕ σ₂) K := MvPolynomial.rename Sum.inl r * m₂
      refine ⟨q, fun _ ↦ ⟨?_, ?_, ?_⟩⟩
      · rw [modFall_iff_sub_mem, monomial_split s (P.coeff s)]
        change MvPolynomial.rename Sum.inl u * m₂ - MvPolynomial.rename Sum.inl r * m₂ ∈
          fallSubspace S t
        rw [← sub_mul, ← map_sub]
        refine mul_mem_fallSubspace_right hren_fall m₂ ?_
        exact (MvPolynomial.totalDegree_mul _ _).trans <|
          (Nat.add_le_add
            ((MvPolynomial.totalDegree_rename_le _ _).trans (hurdeg.trans hu_deg)) hm₂_deg).trans
            hsdeg
      · exact (MvPolynomial.totalDegree_mul _ _).trans <|
          (Nat.add_le_add
            ((MvPolynomial.totalDegree_rename_le _ _).trans (hrdeg.trans hu_deg)) hm₂_deg).trans
            hsdeg
      · intro w hw
        have hq_eq : q = ∑ c ∈ r.support,
            MvPolynomial.monomial (c.mapDomain Sum.inl + (splitRight s).mapDomain Sum.inr)
              (r.coeff c) := by
          dsimp only [q, m₂]
          conv_lhs => rw [r.as_sum, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
            MvPolynomial.monomial_mul_monomial, mul_one]
        rw [hq_eq] at hw
        obtain ⟨c, hc, hwc⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hw)
        have hw_eq : w = c.mapDomain Sum.inl + (splitRight s).mapDomain Sum.inr :=
          Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hwc)
        have hleft : splitLeft w = c := by
          ext a
          rw [hw_eq, splitLeft, Finsupp.comapDomain_apply, Finsupp.add_apply,
            Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
            Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
        rw [hleft]; exact hrred c hc
    · exact ⟨0, fun h ↦ absurd h hs⟩
  choose q hq using hmon
  refine ⟨∑ s ∈ P.support, q s, ?_, ?_, ?_⟩
  · conv_lhs => rw [P.as_sum]
    exact ModFall.sum P.support fun s hs ↦ (hq s hs).1
  · exact (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ (hq s hs).2.1)
  · intro w hw
    obtain ⟨s, hs, hws⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hw)
    exact (hq s hs).2.2 w hws

private lemma disjoint_union_step2 {σ₁ σ₂ K : Type*} [Field K] [Finite σ₂]
    [LinearOrder σ₂] [WellFoundedGT σ₂]
    {S₁ : Set (MvPolynomial σ₁ K)} {S₂ : Set (MvPolynomial σ₂ K)}
    {G₂ : Finset (MvPolynomial σ₂ K)}
    (hG₂ : MonomialOrder.degLex.IsGroebnerBasis (G₂ : Set (MvPolynomial σ₂ K)) (Ideal.span S₂))
    {t : ℕ} (ht₂ : lastFallDegree S₂ ≤ t) {Red₁ : (σ₁ →₀ ℕ) → Prop}
    (P₁ : MvPolynomial (σ₁ ⊕ σ₂) K) (hP₁deg : P₁.totalDegree ≤ t)
    (hP₁red : ∀ w ∈ P₁.support, Red₁ (splitLeft w)) :
    ∃ P₂ : MvPolynomial (σ₁ ⊕ σ₂) K,
      ModFall (MvPolynomial.rename Sum.inl '' S₁ ∪ MvPolynomial.rename Sum.inr '' S₂) t P₁ P₂ ∧
      ∀ w ∈ P₂.support, Red₁ (splitLeft w) ∧
        ∀ g ∈ G₂, g ≠ 0 → ¬ MonomialOrder.degLex.degree g ≤ splitRight w := by
  classical
  let S : Set (MvPolynomial (σ₁ ⊕ σ₂) K) :=
    MvPolynomial.rename Sum.inl '' S₁ ∪ MvPolynomial.rename Sum.inr '' S₂
  let Red₂ : (σ₂ →₀ ℕ) → Prop :=
    fun c ↦ ∀ g ∈ G₂, g ≠ 0 → ¬ MonomialOrder.degLex.degree g ≤ c
  have hmon : ∀ s : (σ₁ ⊕ σ₂) →₀ ℕ, ∃ q : MvPolynomial (σ₁ ⊕ σ₂) K, s ∈ P₁.support →
      ModFall S t (MvPolynomial.monomial s (P₁.coeff s)) q ∧
      ∀ w ∈ q.support, Red₁ (splitLeft w) ∧ Red₂ (splitRight w) := by
    intro s
    by_cases hs : s ∈ P₁.support
    · have hsdeg : (splitLeft s).degree + (splitRight s).degree ≤ t := by
        rw [split_degree]; exact (MvPolynomial.le_totalDegree hs).trans hP₁deg
      let v : MvPolynomial σ₂ K := MvPolynomial.monomial (splitRight s) (P₁.coeff s)
      have hv_deg : v.totalDegree ≤ (splitRight s).degree :=
        MvPolynomial.totalDegree_monomial_le _ _
      obtain ⟨r, hvrI, _, hvrdeg, hrred⟩ := exists_degLex_remainder hG₂ v
      have hvr_fall : v - r ∈ fallSubspace S₂ t := by
        rw [fallSubspace_eq_idealDeg_of_lastFallDegree_le ht₂]
        exact ⟨hvrI, mem_polyDegLe_iff.mpr (hvrdeg.trans (hv_deg.trans (by omega)))⟩
      have hren_fall : MvPolynomial.rename Sum.inr (v - r) ∈ fallSubspace S t :=
        rename_mem_fallSubspace Sum.inr Set.subset_union_right hvr_fall
      let m₁ : MvPolynomial (σ₁ ⊕ σ₂) K :=
        MvPolynomial.rename Sum.inl (MvPolynomial.monomial (splitLeft s) (1 : K))
      have hm₁_deg : m₁.totalDegree ≤ (splitLeft s).degree :=
        (MvPolynomial.totalDegree_rename_le _ _).trans (MvPolynomial.totalDegree_monomial_le _ _)
      let q : MvPolynomial (σ₁ ⊕ σ₂) K := m₁ * MvPolynomial.rename Sum.inr r
      refine ⟨q, fun _ ↦ ⟨?_, ?_⟩⟩
      · rw [modFall_iff_sub_mem]
        have hms : MvPolynomial.monomial s (P₁.coeff s) = m₁ * MvPolynomial.rename Sum.inr v := by
          dsimp only [m₁, v]
          rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
            MvPolynomial.monomial_mul_monomial, one_mul, ← split_eq_add]
        rw [hms]
        change m₁ * MvPolynomial.rename Sum.inr v - m₁ * MvPolynomial.rename Sum.inr r ∈
          fallSubspace S t
        rw [← mul_sub, ← map_sub]
        refine mul_mem_fallSubspace hren_fall m₁ ?_
        exact (MvPolynomial.totalDegree_mul _ _).trans <|
          (Nat.add_le_add hm₁_deg
            ((MvPolynomial.totalDegree_rename_le _ _).trans (hvrdeg.trans hv_deg))).trans hsdeg
      · intro w hw
        have hq_eq : q = ∑ c ∈ r.support,
            MvPolynomial.monomial ((splitLeft s).mapDomain Sum.inl + c.mapDomain Sum.inr)
              (r.coeff c) := by
          dsimp only [q, m₁]
          conv_lhs => rw [r.as_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
            MvPolynomial.monomial_mul_monomial, one_mul]
        rw [hq_eq] at hw
        obtain ⟨c, hc, hwc⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hw)
        have hw_eq : w = (splitLeft s).mapDomain Sum.inl + c.mapDomain Sum.inr :=
          Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hwc)
        have hleft : splitLeft w = splitLeft s := by
          ext a
          rw [hw_eq, splitLeft, Finsupp.comapDomain_apply, Finsupp.add_apply,
            Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
            Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
        have hright : splitRight w = c := by
          ext b
          rw [hw_eq, splitRight, Finsupp.comapDomain_apply, Finsupp.add_apply,
            Finsupp.mapDomain_of_notMem_range _ _ (by simp),
            Finsupp.mapDomain_apply_of_injective Sum.inr_injective, zero_add]
        rw [hleft, hright]; exact ⟨hP₁red s hs, hrred c hc⟩
    · exact ⟨0, fun h ↦ absurd h hs⟩
  choose q hq using hmon
  refine ⟨∑ s ∈ P₁.support, q s, ?_, ?_⟩
  · conv_lhs => rw [P₁.as_sum]
    exact ModFall.sum P₁.support fun s hs ↦ (hq s hs).1
  · intro w hw
    obtain ⟨s, hs, hws⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hw)
    exact (hq s hs).2 w hws

private def sumQuotTensorHom {σ₁ σ₂ K : Type*} [Field K]
    (I₁ : Ideal (MvPolynomial σ₁ K)) (I₂ : Ideal (MvPolynomial σ₂ K)) :
    MvPolynomial (σ₁ ⊕ σ₂) K →ₐ[K] (MvPolynomial σ₁ K ⧸ I₁) ⊗[K] (MvPolynomial σ₂ K ⧸ I₂) :=
  MvPolynomial.aeval (Sum.elim
    (fun i ↦ Ideal.Quotient.mk I₁ (MvPolynomial.X i) ⊗ₜ[K] (1 : MvPolynomial σ₂ K ⧸ I₂))
    (fun j ↦ (1 : MvPolynomial σ₁ K ⧸ I₁) ⊗ₜ[K] Ideal.Quotient.mk I₂ (MvPolynomial.X j)))

private lemma sumQuotTensorHom_inl {σ₁ σ₂ K : Type*} [Field K]
    (I₁ : Ideal (MvPolynomial σ₁ K)) (I₂ : Ideal (MvPolynomial σ₂ K)) (f : MvPolynomial σ₁ K) :
    sumQuotTensorHom I₁ I₂ (MvPolynomial.rename Sum.inl f) = Ideal.Quotient.mk I₁ f ⊗ₜ[K] 1 := by
  have heq : (sumQuotTensorHom I₁ I₂).comp (MvPolynomial.rename Sum.inl) =
      Algebra.TensorProduct.includeLeft.comp (Ideal.Quotient.mkₐ K I₁) := by
    apply MvPolynomial.algHom_ext; intro i; simp [sumQuotTensorHom]
  exact AlgHom.congr_fun heq f

private lemma sumQuotTensorHom_inr {σ₁ σ₂ K : Type*} [Field K]
    (I₁ : Ideal (MvPolynomial σ₁ K)) (I₂ : Ideal (MvPolynomial σ₂ K)) (g : MvPolynomial σ₂ K) :
    sumQuotTensorHom I₁ I₂ (MvPolynomial.rename Sum.inr g) = 1 ⊗ₜ[K] Ideal.Quotient.mk I₂ g := by
  have heq : (sumQuotTensorHom I₁ I₂).comp (MvPolynomial.rename Sum.inr) =
      Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ K I₂) := by
    apply MvPolynomial.algHom_ext; intro j; simp [sumQuotTensorHom]
  exact AlgHom.congr_fun heq g

private lemma eq_zero_of_reduced_mem_span {σ₁ σ₂ K : Type*} [Field K]
    [LinearOrder σ₁] [WellFoundedGT σ₁] [LinearOrder σ₂] [WellFoundedGT σ₂]
    {S₁ : Set (MvPolynomial σ₁ K)} {S₂ : Set (MvPolynomial σ₂ K)}
    {G₁ : Finset (MvPolynomial σ₁ K)} {G₂ : Finset (MvPolynomial σ₂ K)}
    (hG₁ : MonomialOrder.degLex.IsGroebnerBasis (G₁ : Set (MvPolynomial σ₁ K)) (Ideal.span S₁))
    (hG₂ : MonomialOrder.degLex.IsGroebnerBasis (G₂ : Set (MvPolynomial σ₂ K)) (Ideal.span S₂))
    {P₂ : MvPolynomial (σ₁ ⊕ σ₂) K}
    (hP₂I : P₂ ∈ Ideal.span (MvPolynomial.rename Sum.inl '' S₁ ∪ MvPolynomial.rename Sum.inr '' S₂))
    (hP₂red : ∀ w ∈ P₂.support,
      (∀ g ∈ G₁, g ≠ 0 → ¬ MonomialOrder.degLex.degree g ≤ splitLeft w) ∧
      (∀ g ∈ G₂, g ≠ 0 → ¬ MonomialOrder.degLex.degree g ≤ splitRight w)) :
    P₂ = 0 := by
  classical
  let I₁ : Ideal (MvPolynomial σ₁ K) := Ideal.span S₁
  let I₂ : Ideal (MvPolynomial σ₂ K) := Ideal.span S₂
  let S : Set (MvPolynomial (σ₁ ⊕ σ₂) K) :=
    MvPolynomial.rename Sum.inl '' S₁ ∪ MvPolynomial.rename Sum.inr '' S₂
  let Φ := sumQuotTensorHom I₁ I₂
  have hΦ_zero : Φ P₂ = 0 := by
    have hle : Ideal.span S ≤ RingHom.ker Φ.toRingHom := by
      rw [Ideal.span_le]
      rintro _ (⟨f, hf, rfl⟩ | ⟨g, hg, rfl⟩)
      · change Φ (MvPolynomial.rename Sum.inl f) = 0
        rw [sumQuotTensorHom_inl, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hf),
          TensorProduct.zero_tmul]
      · change Φ (MvPolynomial.rename Sum.inr g) = 0
        rw [sumQuotTensorHom_inr, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hg),
          TensorProduct.tmul_zero]
    exact hle hP₂I
  let Red₁ : (σ₁ →₀ ℕ) → Prop :=
    fun c ↦ ∀ g ∈ G₁, g ≠ 0 → ¬ MonomialOrder.degLex.degree g ≤ c
  let Red₂ : (σ₂ →₀ ℕ) → Prop :=
    fun c ↦ ∀ g ∈ G₂, g ≠ 0 → ¬ MonomialOrder.degLex.degree g ≤ c
  let R₁ := {c : σ₁ →₀ ℕ // Red₁ c}
  let R₂ := {c : σ₂ →₀ ℕ // Red₂ c}
  let b₁ : R₁ → (MvPolynomial σ₁ K ⧸ I₁) :=
    fun a ↦ Ideal.Quotient.mk I₁ (MvPolynomial.monomial a.1 (1 : K))
  let b₂ : R₂ → (MvPolynomial σ₂ K ⧸ I₂) :=
    fun b ↦ Ideal.Quotient.mk I₂ (MvPolynomial.monomial b.1 (1 : K))
  have hli : LinearIndependent K (fun ab : R₁ × R₂ ↦ b₁ ab.1 ⊗ₜ[K] b₂ ab.2) :=
    (linearIndependent_reduced_monomials hG₁).tmul_of_flat_left
      (linearIndependent_reduced_monomials hG₂)
  have hjoin : ∀ a : σ₁ →₀ ℕ, ∀ b : σ₂ →₀ ℕ,
      splitLeft (a.mapDomain Sum.inl + b.mapDomain Sum.inr) = a ∧
      splitRight (a.mapDomain Sum.inl + b.mapDomain Sum.inr) = b := by
    intro a b
    constructor <;> ext x
    · simp only [splitLeft, Finsupp.comapDomain_apply, Finsupp.add_apply,
        Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
      rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
    · simp only [splitRight, Finsupp.comapDomain_apply, Finsupp.add_apply,
        Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
      rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add]
  let supp : Finset (R₁ × R₂) := P₂.support.attach.image fun w ↦
    (⟨splitLeft w.1, (hP₂red w.1 w.2).1⟩, ⟨splitRight w.1, (hP₂red w.1 w.2).2⟩)
  let pairFn : R₁ × R₂ → (σ₁ ⊕ σ₂) →₀ ℕ :=
    fun ab ↦ ab.1.1.mapDomain Sum.inl + ab.2.1.mapDomain Sum.inr
  let l : R₁ × R₂ →₀ K := Finsupp.onFinset supp (fun ab ↦ P₂.coeff (pairFn ab))
    (fun ab hab ↦ by
      have hmem : pairFn ab ∈ P₂.support := MvPolynomial.mem_support_iff.mpr hab
      refine Finset.mem_image.mpr ⟨⟨_, hmem⟩, Finset.mem_attach _ _, ?_⟩
      obtain ⟨hl, hr⟩ := hjoin ab.1.1 ab.2.1
      ext x <;> [exact congrFun (congrArg DFunLike.coe hl) x;
        exact congrFun (congrArg DFunLike.coe hr) x])
  have hΦ_basis : ∀ ab : R₁ × R₂,
      Φ (MvPolynomial.monomial (pairFn ab) (P₂.coeff (pairFn ab))) =
        l ab • (b₁ ab.1 ⊗ₜ[K] b₂ ab.2) := by
    intro ab
    obtain ⟨hl, hr⟩ := hjoin ab.1.1 ab.2.1
    have hmon_w : MvPolynomial.monomial (pairFn ab) (P₂.coeff (pairFn ab)) =
        MvPolynomial.C (P₂.coeff (pairFn ab)) *
          (MvPolynomial.rename Sum.inl (MvPolynomial.monomial ab.1.1 (1 : K)) *
           MvPolynomial.rename Sum.inr (MvPolynomial.monomial ab.2.1 (1 : K))) := by
      rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.C_mul_monomial, mul_one]
    have hC : Φ (MvPolynomial.C (P₂.coeff (pairFn ab))) =
        algebraMap K ((MvPolynomial σ₁ K ⧸ I₁) ⊗[K] (MvPolynomial σ₂ K ⧸ I₂))
          (P₂.coeff (pairFn ab)) :=
      AlgHom.commutes Φ (P₂.coeff (pairFn ab))
    rw [hmon_w, map_mul, map_mul, sumQuotTensorHom_inl, sumQuotTensorHom_inr,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hC, ← Algebra.smul_def]
    rfl
  have hl_sum : Finsupp.linearCombination K (fun ab : R₁ × R₂ ↦ b₁ ab.1 ⊗ₜ[K] b₂ ab.2) l = 0 := by
    rw [← hΦ_zero]
    conv_rhs => rw [P₂.as_sum, map_sum]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_nbij pairFn
      (fun ab hab ↦ MvPolynomial.mem_support_iff.mpr (by
        simpa [l] using Finsupp.mem_support_iff.mp hab))
      (fun ab₁ _ ab₂ _ heq ↦ by
        obtain ⟨hl₁, hr₁⟩ := hjoin ab₁.1.1 ab₁.2.1
        obtain ⟨hl₂, hr₂⟩ := hjoin ab₂.1.1 ab₂.2.1
        have h1 : ab₁.1.1 = ab₂.1.1 := by
          rw [← hl₁, ← hl₂]; exact congrArg splitLeft heq
        have h2 : ab₁.2.1 = ab₂.2.1 := by
          rw [← hr₁, ← hr₂]; exact congrArg splitRight heq
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2))
      (fun w hw ↦ ⟨(⟨splitLeft w, (hP₂red w hw).1⟩, ⟨splitRight w, (hP₂red w hw).2⟩),
        Finsupp.mem_support_iff.mpr (by
          change P₂.coeff (pairFn _) ≠ 0
          dsimp only [pairFn]; rw [← split_eq_add w]
          exact MvPolynomial.mem_support_iff.mp hw),
        (split_eq_add w).symm⟩)
      (fun ab _ ↦ (hΦ_basis ab).symm)
  have hl0 : l = 0 := linearIndependent_iff.mp hli l hl_sum
  ext w
  by_cases hw : w ∈ P₂.support
  · have h0 := DFunLike.congr_fun hl0
      (⟨splitLeft w, (hP₂red w hw).1⟩, ⟨splitRight w, (hP₂red w hw).2⟩)
    change P₂.coeff (pairFn _) = 0 at h0
    dsimp only [pairFn] at h0
    rw [← split_eq_add w] at h0
    exact h0
  · exact MvPolynomial.notMem_support_iff.mp hw

/-- **Disjoint-variables last fall degree bound**: for polynomial systems $S_1, S_2$ in disjoint
finite variable sets $\sigma_1, \sigma_2$,
$d_{S_1 \cup S_2} \le \max(d_{S_1}, d_{S_2})$. -/
theorem lastFallDegree_disjoint_union_le {σ₁ σ₂ K : Type*} [Field K] [Finite σ₁] [Finite σ₂]
    (S₁ : Set (MvPolynomial σ₁ K)) (S₂ : Set (MvPolynomial σ₂ K)) :
    lastFallDegree
        (MvPolynomial.rename Sum.inl '' S₁ ∪ MvPolynomial.rename Sum.inr '' S₂) ≤
      max (lastFallDegree S₁) (lastFallDegree S₂) := by
  classical
  let _ : LinearOrder σ₁ := WellOrderingRel.isWellOrder.linearOrder
  let _ : LinearOrder σ₂ := WellOrderingRel.isWellOrder.linearOrder
  let _ : WellFoundedGT σ₁ := (wellFoundedGT_dual_iff σ₁ᵒᵈ).mpr inferInstance
  let _ : WellFoundedGT σ₂ := (wellFoundedGT_dual_iff σ₂ᵒᵈ).mpr inferInstance
  let S : Set (MvPolynomial (σ₁ ⊕ σ₂) K) :=
    MvPolynomial.rename Sum.inl '' S₁ ∪ MvPolynomial.rename Sum.inr '' S₂
  obtain ⟨G₁, hG₁⟩ :=
    MonomialOrder.exists_finset_isGroebnerBasis MonomialOrder.degLex (Ideal.span S₁)
  obtain ⟨G₂, hG₂⟩ :=
    MonomialOrder.exists_finset_isGroebnerBasis MonomialOrder.degLex (Ideal.span S₂)
  rw [lastFallDegree_le_iff_forall_ge_eq_idealDeg]
  intro t ht
  refine le_antisymm (fallSubspace_le_idealDeg S t) fun P hP ↦ ?_
  obtain ⟨hPI, hPdeg⟩ := Submodule.mem_inf.mp hP
  rw [mem_polyDegLe_iff] at hPdeg
  let Red₁ : (σ₁ →₀ ℕ) → Prop :=
    fun c ↦ ∀ g ∈ G₁, g ≠ 0 → ¬ MonomialOrder.degLex.degree g ≤ c
  obtain ⟨P₁, hPP₁, hP₁deg, hP₁red⟩ :=
    disjoint_union_step1 hG₁ ((le_max_left _ _).trans ht) P hPdeg
  obtain ⟨P₂, hP₁P₂, hP₂red⟩ :=
    disjoint_union_step2 (Red₁ := Red₁) hG₂ ((le_max_right _ _).trans ht) P₁ hP₁deg hP₁red
  have hPP₂ : ModFall S t P P₂ := hPP₁.trans hP₁P₂
  have hP₂0 : P₂ = 0 :=
    eq_zero_of_reduced_mem_span hG₁ hG₂ (hPP₂.mem_idealSpan_iff.mp hPI) hP₂red
  subst hP₂0
  exact modFall_zero_right.mp hPP₂

/-- Disjoint-block last fall degree bound for $n$ independent variable blocks indexed by
`Fin n × τ`. -/
theorem lastFallDegree_disjoint_blocks_le {τ K : Type*} [Field K] [Finite τ] :
    ∀ {n B : ℕ} (S : Fin n → Set (MvPolynomial τ K)),
      (∀ i, lastFallDegree (S i) ≤ B) →
       lastFallDegree (⋃ i : Fin n, MvPolynomial.rename (fun j : τ ↦ (i, j)) '' S i) ≤ B := by
  intro n
  induction n with
  | zero =>
    intro B S _
    have hemp : (⋃ i : Fin 0, MvPolynomial.rename (fun j : τ ↦ (i, j)) '' S i) = ∅ := by
      ext p; simp
    rw [hemp, lastFallDegree_empty]; exact Nat.zero_le B
  | succ n ih =>
    intro B S hB
    let e : (Fin n × τ) ⊕ τ ≃ Fin (n + 1) × τ :=
      { toFun := Sum.elim (fun p ↦ (p.1.castSucc, p.2)) (fun j ↦ (Fin.last n, j))
        invFun := fun p ↦ Fin.lastCases (Sum.inr p.2) (fun i ↦ Sum.inl (i, p.2)) p.1
        left_inv := fun x ↦ by cases x <;> simp
        right_inv := fun ⟨i, j⟩ ↦ by refine Fin.lastCases ?_ ?_ i <;> simp }
    let T₁ : Set (MvPolynomial (Fin n × τ) K) :=
      ⋃ i : Fin n, MvPolynomial.rename (fun j : τ ↦ (i, j)) '' S i.castSucc
    let T₂ : Set (MvPolynomial τ K) := S (Fin.last n)
    have heq : (⋃ i : Fin (n + 1), MvPolynomial.rename (fun j : τ ↦ (i, j)) '' S i) =
        MvPolynomial.renameEquiv K e ''
          (MvPolynomial.rename Sum.inl '' T₁ ∪ MvPolynomial.rename Sum.inr '' T₂) := by
      ext q
      rw [Set.mem_image]
      constructor
      · intro hq
        rw [Set.mem_iUnion] at hq
        obtain ⟨i, p, hp, rfl⟩ := hq
        induction i using Fin.lastCases with
        | last =>
          refine ⟨MvPolynomial.rename Sum.inr p, Or.inr ⟨p, hp, rfl⟩, ?_⟩
          rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename]; rfl
        | cast k =>
          refine ⟨MvPolynomial.rename Sum.inl (MvPolynomial.rename (fun j ↦ (k, j)) p),
            Or.inl ⟨MvPolynomial.rename (fun j ↦ (k, j)) p,
              Set.mem_iUnion.mpr ⟨k, p, hp, rfl⟩, rfl⟩, ?_⟩
          rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename,
            MvPolynomial.rename_rename]; rfl
      · rintro ⟨_, (⟨_, hT₁, rfl⟩ | ⟨p, hp, rfl⟩), rfl⟩
        · rw [Set.mem_iUnion] at hT₁
          obtain ⟨k, p, hp, rfl⟩ := hT₁
          exact Set.mem_iUnion.mpr ⟨k.castSucc, p, hp, by
            rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename,
              MvPolynomial.rename_rename]; rfl⟩
        · exact Set.mem_iUnion.mpr ⟨Fin.last n, p, hp, by
            rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename]; rfl⟩
    rw [heq, lastFallDegree_renameEquiv]
    exact (lastFallDegree_disjoint_union_le T₁ T₂).trans
      (max_le (ih (fun i ↦ S i.castSucc) (fun i ↦ hB i.castSucc)) (hB (Fin.last n)))

end DisjointVariables

end

end Papers.arxiv_2201_00653
