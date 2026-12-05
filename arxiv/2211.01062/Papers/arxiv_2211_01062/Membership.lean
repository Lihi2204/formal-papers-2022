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

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structured Membership Test for RFE Vanishing Ideals and Applications

This module formalizes Section 4 (`s.test.tex`) and Theorem 4 (`thm.ideal.membership` in
`s.intro.tex`):

- `zoom_lemma_multilinear_symbolic`, `zoom_lemma_multilinear` (`lem.multi-zsub-deriv.mlin`):
  specialization of the Zoom Lemma to multilinear polynomials and disjoint `K, L`.
- `exists_multilinear_cored_decomp` (`claim.vangen-multiaffine-coreform` and `.claim`):
  multilinear division modulo multilinear elements of `Van[RFE^k_l]` to a `(d + k - l, l)`-cored
  polynomial.
- `exists_disjoint_sets_single_monomial` (`claim.rfe-hits-multiaffine-coreform`): isolating a
  single monomial from a nonzero `(d + k - l, l)`-cored degree-`d` multilinear polynomial.
- `membership_test_homog_symbolic`, `membership_test_homog` (`thm.ideal.membership.homogcase`):
  exact membership criterion for nonzero homogeneous multilinear polynomials.
- `membership_test_symbolic`, `membership_test` (`thm.ideal.membership`):
  exact membership criterion for general multilinear polynomials using a set `Z` of at least
  `n - k - l - 1` nonzero field elements.
- `ReadOnceFormula` and `rfe_hits_readOnceFormula_symbolic` (`s.test.tex` L371-412):
  `RFE^0_1` hits every nonzero read-once arithmetic formula.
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

private theorem finsupp_degree_sum {ι σ : Type*} (s : Finset ι) (f : ι → σ →₀ ℕ) :
    (∑ i ∈ s, f i).degree = ∑ i ∈ s, (f i).degree := by
  simp [finsupp_degree_eq_weight, map_sum]

/-! ### Multilinear Zoom Lemma (`lem.multi-zsub-deriv.mlin`) -/

section MultilinearZoom

variable {F : Type*} [Field F] {n : ℕ}

/-- **Multilinear Zoom Lemma (symbolic form)** (`s.test.tex`, Lemma `lem.multi-zsub-deriv.mlin`):
for disjoint `K, L ⊆ Fin n`, multilinear `p`, and scalar `z ∈ F`, if
`(∂ p / ∂ L)|_{K ← 0}` is nonzero at `x_i ↦ z · rfeTestPoint a K L i`, then `RFE^{|K|}_{|L|}`
symbolically hits `p`. -/
theorem zoom_lemma_multilinear_symbolic {a : Fin n → F} (ha : Function.Injective a)
    {K L : Finset (Fin n)} (hdisj : Disjoint K L)
    {p : MvPolynomial (Fin n) F} (hp : IsMultilinear p)
    {z : F} (heval : eval (fun i => z * rfeTestPoint a K L i) (partialZero L K p) ≠ 0) :
    RFESymbolicHits a K.card L.card p := by
  let dStar : DegreePattern (K ∪ L) := fun j => if j.1 ∈ L then 1 else 0
  have hext : IsExtremal K L p dStar :=
    isExtremal_of_isMultilinear hp
      (fun j _ hjL => by simp [dStar, hjL])
      (fun j hjL _ => by simp [dStar, hjL])
  rw [partialZero_eq_patternCoeff hdisj hp] at heval
  exact zoom_lemma_symbolic ha K L hext heval

/-- **Multilinear Zoom Lemma (pointwise form over infinite fields)**
(`s.test.tex`, Lemma `lem.multi-zsub-deriv.mlin`). -/
theorem zoom_lemma_multilinear [Infinite F] {a : Fin n → F} (ha : Function.Injective a)
    {K L : Finset (Fin n)} (hdisj : Disjoint K L)
    {p : MvPolynomial (Fin n) F} (hp : IsMultilinear p)
    {z : F} (heval : eval (fun i => z * rfeTestPoint a K L i) (partialZero L K p) ≠ 0) :
    RFEHits a K.card L.card p :=
  rfeHits_iff_rfeSymbolicHits.mpr (zoom_lemma_multilinear_symbolic ha hdisj hp heval)

end MultilinearZoom

/-! ### Multilinear core reduction and single-monomial isolation -/

section MultilinearCore

variable {F : Type*} [Field F] {n : ℕ}

/-- **Single-monomial multilinear elimination** (`s.test.tex`, Claim
`claim.vangen-multiaffine-coreform.claim`):
given `l < d < n - k`, a core `C` of size `d + k - l`, and a multilinear degree-`d` monomial `m`
with more than `l` variables outside `C`, `monomial m 1` equals a degree-`d` homogeneous
multilinear polynomial of strictly smaller non-core degree modulo a degree-`d` homogeneous
multilinear element of `rfeSymbolicIdeal a k l`. -/
theorem exists_multilinear_lower_noncore {a : Fin n → F} (ha : Function.Injective a)
    {k l d : ℕ} (hld : l < d) {C : Finset (Fin n)} (hCcard : C.card = d + k - l)
    {m : Fin n →₀ ℕ} (hmul : ∀ i : Fin n, m i ≤ 1) (hdeg : m.degree = d)
    (hviol : l < (m.support \ C).card) :
    ∃ (p0 r : MvPolynomial (Fin n) F),
      monomial m (1 : F) = p0 + r ∧
      p0 ∈ rfeSymbolicIdeal a k l ∧
      IsMultilinear p0 ∧ p0.IsHomogeneous d ∧
      IsMultilinear r ∧ r.IsHomogeneous d ∧
      ∀ m' ∈ r.support, (m'.filter (· ∉ C)).degree < (m.filter (· ∉ C)).degree := by
  classical
  -- Choose L ⊆ m.support \ C of size l + 1.
  obtain ⟨L, hLsub, hLcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hviol)
  have hLC : Disjoint L C :=
    Finset.disjoint_left.mpr fun i hiL => (Finset.mem_sdiff.mp (hLsub hiL)).2
  have hmcard : m.support.card = d := by
    have : m.degree = ∑ i ∈ m.support, 1 := by
      rw [Finsupp.degree_apply]
      refine Finset.sum_congr rfl fun i hi => ?_
      have h1 := hmul i; have h2 := Finsupp.mem_support_iff.mp hi; omega
    simpa using this.symm.trans hdeg
  -- There are at most d - (l + 1) variables in m.support ∩ C, so |C \ m.support| ≥ k + 1.
  have hCdiff_card : k + 1 ≤ (C \ m.support).card := by
    have h1 : (m.support \ C).card + (m.support ∩ C).card = m.support.card :=
      Finset.card_sdiff_add_card_inter m.support C
    have h2 : (C \ m.support).card + (C ∩ m.support).card = C.card :=
      Finset.card_sdiff_add_card_inter C m.support
    rw [Finset.inter_comm] at h2
    omega
  obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hCdiff_card
  have hKC : K ⊆ C := hKsub.trans Finset.sdiff_subset
  have hKL : Disjoint L K := hLC.mono_right hKC
  let S : Finset (Fin n) := L ∪ K
  have hScard : S.card = k + l + 2 := by
    rw [Finset.card_union_of_disjoint hKL, hLcard, hKcard]; omega
  let idx : Fin (k + l + 2) → Fin n := S.orderEmbOfFin hScard
  have hinj : Function.Injective idx := (S.orderEmbOfFin hScard).injective
  have himg : Finset.univ.image idx = S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, idx]
    constructor
    · rintro ⟨j, rfl⟩; exact S.orderEmbOfFin_mem hScard j
    · intro hx
      have hrange := Finset.range_orderEmbOfFin S hScard
      have : x ∈ Set.range (S.orderEmbOfFin hScard) := hrange ▸ hx
      exact this
  let q : MvPolynomial (Fin n) F := evc a k l idx
  let mL : Fin n →₀ ℕ := ∑ i ∈ L, Finsupp.single i 1
  have hmL_le : mL ≤ m := by
    intro i
    rw [finsupp_finset_sum_apply]
    by_cases hi : i ∈ L
    · rw [Finset.sum_eq_single i]
      · simp only [Finsupp.single_eq_same]
        have hpos := Finsupp.mem_support_iff.mp (Finset.mem_sdiff.mp (hLsub hi)).1
        omega
      · intro j _ hji; simp [hji]
      · intro h; exact absurd hi h
    · rw [Finset.sum_eq_zero fun j hj => by
        have : j ≠ i := fun h => hi (h ▸ hj)
        simp [this]]
      exact Nat.zero_le _
  let m'' : Fin n →₀ ℕ := m - mL
  have hm_split : m'' + mL = m := tsub_add_cancel_of_le hmL_le
  have hc_ne : q.coeff mL ≠ 0 :=
    evc_coeff_subset_ne_zero ha hinj (himg.symm ▸ Finset.subset_union_left) hLcard
  let p0 : MvPolynomial (Fin n) F := monomial m'' (q.coeff mL)⁻¹ * q
  let r : MvPolynomial (Fin n) F := monomial m (1 : F) - p0
  -- Check disjointness of m''.support and S = L ∪ K!
  have hm''_disj : Disjoint m''.support S := by
    rw [Finset.disjoint_left]
    intro i hi hiS
    have hi_supp : i ∈ m.support := by
      rw [Finsupp.mem_support_iff] at hi ⊢
      have h1 : m'' i ≤ m i := by simp only [m'', Finsupp.tsub_apply]; exact Nat.sub_le _ _
      omega
    rcases Finset.mem_union.mp hiS with hiL | hiK
    · -- i ∈ L means mL i = 1 and m i ≤ 1, so m'' i = m i - 1 = 0!
      have hmLi : mL i = 1 := by
        rw [finsupp_finset_sum_apply, Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro h; exact absurd hiL h
      have hmi : m i ≤ 1 := hmul i
      have : m'' i = 0 := by
        simp only [m'', Finsupp.tsub_apply, hmLi]; omega
      exact (Finsupp.mem_support_iff.mp hi) this
    · exact (Finset.mem_sdiff.mp (hKsub hiK)).2 hi_supp
  have hm''_mul : IsMultilinear (monomial m'' (q.coeff mL)⁻¹) := by
    rw [isMultilinear_iff_support]
    intro m' hm' i
    have hmeq : m' = m'' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
    subst hmeq
    have h1 : m'' i ≤ m i := by simp only [m'', Finsupp.tsub_apply]; exact Nat.sub_le _ _
    exact h1.trans (hmul i)
  have hp0_mul : IsMultilinear p0 := by
    refine hm''_mul.mul_of_disjoint (evc_isMultilinear a k l idx) ?_
    intro m₁ hm₁ m₂ hm₂ i
    have hm1eq : m₁ = m'' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₁)
    subst hm1eq
    by_cases hi : i ∈ m''.support
    · right
      by_contra hnz
      have hiS : i ∈ S := himg ▸ (evc_support_props a k l idx m₂ hm₂).2.2 i
        (Finsupp.mem_support_iff.mpr hnz)
      exact Finset.disjoint_left.mp hm''_disj hi hiS
    · exact Or.inl (Finsupp.notMem_support_iff.mp hi)
  have hmL_deg : mL.degree = l + 1 := by
    rw [finsupp_degree_sum]; simp [Finsupp.degree_single, hLcard]
  have hm''_deg : m''.degree = d - (l + 1) := by
    have h1 := congrArg Finsupp.degree hm_split
    rw [finsupp_degree_add, hmL_deg, hdeg] at h1
    omega
  have hp0_hom : p0.IsHomogeneous d := by
    have h1 : (monomial m'' (q.coeff mL)⁻¹).IsHomogeneous (d - (l + 1)) := fun m' hm' => by
      rw [MvPolynomial.coeff_monomial] at hm'
      split_ifs at hm' with h
      · subst h; rw [← finsupp_degree_eq_weight]; exact hm''_deg
      · exact absurd rfl hm'
    have h2 : q.IsHomogeneous (l + 1) := evc_isHomogeneous a k l idx
    have hmul_hom := h1.mul h2
    have hadd : d - (l + 1) + (l + 1) = d := by omega
    rwa [hadd] at hmul_hom
  have hm_mul : IsMultilinear (monomial m (1 : F)) :=
    isMultilinear_iff_support.mpr fun m' hm' i => by
      have hmeq : m' = m := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
      exact hmeq ▸ hmul i
  have hm_hom : (monomial m (1 : F)).IsHomogeneous d := fun m' hm' => by
    rw [MvPolynomial.coeff_monomial] at hm'
    split_ifs at hm' with h
    · subst h; rw [← finsupp_degree_eq_weight]; exact hdeg
    · exact absurd rfl hm'
  have hr_mul : IsMultilinear r := hm_mul.sub hp0_mul
  have hr_hom : r.IsHomogeneous d := hm_hom.sub hp0_hom
  refine ⟨p0, r, by simp [r], Ideal.mul_mem_left _ _ (evc_mem_rfeSymbolicIdeal a k l idx),
    hp0_mul, hp0_hom, hr_mul, hr_hom, ?_⟩
  -- Non-core degree drops strictly on r.support!
  have hp0_coeff_m : p0.coeff m = 1 := by
    simp only [p0, MvPolynomial.coeff_monomial_mul']
    have hle : m'' ≤ m := tsub_le_self
    have hsub : m - m'' = mL := by
      ext i
      have h1 := congrArg (fun f : Fin n →₀ ℕ => f i) hm_split
      simp only [Finsupp.tsub_apply, Finsupp.add_apply] at h1 ⊢
      omega
    rw [ite_eq_left hle, hsub, inv_mul_cancel₀ hc_ne]
  intro m' hm'
  have hne : m' ≠ m := by
    intro hmeq; subst hmeq
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial,
      ite_eq_left rfl, hp0_coeff_m, sub_self] at hm'
    exact hm' rfl
  have hm'_p0 : m' ∈ p0.support := by
    rw [MvPolynomial.mem_support_iff] at hm' ⊢
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, ite_eq_right hne.symm, zero_sub] at hm'
    exact neg_ne_zero.mp hm'
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial_mul'] at hm'_p0
  split_ifs at hm'_p0 with hle
  · have hm1_supp : m' - m'' ∈ q.support :=
    MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm'_p0)
    have ⟨hmul1, hdeg1, hsub1⟩ := evc_support_props a k l idx (m' - m'') hm1_supp
    have hm1_ne : m' - m'' ≠ mL := by
      intro heq; apply hne; rw [← hm_split, ← heq, add_tsub_cancel_of_le hle]
    have hm'_eq : m' = m'' + (m' - m'') := (add_tsub_cancel_of_le hle).symm
    have hfilt_add : ∀ x y : Fin n →₀ ℕ,
        ((x + y).filter (· ∉ C)).degree =
          (x.filter (· ∉ C)).degree + (y.filter (· ∉ C)).degree := fun x y => by
      have hfeq : (x + y).filter (· ∉ C) = x.filter (· ∉ C) + y.filter (· ∉ C) := by
        ext i; simp only [Finsupp.filter_apply, Finsupp.add_apply]; split_ifs <;> simp
      rw [hfeq, finsupp_degree_add]
    rw [hm'_eq, hfilt_add, ← hm_split, hfilt_add]
    refine Nat.add_lt_add_left ?_ _
    have hmL_filt : mL.filter (· ∉ C) = mL := by
      ext i
      rw [Finsupp.filter_apply]
      by_cases hi : i ∈ C
      · rw [ite_eq_right (by simp [hi])]
        symm
        rw [finsupp_finset_sum_apply]
        refine Finset.sum_eq_zero fun j hj => ?_
        have : j ≠ i := fun h => (Finset.disjoint_left.mp hLC hj) (h ▸ hi)
        simp [this]
      · rw [ite_eq_left hi]
    rw [hmL_filt, hmL_deg]
    have hexC : ∃ c ∈ (m' - m'').support, c ∈ C := by
      by_contra hnoC
      push Not at hnoC
      have hsubL : (m' - m'').support ⊆ L := by
        intro i hi
        have hiS : i ∈ S := himg ▸ hsub1 i hi
        exact (Finset.mem_union.mp hiS).resolve_right (fun hiK => hnoC i hi (hKC hiK))
      have hcard1 : (m' - m'').support.card = l + 1 := by
        have : (m' - m'').degree = ∑ i ∈ (m' - m'').support, 1 := by
          rw [Finsupp.degree_apply]
          refine Finset.sum_congr rfl fun i hi => ?_
          have h1 := hmul1 i; have h2 := Finsupp.mem_support_iff.mp hi; omega
        simpa using this.symm.trans hdeg1
      have hsupp_eq : (m' - m'').support = L := Finset.eq_of_subset_of_card_le hsubL (by omega)
      apply hm1_ne
      ext i
      rw [finsupp_finset_sum_apply]
      by_cases hi : i ∈ L
      · rw [Finset.sum_eq_single i]
        · simp only [Finsupp.single_eq_same]
          have h1 := hmul1 i; have h2 : i ∈ (m' - m'').support := hsupp_eq ▸ hi
          have h3 := Finsupp.mem_support_iff.mp h2; omega
        · intro j _ hji; simp [hji]
        · intro h; exact absurd hi h
      · have h0 : (m' - m'') i = 0 := by
          by_contra h; exact hi (hsupp_eq ▸ Finsupp.mem_support_iff.mpr h)
        rw [h0]
        symm
        refine Finset.sum_eq_zero fun j hj => ?_
        have : j ≠ i := fun h => hi (h ▸ hj)
        simp [this]
    obtain ⟨c, hc_supp, hcC⟩ := hexC
    have hlt_deg : ((m' - m'').filter (· ∉ C)).degree < (m' - m'').degree := by
      rw [Finsupp.degree_apply, Finsupp.degree_apply]
      have hsub : ((m' - m'').filter (· ∉ C)).support ⊆ (m' - m'').support := by
        intro i hi
        rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hi
        by_cases h : i ∉ C
        · rw [ite_eq_left h] at hi
          exact Finsupp.mem_support_iff.mpr hi
        · rw [ite_eq_right h] at hi
          exact absurd rfl hi
      have hsplit_sum := Finset.sum_sdiff hsub (f := fun i => (m' - m'') i)
      have hleft_eq :
          ∑ i ∈ ((m' - m'').filter (· ∉ C)).support, ((m' - m'').filter (· ∉ C)) i =
            ∑ i ∈ ((m' - m'').filter (· ∉ C)).support, (m' - m'') i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hi
        by_cases h : i ∉ C
        · rw [Finsupp.filter_apply, ite_eq_left h]
        · rw [ite_eq_right h] at hi
          exact absurd rfl hi
      rw [hleft_eq, ← hsplit_sum]
      have hc_in_sdiff : c ∈ (m' - m'').support \ ((m' - m'').filter (· ∉ C)).support := by
        rw [Finset.mem_sdiff]
        refine ⟨hc_supp, ?_⟩
        rw [Finsupp.mem_support_iff, Finsupp.filter_apply, ite_eq_right (by simp [hcC])]
        simp
      have hpos : 0 < (m' - m'') c := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hc_supp)
      have hsum_pos : 0 < ∑ i ∈ (m' - m'').support \ ((m' - m'').filter (· ∉ C)).support,
          (m' - m'') i :=
        lt_of_lt_of_le hpos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hc_in_sdiff)
      omega
    omega
  · exact absurd rfl hm'_p0

/-- **Multilinear core decomposition** (`s.test.tex`, Claim `claim.vangen-multiaffine-coreform`):
for `l < d < n - k`, every homogeneous degree-`d` multilinear polynomial `p` can be written as
`p0 + r` where `p0, r` are homogeneous degree-`d` multilinear, `p0 ∈ rfeSymbolicIdeal a k l`,
and `r` is `(d + k - l, l)`-cored. -/
theorem exists_multilinear_cored_decomp {a : Fin n → F} (ha : Function.Injective a)
    {k l d : ℕ} (hld : l < d) (hdnk : d + k < n)
    {p : MvPolynomial (Fin n) F} (hmul : IsMultilinear p) (hhom : p.IsHomogeneous d) :
    ∃ (p0 r : MvPolynomial (Fin n) F),
      p = p0 + r ∧
      p0 ∈ rfeSymbolicIdeal a k l ∧
      IsMultilinear p0 ∧ p0.IsHomogeneous d ∧
      IsMultilinear r ∧ r.IsHomogeneous d ∧
      IsCored (d + k - l) l r := by
  classical
  obtain ⟨C, _, hCcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := d + k - l) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  suffices h : ∀ N : ℕ, ∀ p : MvPolynomial (Fin n) F,
      IsMultilinear p → p.IsHomogeneous d →
      (∀ m ∈ p.support, l < (m.support \ C).card → (m.filter (· ∉ C)).degree ≤ N) →
      ∃ (p0 r : MvPolynomial (Fin n) F),
        p = p0 + r ∧ p0 ∈ rfeSymbolicIdeal a k l ∧
        IsMultilinear p0 ∧ p0.IsHomogeneous d ∧
        IsMultilinear r ∧ r.IsHomogeneous d ∧ IsCoredWith C (d + k - l) l r by
    obtain ⟨p0, r, heq, hp0, hp0m, hp0h, hrm, hrh, hrc⟩ :=
      h (p.support.sup fun m => (m.filter (· ∉ C)).degree) p hmul hhom fun m hm _ =>
        Finset.le_sup (f := fun m : Fin n →₀ ℕ => (m.filter (· ∉ C)).degree) hm
    exact ⟨p0, r, heq, hp0, hp0m, hp0h, hrm, hrh, ⟨C, hrc⟩⟩
  intro N
  induction N with
  | zero =>
    intro p hpm hph hbound
    refine ⟨0, p, by simp, Submodule.zero_mem _, isMultilinear_zero,
      MvPolynomial.isHomogeneous_zero _ _ _, hpm, hph, le_of_eq hCcard, fun m hm => ?_⟩
    by_contra hnot
    push Not at hnot
    have h0 := hbound m hm hnot
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le l) hnot)
    have ⟨hi_supp, hiC⟩ := Finset.mem_sdiff.mp hi
    have hpos : 0 < (m.filter (· ∉ C)) i := by
      rw [Finsupp.filter_apply, ite_eq_left hiC]
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_supp)
    have hle : (m.filter (· ∉ C)) i ≤ (m.filter (· ∉ C)).degree :=
      finsupp_le_degree _ _
    omega
  | succ N ih =>
    intro p hpm hph hbound
    let bad : Finset (Fin n →₀ ℕ) :=
      p.support.filter fun m => l < (m.support \ C).card ∧ (m.filter (· ∉ C)).degree = N + 1
    choose q0 qr hsplit hq0_mem hq0m hq0h hqrm hqrh hqrdeg using fun (m : ↥bad) =>
      exists_multilinear_lower_noncore ha hld hCcard
        (isMultilinear_iff_support.mp hpm m.1 (Finset.mem_filter.mp m.2).1)
        (by
          rw [finsupp_degree_eq_weight]
          exact hph (MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp m.2).1))
        (Finset.mem_filter.mp m.2).2.1
    let p0_step : MvPolynomial (Fin n) F := ∑ m : ↥bad, MvPolynomial.C (p.coeff m.1) * q0 m
    let p1 : MvPolynomial (Fin n) F :=
      (∑ m ∈ p.support \ bad, monomial m (p.coeff m)) +
      ∑ m : ↥bad, MvPolynomial.C (p.coeff m.1) * qr m
    have hp_eq : p = p0_step + p1 := by
      have hp_split :
          p = (∑ m ∈ p.support \ bad, monomial m (p.coeff m)) +
            ∑ m : ↥bad, MvPolynomial.C (p.coeff m.1) * monomial m.1 (1 : F) := by
        have hbad : (∑ m : ↥bad, MvPolynomial.C (p.coeff m.1) * monomial m.1 (1 : F)) =
            ∑ m ∈ bad, monomial m (p.coeff m) := by
          rw [Finset.sum_coe_sort bad (fun m => MvPolynomial.C (p.coeff m) * monomial m (1 : F))]
          refine Finset.sum_congr rfl fun m _ => by rw [C_mul_monomial, mul_one]
        rw [hbad, ← Finset.sum_union Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset (Finset.filter_subset _ _)]
        exact p.as_sum
      conv_lhs => rw [hp_split]
      simp only [p0_step, p1]
      rw [add_comm (∑ m : ↥bad, MvPolynomial.C (p.coeff m.1) * q0 m), add_assoc,
        ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun m _ => by rw [← mul_add, hsplit m, add_comm]
    have hp0s_mem : p0_step ∈ rfeSymbolicIdeal a k l :=
      Submodule.sum_mem _ fun m _ => Ideal.mul_mem_left _ _ (hq0_mem m)
    have hp0s_mul : IsMultilinear p0_step :=
      isMultilinear_sum _ fun m _ => (hq0m m).C_mul _
    have hp0s_hom : p0_step.IsHomogeneous d :=
      MvPolynomial.IsHomogeneous.sum _ _ _ fun m _ => by
        simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin n) (p.coeff m.1)).mul (hq0h m)
    have hp1_mul : IsMultilinear p1 := by
      refine (isMultilinear_sum _ fun m hm => ?_).add
        (isMultilinear_sum _ fun m _ => (hqrm m).C_mul _)
      rw [isMultilinear_iff_support]
      intro m' hm' i
      have hmeq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
      exact hmeq ▸ isMultilinear_iff_support.mp hpm m (Finset.mem_sdiff.mp hm).1 i
    have hp1_hom : p1.IsHomogeneous d := by
      refine (MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_).add
        (MvPolynomial.IsHomogeneous.sum _ _ _ fun m _ => ?_)
      · intro m' hm'
        rw [MvPolynomial.coeff_monomial] at hm'
        split_ifs at hm' with h
        · subst h; exact hph (MvPolynomial.mem_support_iff.mp (Finset.mem_sdiff.mp hm).1)
        · exact absurd rfl hm'
      · simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin n) (p.coeff m.1)).mul (hqrh m)
    have hp1_bound : ∀ m ∈ p1.support, l < (m.support \ C).card →
        (m.filter (· ∉ C)).degree ≤ N := by
      intro m hm hviol
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
      · obtain ⟨m0, hm0, hmm0⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum h1)
        have hmeq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmm0)
        subst hmeq
        have ⟨hm_supp, hm_notbad⟩ := Finset.mem_sdiff.mp hm0
        have hle := hbound m hm_supp hviol
        have hne : (m.filter (· ∉ C)).degree ≠ N + 1 := fun heq =>
          hm_notbad (Finset.mem_filter.mpr ⟨hm_supp, hviol, heq⟩)
        omega
      · obtain ⟨m0, _, hmm0⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum h2)
        rw [← smul_eq_C_mul] at hmm0
        have hlt := hqrdeg m0 m (MvPolynomial.support_smul hmm0)
        have hdeg0 := (Finset.mem_filter.mp m0.2).2.2
        omega
    obtain ⟨p0_rest, r, hp1_eq, hp0r_mem, hp0rm, hp0rh, hrm, hrh, hrc⟩ :=
      ih p1 hp1_mul hp1_hom hp1_bound
    refine ⟨p0_step + p0_rest, r, by rw [hp_eq, hp1_eq, add_assoc],
      Submodule.add_mem _ hp0s_mem hp0r_mem, hp0s_mul.add hp0rm, hp0s_hom.add hp0rh, hrm, hrh, hrc⟩

/-- **Single-monomial isolation from a multilinear cored polynomial** (`s.test.tex`, Claim
`claim.rfe-hits-multiaffine-coreform`):
for `l < d < n - k` and a nonzero degree-`d` homogeneous multilinear `(d + k - l, l)`-cored
polynomial `r`, there exist disjoint `K, L ⊆ Fin n` with `|K| = k` and `|L| = l` such that
`partialZero L K r` is a nonzero single monomial. -/
theorem exists_disjoint_sets_single_monomial {k l d : ℕ} (hld : l < d) (hdnk : d + k < n)
    {r : MvPolynomial (Fin n) F} (hr_ne : r ≠ 0) (hmul : IsMultilinear r)
    (hhom : r.IsHomogeneous d) (hcored : IsCored (d + k - l) l r) :
    ∃ (K L : Finset (Fin n)) (m0 : Fin n →₀ ℕ) (c : F),
      Disjoint K L ∧ K.card = k ∧ L.card = l ∧ c ≠ 0 ∧
      (∀ i ∈ K ∪ L, m0 i = 0) ∧ partialZero L K r = monomial m0 c := by
  classical
  obtain ⟨C0, hC0card, hC0mon⟩ := hcored
  -- Find a minimal-cardinality subset C ⊆ C0 that still satisfies ∀ m ∈ r.support, (m.support \
  -- C).card ≤ l.
  -- Equivalently, choose m ∈ r.support maximizing (m.support \ C0).card, and shrink C0 if max < l!
  have hne : r.support.Nonempty := MvPolynomial.support_nonempty.mpr hr_ne
  obtain ⟨m, hm, hm_max⟩ :=
    r.support.exists_max_image (fun m : Fin n →₀ ℕ => (m.support \ C0).card) hne
  have hmcard : m.support.card = d := by
    have hdeg : m.degree = d := by
      rw [finsupp_degree_eq_weight]; exact hhom (MvPolynomial.mem_support_iff.mp hm)
    have : m.degree = ∑ i ∈ m.support, 1 := by
      rw [Finsupp.degree_apply]
      refine Finset.sum_congr rfl fun i hi => ?_
      have h1 := isMultilinear_iff_support.mp hmul m hm i
      have h2 := Finsupp.mem_support_iff.mp hi; omega
    simpa using this.symm.trans hdeg
  -- Choose L ⊆ m.support of size l containing m.support \ C0.
  have hsdiff_le : (m.support \ C0).card ≤ l := hC0mon m hm
  have hneed : l - (m.support \ C0).card ≤ (m.support ∩ C0).card := by
    have h1 := Finset.card_sdiff_add_card_inter m.support C0
    omega
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hneed
  let L : Finset (Fin n) := (m.support \ C0) ∪ E
  have hdisjE : Disjoint (m.support \ C0) E := Finset.disjoint_left.mpr fun i hi hiE =>
    (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp (hEsub hiE)).2
  have hLcard : L.card = l := by
    rw [Finset.card_union_of_disjoint hdisjE, hEcard]; omega
  have hLsub_m : L ⊆ m.support :=
    Finset.union_subset Finset.sdiff_subset (hEsub.trans Finset.inter_subset_left)
  -- Define C1 := C0 \ E, so m.support \ C1 = L, and every m' ∈ r.support has (m'.support \ C1).card
  -- ≤ l!
  -- Wait: shrinking C0 by E adds at most |E| = l - max elements to m'.support \ C0, so ≤ max + |E|
  -- = l!
  let C1 : Finset (Fin n) := C0 \ E
  have hC1_disj : Disjoint L C1 := by
    rw [Finset.disjoint_left]
    intro i hiL hiC1
    have ⟨hiC0, hiE⟩ := Finset.mem_sdiff.mp hiC1
    rcases Finset.mem_union.mp hiL with h1 | h2
    · exact (Finset.mem_sdiff.mp h1).2 hiC0
    · exact hiE h2
  have hC1_card : C1.card ≤ d + k - l := (Finset.card_le_card Finset.sdiff_subset).trans hC0card
  have hC1_mon : ∀ m' ∈ r.support, (m'.support \ C1).card ≤ l := fun m' hm' => by
    have hsub : m'.support \ C1 ⊆ (m'.support \ C0) ∪ E := fun i hi => by
      have ⟨hi1, hi2⟩ := Finset.mem_sdiff.mp hi
      by_cases hiE : i ∈ E
      · exact Finset.mem_union_right _ hiE
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi1, fun hiC0 =>
          hi2 (Finset.mem_sdiff.mpr ⟨hiC0, hiE⟩)⟩)
    calc (m'.support \ C1).card
        ≤ ((m'.support \ C0) ∪ E).card := Finset.card_le_card hsub
      _ ≤ (m'.support \ C0).card + E.card := Finset.card_union_le _ _
      _ ≤ (m.support \ C0).card + (l - (m.support \ C0).card) := by
          rw [hEcard]; exact Nat.add_le_add_right (hm_max m' hm') _
      _ = l := Nat.add_sub_of_le hsdiff_le
  -- Extend C1 (disjoint from L) to a set C of size d + k - l inside Lᶜ!
  -- First include m.support \ L (which is already ⊆ C1! Wait: m.support \ L = (m.support ∩ C0) \ E
  -- ⊆ C1!).
  have hmL_sub_C1 : m.support \ L ⊆ C1 := fun i hi => by
    have ⟨him, hiL⟩ := Finset.mem_sdiff.mp hi
    rw [Finset.mem_sdiff]
    refine ⟨?_, fun hiE => hiL (Finset.mem_union_right _ hiE)⟩
    by_contra hiC0
    exact hiL (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨him, hiC0⟩))
  have hC1_sub_Lc : C1 ⊆ Lᶜ :=
    fun i hi => Finset.mem_compl.mpr (Finset.disjoint_right.mp hC1_disj hi)
  have hLc_card : (Lᶜ \ C1).card ≥ (d + k - l) - C1.card := by
    have h1 := Finset.card_sdiff_of_subset hC1_sub_Lc
    have h2 := Finset.card_compl L
    rw [Fintype.card_fin, hLcard] at h2
    omega
  obtain ⟨Fadd, hFadd_sub, hFadd_card⟩ := Finset.exists_subset_card_eq hLc_card
  let C : Finset (Fin n) := C1 ∪ Fadd
  have hC1F_disj : Disjoint C1 Fadd := Finset.disjoint_left.mpr fun i hi1 hi2 =>
    (Finset.mem_sdiff.mp (hFadd_sub hi2)).2 hi1
  have hCcard : C.card = d + k - l := by
    rw [Finset.card_union_of_disjoint hC1F_disj, hFadd_card]; omega
  have hCL_disj : Disjoint C L := by
    rw [Finset.disjoint_left]
    intro i hiC hiL
    rcases Finset.mem_union.mp hiC with h1 | h2
    · exact Finset.disjoint_right.mp hC1_disj h1 hiL
    · exact Finset.mem_compl.mp (Finset.mem_sdiff.mp (hFadd_sub h2)).1 hiL
  have hCmon : ∀ m' ∈ r.support, (m'.support \ C).card ≤ l := fun m' hm' =>
    (Finset.card_le_card
      (Finset.sdiff_subset_sdiff Finset.Subset.rfl Finset.subset_union_left)).trans
      (hC1_mon m' hm')
  -- Set K := C \ m.support! Check |K| = k!
  let K : Finset (Fin n) := C \ m.support
  have hmL_eq : m.support ∩ C = m.support \ L := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨him, hiC⟩; exact ⟨him, Finset.disjoint_left.mp hCL_disj hiC⟩
    · rintro ⟨him, hiL⟩; exact ⟨him,
      Finset.subset_union_left (hmL_sub_C1 (Finset.mem_sdiff.mpr ⟨him, hiL⟩))⟩
  have hKcard : K.card = k := by
    have h1 : (C \ m.support).card + (C ∩ m.support).card = C.card :=
      Finset.card_sdiff_add_card_inter C m.support
    rw [Finset.inter_comm, hmL_eq, Finset.card_sdiff_of_subset hLsub_m, hmcard, hLcard,
      hCcard] at h1
    change (C \ m.support).card = k
    omega
  have hdisjKL : Disjoint K L := hCL_disj.mono_left Finset.sdiff_subset
  -- Show partialZero L K r is the single monomial m.filter (· ∉ K ∪ L) with coeff r.coeff m!
  let m0 : Fin n →₀ ℕ := m.filter (· ∉ K ∪ L)
  refine ⟨K, L, m0, r.coeff m, hdisjKL, hKcard, hLcard, MvPolynomial.mem_support_iff.mp hm,
    fun i hi => by rw [Finsupp.filter_apply, ite_eq_right (not_not.mpr hi)], ?_⟩
  rw [partialZero_eq_patternCoeff hdisjKL hmul]
  let dStar : DegreePattern (K ∪ L) := fun j => if j.1 ∈ L then 1 else 0
  have hmatch_m : matchesPattern dStar m := fun ⟨j, hj⟩ => by
    by_cases hjL : j ∈ L
    · simp only [dStar, ite_eq_left hjL]
      have h1 := isMultilinear_iff_support.mp hmul m hm j
      have h2 := Finsupp.mem_support_iff.mp (hLsub_m hjL)
      omega
    · simp only [dStar, ite_eq_right hjL]
      have hjK : j ∈ K := (Finset.mem_union.mp hj).resolve_right hjL
      exact Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hjK).2
  have hunique : ∀ m' ∈ r.support, matchesPattern dStar m' → m' = m := by
    intro m' hm' hmatch'
    have hm'card : m'.support.card = d := by
      have hdeg' : m'.degree = d := by
        rw [finsupp_degree_eq_weight]; exact hhom (MvPolynomial.mem_support_iff.mp hm')
      have : m'.degree = ∑ i ∈ m'.support, 1 := by
        rw [Finsupp.degree_apply]
        refine Finset.sum_congr rfl fun i hi => ?_
        have h1 := isMultilinear_iff_support.mp hmul m' hm' i
        have h2 := Finsupp.mem_support_iff.mp hi; omega
      simpa using this.symm.trans hdeg'
    -- L ⊆ m'.support \ C, and (m'.support \ C).card ≤ l = L.card, so m'.support \ C = L!
    have hLsub_sdiff : L ⊆ m'.support \ C := fun i hiL => by
      rw [Finset.mem_sdiff]
      refine ⟨Finsupp.mem_support_iff.mpr ?_, Finset.disjoint_right.mp hCL_disj hiL⟩
      have h1 := hmatch' ⟨i, Finset.mem_union_right K hiL⟩
      simp [dStar, hiL] at h1
      omega
    have hm'sdiff_eq : m'.support \ C = L :=
      (Finset.eq_of_subset_of_card_le hLsub_sdiff (by
        have hle := hCmon m' hm'
        rw [hLcard]
        exact hle)).symm
    -- Also m'.support ∩ K = ∅, so m'.support ∩ C ⊆ C \ K = m.support ∩ C!
    have hm'C_sub : m'.support ∩ C ⊆ m.support ∩ C := fun i hi => by
      have ⟨him', hiC⟩ := Finset.mem_inter.mp hi
      refine Finset.mem_inter.mpr ⟨?_, hiC⟩
      by_contra him
      have hiK : i ∈ K := Finset.mem_sdiff.mpr ⟨hiC, him⟩
      have h0 := hmatch' ⟨i, Finset.mem_union_left L hiK⟩
      have hiL : i ∉ L := Finset.disjoint_left.mp hdisjKL hiK
      simp only [dStar, ite_eq_right hiL] at h0
      exact (Finsupp.mem_support_iff.mp him') h0
    have hm'_sub_m : m'.support ⊆ m.support := fun i hi => by
      by_cases hiC : i ∈ C
      · exact (Finset.mem_inter.mp (hm'C_sub (Finset.mem_inter.mpr ⟨hi, hiC⟩))).1
      · have hiL : i ∈ L := hm'sdiff_eq ▸ Finset.mem_sdiff.mpr ⟨hi, hiC⟩
        exact hLsub_m hiL
    have hsupp_eq : m'.support = m.support := Finset.eq_of_subset_of_card_le hm'_sub_m (by omega)
    ext i
    by_cases hi : i ∈ m.support
    · have h1 := isMultilinear_iff_support.mp hmul m' hm' i
      have h2 := isMultilinear_iff_support.mp hmul m hm i
      have h3 := Finsupp.mem_support_iff.mp (hsupp_eq.symm ▸ hi)
      have h4 := Finsupp.mem_support_iff.mp hi
      omega
    · rw [Finsupp.notMem_support_iff.mp (hsupp_eq.symm ▸ hi), Finsupp.notMem_support_iff.mp hi]
  rw [patternCoeff_eq_sum, Finset.sum_eq_single m]
  · intro m' hm' hne'
    exfalso
    rw [Finset.mem_filter] at hm'
    exact hne' (hunique m' hm'.1 hm'.2)
  · intro hnot
    exfalso
    exact hnot (Finset.mem_filter.mpr ⟨hm, hmatch_m⟩)

end MultilinearCore

/-! ### Membership test (`thm.ideal.membership.homogcase`, `thm.ideal.membership`) -/

section MembershipTest

variable {F : Type*} [Field F] {n : ℕ}

/-- **Homogeneous multilinear membership test (symbolic form)** (`s.test.tex`, Theorem
`thm.ideal.membership.homogcase`):
a nonzero homogeneous degree-`d` multilinear polynomial `p` belongs to `rfeSymbolicIdeal a k l`
iff `l < d`, `d + k < n`, and `(∂ p / ∂ L)|_{K ← 0}` vanishes at `rfeTestPoint a K L` for all
disjoint `K, L` of sizes `k, l`. -/
theorem membership_test_homog_symbolic {a : Fin n → F} (ha : Function.Injective a) {k l d : ℕ}
    {p : MvPolynomial (Fin n) F} (hp_ne : p ≠ 0) (hmul : IsMultilinear p)
    (hhom : p.IsHomogeneous d) :
    p ∈ rfeSymbolicIdeal a k l ↔
      (l < d ∧ d + k < n) ∧
      ∀ K L : Finset (Fin n), Disjoint K L → K.card = k → L.card = l →
        eval (rfeTestPoint a K L) (partialZero L K p) = 0 := by
  classical
  constructor
  · intro hp
    -- Condition 1: l < d and d + k < n.
    have hld : l < d := by
      by_contra hle
      have htot : p.totalDegree ≤ l := by
        rw [MvPolynomial.totalDegree]
        refine (Finset.sup_le fun m hm => ?_).trans (Nat.le_of_not_lt hle)
        rw [Finsupp.sum, ← Finsupp.degree_apply, finsupp_degree_eq_weight]
        exact le_of_eq (hhom (MvPolynomial.mem_support_iff.mp hm))
      exact rfe_hits_low_degree_symbolic ha hp_ne htot hp
    have hdnk : d + k < n := by
      by_contra hge
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hp_ne
      have hmcard : m.support.card = d := by
        have hdeg : m.degree = d := by
          rw [finsupp_degree_eq_weight]; exact hhom (MvPolynomial.mem_support_iff.mp hm)
        have : m.degree = ∑ i ∈ m.support, 1 := by
          rw [Finsupp.degree_apply]
          refine Finset.sum_congr rfl fun i hi => ?_
          have h1 := isMultilinear_iff_support.mp hmul m hm i
          have h2 := Finsupp.mem_support_iff.mp hi; omega
        simpa using this.symm.trans hdeg
      let K : Finset (Fin n) := m.supportᶜ
      have hKcard : K.card ≤ k := by
        have := Finset.card_compl m.support
        rw [Fintype.card_fin, hmcard] at this
        change m.supportᶜ.card ≤ k
        omega
      have hzero_eq : partialZero ∅ K p = monomial m (p.coeff m) := by
        ext m'
        rw [partialZero_empty, coeff_zeroSub, MvPolynomial.coeff_monomial]
        by_cases hK : ∀ j ∈ K, m' j = 0
        · rw [ite_eq_left hK]
          by_cases hmeq : m = m'
          · subst hmeq; rw [ite_eq_left rfl]
          · rw [ite_eq_right hmeq]
            by_contra hnz
            have hm'supp : m' ∈ p.support := MvPolynomial.mem_support_iff.mpr hnz
            have hm'sub : m'.support ⊆ m.support := fun i hi => by
              by_contra hnot
              exact (Finsupp.mem_support_iff.mp hi) (hK i (Finset.mem_compl.mpr hnot))
            have hm'card : m'.support.card = d := by
              have hdeg' : m'.degree = d := by
                rw [finsupp_degree_eq_weight]; exact hhom hnz
              have : m'.degree = ∑ i ∈ m'.support, 1 := by
                rw [Finsupp.degree_apply]
                refine Finset.sum_congr rfl fun i hi => ?_
                have h1 := isMultilinear_iff_support.mp hmul m' hm'supp i
                have h2 := Finsupp.mem_support_iff.mp hi; omega
              simpa using this.symm.trans hdeg'
            have hseq : m'.support = m.support := Finset.eq_of_subset_of_card_le hm'sub (by omega)
            apply hmeq
            ext i
            by_cases hi : i ∈ m.support
            · have h1 := isMultilinear_iff_support.mp hmul m hm i
              have h2 := isMultilinear_iff_support.mp hmul m' hm'supp i
              have h3 := Finsupp.mem_support_iff.mp hi
              have h4 := Finsupp.mem_support_iff.mp (hseq.symm ▸ hi)
              omega
            · rw [Finsupp.notMem_support_iff.mp hi, Finsupp.notMem_support_iff.mp (hseq.symm ▸ hi)]
        · rw [ite_eq_right hK, ite_eq_right]
          rintro rfl
          exact hK fun j hj => Finsupp.notMem_support_iff.mp (Finset.mem_compl.mp hj)
      have heval_ne : eval (fun i => (1 : F) * rfeTestPoint a K ∅ i) (partialZero ∅ K p) ≠ 0 := by
        rw [hzero_eq, MvPolynomial.eval_monomial]
        refine mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) ?_
        rw [Finsupp.prod]
        refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
        rw [one_mul]
        exact pow_ne_zero _ (rfeTestPoint_ne_zero ha K ∅ (by simp [K, hi]))
      have hhit := zoom_lemma_multilinear_symbolic ha (Finset.disjoint_empty_right K) hmul heval_ne
      exact hhit (rfeSymbolicIdeal_antitone hKcard (Nat.zero_le l) hp)
    -- Condition 2: contrapositive of zoom_lemma_multilinear_symbolic with z = 1!
    refine ⟨⟨hld, hdnk⟩, fun K L hdisj hK hL => ?_⟩
    by_contra hne
    have hne1 : eval (fun i => (1 : F) * rfeTestPoint a K L i) (partialZero L K p) ≠ 0 := by
      simpa using hne
    have hhit := zoom_lemma_multilinear_symbolic ha hdisj hmul hne1
    rw [hK, hL] at hhit
    exact hhit hp
  · rintro ⟨⟨hld, hdnk⟩, hcond2⟩
    obtain ⟨p0, r, rfl, hp0_ideal, hp0_mul, _, hr_mul, hr_hom, hr_cored⟩ :=
      exists_multilinear_cored_decomp ha hld hdnk hmul hhom
    by_cases hr0 : r = 0
    · simpa [hr0] using hp0_ideal
    · exfalso
      obtain ⟨K, L, m0, c, hdisj, hKcard, hLcard, hc_ne, hm0_zero, hpart_r⟩ :=
        exists_disjoint_sets_single_monomial hld hdnk hr0 hr_mul hr_hom hr_cored
      have hp0_zero : eval (rfeTestPoint a K L) (partialZero L K p0) = 0 := by
        by_contra hne
        have hne1 : eval (fun i => (1 : F) * rfeTestPoint a K L i) (partialZero L K p0) ≠ 0 := by
          simpa using hne
        have hhit := zoom_lemma_multilinear_symbolic ha hdisj hp0_mul hne1
        rw [hKcard, hLcard] at hhit
        exact hhit hp0_ideal
      have hp_zero := hcond2 K L hdisj hKcard hLcard
      rw [partialZero_add, map_add, hp0_zero, zero_add, hpart_r,
        MvPolynomial.eval_monomial] at hp_zero
      apply mul_ne_zero hc_ne _ hp_zero
      rw [Finsupp.prod]
      refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
      have hiKL : i ∉ K ∪ L := fun h => (Finsupp.mem_support_iff.mp hi) (hm0_zero i h)
      exact pow_ne_zero _ (rfeTestPoint_ne_zero ha K L hiKL)

/-- **Homogeneous multilinear membership test (pointwise form over infinite fields)**
(`s.test.tex`, Theorem `thm.ideal.membership.homogcase`). -/
theorem membership_test_homog [Infinite F] {a : Fin n → F} (ha : Function.Injective a) {k l d : ℕ}
    {p : MvPolynomial (Fin n) F} (hp_ne : p ≠ 0) (hmul : IsMultilinear p)
    (hhom : p.IsHomogeneous d) :
    p ∈ rfeVanishingIdeal a k l ↔
      (l < d ∧ d + k < n) ∧
      ∀ K L : Finset (Fin n), Disjoint K L → K.card = k → L.card = l →
        eval (rfeTestPoint a K L) (partialZero L K p) = 0 := by
  rw [rfeVanishingIdeal_eq_rfeSymbolicIdeal]
  exact membership_test_homog_symbolic ha hp_ne hmul hhom

private theorem eval_partialZero_scale_homog {K L : Finset (Fin n)} (hdisj : Disjoint K L)
    {l d : ℕ} {q : MvPolynomial (Fin n) F} (hmul : IsMultilinear q) (hhom : q.IsHomogeneous d)
    (hld : l ≤ d) (hL : L.card = l) (lam : Fin n → F) (z : F) :
    eval (fun i => z * lam i) (partialZero L K q) =
      z ^ (d - l) * eval lam (partialZero L K q) := by
  have hhom_pz : (partialZero L K q).IsHomogeneous (d - l) := by
    rw [partialZero_eq_patternCoeff hdisj hmul]
    intro m' hm'
    rw [coeff_patternCoeff] at hm'
    split_ifs at hm' with hzero
    · have hdeg : (m' + ∑ j : ↥(K ∪ L), Finsupp.single j.1 (if j.1 ∈ L then 1 else 0)).degree =
      d := by
        rw [finsupp_degree_eq_weight]; exact hhom hm'
      have hsum_deg : (∑ j : ↥(K ∪ L), Finsupp.single j.1 (if j.1 ∈ L then 1 else 0)).degree =
        l := by
        rw [finsupp_degree_sum]
        have hsum_eq :
            (∑ j : ↥(K ∪ L), (Finsupp.single j.1 (if j.1 ∈ L then 1 else 0)).degree) =
              ∑ j ∈ (Finset.univ : Finset ↥(K ∪ L)) with j.1 ∈ L, 1 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ↥(K ∪ L) => j.1 ∈ L)]
          have hright :
              (∑ j ∈ (Finset.univ : Finset ↥(K ∪ L)) with j.1 ∉ L,
                (Finsupp.single j.1 (if j.1 ∈ L then 1 else 0)).degree) = 0 :=
            Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
          rw [hright, add_zero]
          refine Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
        rw [hsum_eq, Finset.sum_const, smul_eq_mul, mul_one]
        have hcard_f : ((Finset.univ : Finset ↥(K ∪ L)).filter (fun j => j.1 ∈ L)).card = L.card :=
          Finset.card_bij (fun j _ => j.1)
            (fun j hj => (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun i hi => ⟨⟨i, Finset.mem_union_right K hi⟩, by simp [hi], rfl⟩)
        rw [hcard_f, hL]
      rw [finsupp_degree_add, hsum_deg] at hdeg
      rw [← finsupp_degree_eq_weight]
      omega
    · exact absurd rfl hm'
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdegm : ∑ i : Fin n, m i = d - l := by
    have h := hhom_pz (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
    simpa using h
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegm]
  ring

/-- **Structured membership test for general multilinear polynomials (symbolic form)**
(`s.intro.tex`, Theorem `thm.ideal.membership`):
given a set `Z` of at least `n - k - l - 1` nonzero field elements, a multilinear polynomial `p`
belongs to `rfeSymbolicIdeal a k l` iff:
1. every monomial `m ∈ p.support` satisfies `l < m.degree` and `m.degree + k < n`, and
2. for all disjoint `K, L` of sizes `k, l` and all `z ∈ Z`, `(∂ p / ∂ L)|_{K ← 0}` vanishes at
   `x_i ↦ z · rfeTestPoint a K L i`. -/
theorem membership_test_symbolic {a : Fin n → F} (ha : Function.Injective a) {k l : ℕ}
    {Z : Finset F} (hZ_ne : ∀ z ∈ Z, z ≠ 0) (hZ_card : n - k - l - 1 ≤ Z.card)
    {p : MvPolynomial (Fin n) F} (hmul : IsMultilinear p) :
    p ∈ rfeSymbolicIdeal a k l ↔
      (∀ m ∈ p.support, l < m.degree ∧ m.degree + k < n) ∧
      ∀ K L : Finset (Fin n), Disjoint K L → K.card = k → L.card = l →
        ∀ z ∈ Z, eval (fun i => z * rfeTestPoint a K L i) (partialZero L K p) = 0 := by
  classical
  -- First note: for every d, (homogeneousComponent d p) is multilinear and homogeneous of degree d.
  have hcond1_iff :
      (∀ m ∈ p.support, l < m.degree ∧ m.degree + k < n) ↔
        ∀ d : ℕ, MvPolynomial.homogeneousComponent d p ≠ 0 → l < d ∧ d + k < n := by
    constructor
    · intro h d hd
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hd
      rw [MvPolynomial.support_homogeneousComponent, Finset.mem_filter] at hm
      exact hm.2 ▸ h m hm.1
    · intro h m hm
      have hne : MvPolynomial.homogeneousComponent m.degree p ≠ 0 := by
        intro h0
        have := congrArg (fun q => q.coeff m) h0
        rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left rfl, mvCoeff_zero] at this
        exact MvPolynomial.mem_support_iff.mp hm this
      exact h m.degree hne
  constructor
  · intro hp
    have hhom_mem : ∀ d, MvPolynomial.homogeneousComponent d p ∈ rfeSymbolicIdeal a k l :=
      rfe_homog_iff_symbolic.mp hp
    have hcond1 : ∀ d, MvPolynomial.homogeneousComponent d p ≠ 0 → l < d ∧ d + k < n := by
      intro d hd
      exact ((membership_test_homog_symbolic ha hd (hmul.homogeneousComponent d)
        (MvPolynomial.homogeneousComponent_isHomogeneous d p)).mp (hhom_mem d)).1
    refine ⟨hcond1_iff.mpr hcond1, fun K L hdisj hK hL z _ => ?_⟩
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hd0 : MvPolynomial.homogeneousComponent d p = 0
    · simp [hd0]
    · have htest := (membership_test_homog_symbolic ha hd0 (hmul.homogeneousComponent d)
        (MvPolynomial.homogeneousComponent_isHomogeneous d p)).mp (hhom_mem d)
      rw [eval_partialZero_scale_homog hdisj (hmul.homogeneousComponent d)
        (MvPolynomial.homogeneousComponent_isHomogeneous d p) (le_of_lt htest.1.1) hL,
        htest.2 K L hdisj hK hL, mul_zero]
  · rintro ⟨hcond1_raw, hcond2⟩
    have hcond1 := hcond1_iff.mp hcond1_raw
    rw [rfe_homog_iff_symbolic]
    intro d
    by_cases hd0 : MvPolynomial.homogeneousComponent d p = 0
    · rw [hd0]; exact Submodule.zero_mem _
    · rw [membership_test_homog_symbolic ha hd0 (hmul.homogeneousComponent d)
        (MvPolynomial.homogeneousComponent_isHomogeneous d p)]
      have hd_range := hcond1 d hd0
      refine ⟨hd_range, fun K L hdisj hK hL => ?_⟩
      -- Form the univariate polynomial Q(ζ) = ∑_{j=0}^{n-k-l-2} c_j ζ^j where c_j = eval λ
      -- (partialZero L K p^{(l+1+j)}).
      let m_deg : ℕ := n - k - l - 1
      let Q : F[X] := ∑ j ∈ Finset.range m_deg,
        Polynomial.C (eval (rfeTestPoint a K L)
          (partialZero L K (MvPolynomial.homogeneousComponent (l + 1 + j) p))) *
          Polynomial.X ^ j
      -- Show for every z ∈ Z, z * Q.eval z = eval (z • λ) (partialZero L K p) = 0, so Q.eval z = 0!
      have hQ_roots : ∀ z ∈ Z, Q.eval z = 0 := fun z hz => by
        have hmul_eq :
            z * Q.eval z = eval (fun i => z * rfeTestPoint a K L i) (partialZero L K p) := by
          have hp_sum : p = ∑ r ∈ Finset.range (max (p.totalDegree + 1) n),
              MvPolynomial.homogeneousComponent r p := by
            conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
            refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun r _ hnot => ?_
            rw [Finset.mem_range] at hnot
            exact MvPolynomial.homogeneousComponent_eq_zero r p (by omega)
          conv_rhs => rw [hp_sum]
          rw [map_sum, map_sum]
          have hnonzero_range : ∀ r ∈ Finset.range (max (p.totalDegree + 1) n),
              eval (fun i => z * rfeTestPoint a K L i)
                (partialZero L K (MvPolynomial.homogeneousComponent r p)) =
              if l < r ∧ r + k < n then
                z * (eval (rfeTestPoint a K L)
                  (partialZero L K (MvPolynomial.homogeneousComponent r p)) * z ^ (r - l - 1))
              else 0 := fun r _ => by
            by_cases hr0 : MvPolynomial.homogeneousComponent r p = 0
            · simp [hr0]
            · have hr := hcond1 r hr0
              rw [ite_eq_left hr, eval_partialZero_scale_homog hdisj (hmul.homogeneousComponent r)
                (MvPolynomial.homogeneousComponent_isHomogeneous r p) (le_of_lt hr.1) hL]
              have hpow : z ^ (r - l) = z * z ^ (r - l - 1) := by
                rw [← pow_succ', show r - l - 1 + 1 = r - l by omega]
              rw [hpow]
              ring
          rw [Finset.sum_congr rfl hnonzero_range]
          simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
          symm
          rw [← Finset.sum_filter]
          refine Finset.sum_nbij' (fun r => r - (l + 1)) (fun j => l + 1 + j) ?_ ?_ ?_ ?_ ?_
          · intro r hr
            simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
            omega
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
            refine ⟨lt_of_lt_of_le (by omega) (le_max_right _ _), by omega, by omega⟩
          · intro r hr; simp only [Finset.mem_filter] at hr; omega
          · intro j _; omega
          · intro r hr; simp only [Finset.mem_filter] at hr
            have h1 : r - l - 1 = r - (l + 1) := by omega
            have h2 : l + 1 + (r - (l + 1)) = r := by omega
            rw [h1, h2]
        have h0 := hcond2 K L hdisj hK hL z hz
        rw [h0] at hmul_eq
        exact (mul_eq_zero.mp hmul_eq).resolve_left (hZ_ne z hz)
      have hQ0 : Q = 0 := by
        by_contra hQne
        have hQdeg : Q.natDegree < m_deg := by
          have hmpos : 0 < m_deg := by omega
          have hle : Q.natDegree ≤ m_deg - 1 :=
            Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
              (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
                (Nat.le_pred_of_lt (Finset.mem_range.mp hj))
          omega
        have hsub : Z.val ⊆ Q.roots := fun z hz =>
          (Polynomial.mem_roots hQne).mpr (hQ_roots z hz)
        have hle1 : Z.card ≤ Q.roots.card := by
          simpa using Multiset.card_le_card ((Multiset.le_iff_subset Z.nodup).mpr hsub)
        have hle2 : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
        omega
      have hj_lt : d - (l + 1) < m_deg := by omega
      have hcoeff := congrArg (fun f : F[X] => f.coeff (d - (l + 1))) hQ0
      simp only [Q, Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow] at hcoeff
      rw [Finset.sum_eq_single (d - (l + 1))] at hcoeff
      · have hd_eq : l + 1 + (d - (l + 1)) = d := by omega
        simpa [hd_eq] using hcoeff
      · intro j _ hne; simp [hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hj_lt) hnot

/-- **Structured membership test for general multilinear polynomials (pointwise form over
infinite fields)** (`s.intro.tex`, Theorem `thm.ideal.membership`). -/
theorem membership_test [Infinite F] {a : Fin n → F} (ha : Function.Injective a) {k l : ℕ}
    {Z : Finset F} (hZ_ne : ∀ z ∈ Z, z ≠ 0) (hZ_card : n - k - l - 1 ≤ Z.card)
    {p : MvPolynomial (Fin n) F} (hmul : IsMultilinear p) :
    p ∈ rfeVanishingIdeal a k l ↔
      (∀ m ∈ p.support, l < m.degree ∧ m.degree + k < n) ∧
      ∀ K L : Finset (Fin n), Disjoint K L → K.card = k → L.card = l →
        ∀ z ∈ Z, eval (fun i => z * rfeTestPoint a K L i) (partialZero L K p) = 0 := by
  rw [rfeVanishingIdeal_eq_rfeSymbolicIdeal]
  exact membership_test_symbolic ha hZ_ne hZ_card hmul

end MembershipTest

/-! ### Application to read-once arithmetic formulas (`s.test.tex` L371-412) -/

section ReadOnceFormulas

variable {F : Type*} [Field F] {n : ℕ}

/-- An arithmetic formula over `F` in `n` variables with addition, multiplication, constants,
and variable leaves (`s.test.tex` L371-412). -/
inductive ArithFormula (F : Type*) (n : ℕ) where
  | const (c : F)
  | var (i : Fin n)
  | add (f₁ f₂ : ArithFormula F n)
  | mul (f₁ f₂ : ArithFormula F n)

/-- The set of variable indices occurring syntactically in an arithmetic formula. -/
@[expose] def ArithFormula.vars : ArithFormula F n → Finset (Fin n)
  | .const _ => ∅
  | .var i => {i}
  | .add f₁ f₂ => f₁.vars ∪ f₂.vars
  | .mul f₁ f₂ => f₁.vars ∪ f₂.vars

omit [Field F] in
/-- Variables of a constant formula. -/
@[simp] theorem ArithFormula.vars_const (c : F) :
    (ArithFormula.const c : ArithFormula F n).vars = ∅ := rfl
omit [Field F] in
/-- Variables of a variable leaf. -/
@[simp] theorem ArithFormula.vars_var (i : Fin n) :
    (ArithFormula.var i : ArithFormula F n).vars = {i} := rfl
omit [Field F] in
/-- Variables of an addition gate. -/
@[simp] theorem ArithFormula.vars_add (f₁ f₂ : ArithFormula F n) :
    (ArithFormula.add f₁ f₂).vars = f₁.vars ∪ f₂.vars := rfl
omit [Field F] in
/-- Variables of a multiplication gate. -/
@[simp] theorem ArithFormula.vars_mul (f₁ f₂ : ArithFormula F n) :
    (ArithFormula.mul f₁ f₂).vars = f₁.vars ∪ f₂.vars := rfl

/-- An arithmetic formula is *read-once* if the variable sets of the two children of every gate
are disjoint. -/
@[expose] def ArithFormula.IsReadOnce : ArithFormula F n → Prop
  | .const _ => True
  | .var _ => True
  | .add f₁ f₂ => f₁.IsReadOnce ∧ f₂.IsReadOnce ∧ Disjoint f₁.vars f₂.vars
  | .mul f₁ f₂ => f₁.IsReadOnce ∧ f₂.IsReadOnce ∧ Disjoint f₁.vars f₂.vars

omit [Field F] in
/-- A constant formula is read-once. -/
@[simp] theorem ArithFormula.isReadOnce_const (c : F) :
    (ArithFormula.const c : ArithFormula F n).IsReadOnce := trivial
omit [Field F] in
/-- A variable leaf is read-once. -/
@[simp] theorem ArithFormula.isReadOnce_var (i : Fin n) :
    (ArithFormula.var i : ArithFormula F n).IsReadOnce := trivial
omit [Field F] in
/-- Read-once characterization of an addition gate. -/
theorem ArithFormula.isReadOnce_add {f₁ f₂ : ArithFormula F n} :
    (ArithFormula.add f₁ f₂).IsReadOnce ↔
      f₁.IsReadOnce ∧ f₂.IsReadOnce ∧ Disjoint f₁.vars f₂.vars := Iff.rfl
omit [Field F] in
/-- Read-once characterization of a multiplication gate. -/
theorem ArithFormula.isReadOnce_mul {f₁ f₂ : ArithFormula F n} :
    (ArithFormula.mul f₁ f₂).IsReadOnce ↔
      f₁.IsReadOnce ∧ f₂.IsReadOnce ∧ Disjoint f₁.vars f₂.vars := Iff.rfl

/-- The multivariate polynomial computed by an arithmetic formula. -/
@[expose] noncomputable def ArithFormula.toMvPolynomial : ArithFormula F n → MvPolynomial (Fin n) F
  | .const c => C c
  | .var i => X i
  | .add f₁ f₂ => f₁.toMvPolynomial + f₂.toMvPolynomial
  | .mul f₁ f₂ => f₁.toMvPolynomial * f₂.toMvPolynomial

/-- Polynomial computed by a constant formula. -/
@[simp] theorem ArithFormula.toMvPolynomial_const (c : F) :
    (ArithFormula.const c : ArithFormula F n).toMvPolynomial = C c := rfl
/-- Polynomial computed by a variable leaf. -/
@[simp] theorem ArithFormula.toMvPolynomial_var (i : Fin n) :
    (ArithFormula.var i : ArithFormula F n).toMvPolynomial = X i := rfl
/-- Polynomial computed by an addition gate. -/
@[simp] theorem ArithFormula.toMvPolynomial_add (f₁ f₂ : ArithFormula F n) :
    (ArithFormula.add f₁ f₂).toMvPolynomial = f₁.toMvPolynomial + f₂.toMvPolynomial := rfl
/-- Polynomial computed by a multiplication gate. -/
@[simp] theorem ArithFormula.toMvPolynomial_mul (f₁ f₂ : ArithFormula F n) :
    (ArithFormula.mul f₁ f₂).toMvPolynomial = f₁.toMvPolynomial * f₂.toMvPolynomial := rfl

/-- Every monomial in `f.toMvPolynomial` is supported within `f.vars`. -/
theorem ArithFormula.support_subset_vars (f : ArithFormula F n) :
    ∀ m ∈ f.toMvPolynomial.support, m.support ⊆ f.vars := by
  classical
  induction f with
  | const c =>
    intro m hm i hi
    rw [ArithFormula.toMvPolynomial, MvPolynomial.C_apply] at hm
    have h0 : m = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst h0; simp at hi
  | var j =>
    intro m hm i hi
    have hm1 : m = Finsupp.single j 1 := by
      have hX : (X j : MvPolynomial (Fin n) F) = monomial (Finsupp.single j 1) 1 := by
        simpa using (MvPolynomial.X_pow_eq_monomial (R := F) (n := j) (e := 1))
      rw [ArithFormula.toMvPolynomial, hX] at hm
      exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst hm1
    rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hi
    split_ifs at hi with h
    · exact Finset.mem_singleton.mpr h.symm
    · exact absurd rfl hi
  | add f₁ f₂ ih₁ ih₂ =>
    intro m hm i hi
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
    · exact Finset.mem_union_left _ (ih₁ m h1 hi)
    · exact Finset.mem_union_right _ (ih₂ m h2 hi)
  | mul f₁ f₂ ih₁ ih₂ =>
    intro m hm i hi
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
    rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hi
    by_cases h1 : m₁ i ≠ 0
    · exact Finset.mem_union_left _ (ih₁ m₁ hm₁ (Finsupp.mem_support_iff.mpr h1))
    · have h2 : m₂ i ≠ 0 := by omega
      exact Finset.mem_union_right _ (ih₂ m₂ hm₂ (Finsupp.mem_support_iff.mpr h2))

/-- Every read-once arithmetic formula computes a multilinear polynomial. -/
theorem ArithFormula.isMultilinear {f : ArithFormula F n} (hro : f.IsReadOnce) :
    IsMultilinear f.toMvPolynomial := by
  induction f with
  | const c => exact isMultilinear_C c
  | var i => exact isMultilinear_X i
  | add f₁ f₂ ih₁ ih₂ => exact (ih₁ hro.1).add (ih₂ hro.2.1)
  | mul f₁ f₂ ih₁ ih₂ =>
    refine (ih₁ hro.1).mul_of_disjoint (ih₂ hro.2.1) fun m₁ hm₁ m₂ hm₂ i => ?_
    by_contra hboth
    push Not at hboth
    have h1 := f₁.support_subset_vars m₁ hm₁ (Finsupp.mem_support_iff.mpr hboth.1)
    have h2 := f₂.support_subset_vars m₂ hm₂ (Finsupp.mem_support_iff.mpr hboth.2)
    exact Finset.disjoint_left.mp hro.2.2 h1 h2

/-- A read-once formula `f` computing a nonconstant polynomial has a homogeneous component of
positive degree `d ≥ 1` that is symbolically hit by `RFE^0_1` (`s.test.tex` L371-412). -/
theorem readOnceFormula_exists_pos_homog_hit {a : Fin n → F} (ha : Function.Injective a)
    {f : ArithFormula F n} (hro : f.IsReadOnce)
    (hnonconst : ∀ c : F, f.toMvPolynomial ≠ C c) :
    ∃ d : ℕ, 1 ≤ d ∧
      RFESymbolicHits a 0 1 (MvPolynomial.homogeneousComponent d f.toMvPolynomial) := by
  classical
  induction f with
  | const c => exact absurd rfl (hnonconst c)
  | var i =>
    refine ⟨1, le_rfl, ?_⟩
    have hX : MvPolynomial.homogeneousComponent 1 (X i : MvPolynomial (Fin n) F) = X i := by
      ext m
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases hm0 : (X i : MvPolynomial (Fin n) F).coeff m = 0
      · simp [hm0]
      · rw [ite_eq_left (by
            rw [finsupp_degree_eq_weight]; exact MvPolynomial.isHomogeneous_X F i hm0)]
    rw [ArithFormula.toMvPolynomial, hX]
    exact rfe_hits_low_degree_symbolic ha (X_ne_zero i) (by simp [totalDegree_X])
  | add f₁ f₂ ih₁ ih₂ =>
    have hcases : (∀ c : F, f₁.toMvPolynomial ≠ C c) ∨ (∀ c : F, f₂.toMvPolynomial ≠ C c) := by
      by_contra hboth
      push Not at hboth
      obtain ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ := hboth
      exact hnonconst (c₁ + c₂) (by simp [ArithFormula.toMvPolynomial, hc₁, hc₂])
    have hstep : ∀ (g₁ g₂ : ArithFormula F n), g₁.IsReadOnce → g₂.IsReadOnce →
        Disjoint g₁.vars g₂.vars →
        (∃ d : ℕ, 1 ≤ d ∧
          RFESymbolicHits a 0 1 (MvPolynomial.homogeneousComponent d g₁.toMvPolynomial)) →
        ∃ d : ℕ, 1 ≤ d ∧
          RFESymbolicHits a 0 1 (MvPolynomial.homogeneousComponent d (g₁.toMvPolynomial +
            g₂.toMvPolynomial)) := by
      intro g₁ g₂ hro₁ hro₂ hdisj ⟨d, hd1, hhit⟩
      refine ⟨d, hd1, ?_⟩
      have hg₁_ne : MvPolynomial.homogeneousComponent d g₁.toMvPolynomial ≠ 0 := fun h0 =>
        hhit (h0.symm ▸ Submodule.zero_mem _)
      -- g₁^{(d)} and g₂^{(d)} have disjoint supports since d ≥ 1 and vars are disjoint!
      have hdisj_supp :
          Disjoint (MvPolynomial.homogeneousComponent d g₁.toMvPolynomial).support
            (MvPolynomial.homogeneousComponent d g₂.toMvPolynomial).support := by
        rw [Finset.disjoint_left]
        intro m hm₁ hm₂
        rw [MvPolynomial.support_homogeneousComponent, Finset.mem_filter] at hm₁ hm₂
        have hmne : m.support.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have : m.degree = 0 := by rw [Finsupp.degree_apply, hempty]; simp
          omega
        obtain ⟨i, hi⟩ := hmne
        exact Finset.disjoint_left.mp hdisj
          (g₁.support_subset_vars m hm₁.1 hi) (g₂.support_subset_vars m hm₂.1 hi)
      have hsum_ne : MvPolynomial.homogeneousComponent d (g₁.toMvPolynomial + g₂.toMvPolynomial) ≠
        0 := by
        rw [map_add]
        obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hg₁_ne
        intro h0
        have hc := congrArg (fun q => q.coeff m) h0
        rw [mvCoeff_add, mvCoeff_zero,
          MvPolynomial.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj_supp hm),
          add_zero] at hc
        exact MvPolynomial.mem_support_iff.mp hm hc
      have hmul₁ : IsMultilinear (MvPolynomial.homogeneousComponent d g₁.toMvPolynomial) :=
        (ArithFormula.isMultilinear hro₁).homogeneousComponent d
      have hmul_sum : IsMultilinear (MvPolynomial.homogeneousComponent d (g₁.toMvPolynomial +
        g₂.toMvPolynomial)) :=
        ((ArithFormula.isMultilinear hro₁).add
          (ArithFormula.isMultilinear hro₂)).homogeneousComponent d
      have hhom₁ := MvPolynomial.homogeneousComponent_isHomogeneous d g₁.toMvPolynomial
      have hhom_sum :=
        MvPolynomial.homogeneousComponent_isHomogeneous d (g₁.toMvPolynomial + g₂.toMvPolynomial)
      rw [rfeSymbolicHits_iff, membership_test_homog_symbolic ha hg₁_ne hmul₁ hhom₁] at hhit
      rw [rfeSymbolicHits_iff, membership_test_homog_symbolic ha hsum_ne hmul_sum hhom_sum]
      intro ⟨hdeg_range, hcond2⟩
      apply hhit
      refine ⟨hdeg_range, fun K L hKL hK hL => ?_⟩
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hL
      have hK0 : K = ∅ := Finset.card_eq_zero.mp hK
      subst hK0
      by_cases hi₁ : i ∈ g₁.vars
      · have hi₂ : i ∉ g₂.vars := Finset.disjoint_left.mp hdisj hi₁
        have hpderiv₂ :
            MvPolynomial.pderiv i (MvPolynomial.homogeneousComponent d g₂.toMvPolynomial) = 0 := by
          apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
          intro hvar
          obtain ⟨m, hm, him⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp hvar
          rw [MvPolynomial.support_homogeneousComponent, Finset.mem_filter] at hm
          exact hi₂ (g₂.support_subset_vars m hm.1 him)
        have hpart_eq :
            partialZero {i} ∅ (MvPolynomial.homogeneousComponent d (g₁.toMvPolynomial +
              g₂.toMvPolynomial)) =
              partialZero {i} ∅ (MvPolynomial.homogeneousComponent d g₁.toMvPolynomial) := by
          rw [map_add, partialZero_add]
          have h0 : partialZero {i} ∅ (MvPolynomial.homogeneousComponent d g₂.toMvPolynomial) =
            0 := by
            change partialZero (insert i ∅) ∅ _ = 0
            rw [partialZero_insert (Finset.notMem_empty i), hpderiv₂, partialZero_zero]
          rw [h0, add_zero]
        rw [← hpart_eq]
        exact hcond2 ∅ {i} hKL rfl (Finset.card_singleton i)
      · have hpderiv₁ :
            MvPolynomial.pderiv i (MvPolynomial.homogeneousComponent d g₁.toMvPolynomial) = 0 := by
          apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
          intro hvar
          obtain ⟨m, hm, him⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp hvar
          rw [MvPolynomial.support_homogeneousComponent, Finset.mem_filter] at hm
          exact hi₁ (g₁.support_subset_vars m hm.1 him)
        change eval (rfeTestPoint a ∅ {i}) (partialZero (insert i ∅) ∅ _) = 0
        rw [partialZero_insert (Finset.notMem_empty i), hpderiv₁, partialZero_zero, map_zero]
    rcases hcases with h1 | h2
    · exact hstep f₁ f₂ hro.1 hro.2.1 hro.2.2 (ih₁ hro.1 h1)
    · simpa [ArithFormula.toMvPolynomial, add_comm] using
        hstep f₂ f₁ hro.2.1 hro.1 hro.2.2.symm (ih₂ hro.2.1 h2)
  | mul f₁ f₂ ih₁ ih₂ =>
    -- Use the polynomial ring K[ζ] over K = FractionRing (MvPolynomial (RFEParam 0 1) F):
    -- Φ(p)(ζ) = ∑ d, φ(p^{(d)}) ζ^d is a ring hom, and deg(Φ(f₁) * Φ(f₂)) = deg Φ(f₁) + deg Φ(f₂)!
    let K := FractionRing (MvPolynomial (RFEParam 0 1) F)
    let φ : MvPolynomial (Fin n) F →+* K :=
      MvPolynomial.eval₂Hom (algebraMap F K) (genericRFE a 0 1)
    let Φ : MvPolynomial (Fin n) F →+* K[X] :=
      MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap F K))
        (fun i => Polynomial.X * Polynomial.C (genericRFE a 0 1 i))
    have hΦ_coeff : ∀ (p : MvPolynomial (Fin n) F) (d : ℕ),
        (Φ p).coeff d = φ (MvPolynomial.homogeneousComponent d p) := fun p d => by
      have h1 : Φ p = ∑ j ∈ Finset.range (p.totalDegree + 1),
          Polynomial.C (φ (MvPolynomial.homogeneousComponent j p)) * Polynomial.X ^ j := by
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hhom := MvPolynomial.homogeneousComponent_isHomogeneous j p
        simp only [Φ, φ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
        rw [Polynomial.C_eq_algebraMap, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hdegm : ∑ i : Fin n, m i = j := by
          have h := hhom (MvPolynomial.mem_support_iff.mp hm)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
          simpa using h
        simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegm,
          ← map_pow Polynomial.C, ← map_prod Polynomial.C]
        simp only [RingHom.comp_apply, Polynomial.C_eq_algebraMap, map_mul]
        ring
      rw [h1, Polynomial.finsetSum_coeff]
      by_cases hd : d < p.totalDegree + 1
      · rw [Finset.sum_eq_single d]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro j _ hne; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr hd) hnot
      · rw [MvPolynomial.homogeneousComponent_eq_zero d p (by omega), map_zero]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : j ≠ d := by rw [Finset.mem_range] at hj; omega
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne.symm]
    -- Show Φ(f₁ * f₂) = Φ(f₁) * Φ(f₂) has positive degree!
    have hne₁ : f₁.toMvPolynomial ≠ 0 := by
      intro h0; exact hnonconst 0 (by simp [ArithFormula.toMvPolynomial, h0])
    have hne₂ : f₂.toMvPolynomial ≠ 0 := by
      intro h0; exact hnonconst 0 (by simp [ArithFormula.toMvPolynomial, h0])
    have hΦ_ne : ∀ g : ArithFormula F n, g.IsReadOnce →
        ((∀ c, g.toMvPolynomial ≠ C c) → 1 ≤ (Φ g.toMvPolynomial).natDegree) →
        g.toMvPolynomial ≠ 0 → Φ g.toMvPolynomial ≠ 0 := fun g _ hdeg hg0 => by
      by_cases hc : ∃ c : F, g.toMvPolynomial = C c
      · obtain ⟨c, hcg⟩ := hc
        have hc0 : c ≠ 0 := fun h => hg0 (by simp [hcg, h])
        intro h0
        have := congrArg (fun q : K[X] => q.coeff 0) h0
        have hhom0 : MvPolynomial.homogeneousComponent 0 (C c : MvPolynomial (Fin n) F) = C c := by
          ext m
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_C]
          by_cases hm : m = 0
          · subst hm; simp
          · rw [ite_eq_right (Ne.symm hm)]; split_ifs <;> rfl
        rw [Polynomial.coeff_zero, hΦ_coeff, hcg, hhom0] at this
        simp only [φ, eval₂Hom_C] at this
        exact (map_ne_zero_iff (algebraMap F K) (algebraMap F K).injective).mpr hc0 this
      · push Not at hc
        have h1 := hdeg hc
        intro h0; rw [h0, Polynomial.natDegree_zero] at h1; omega
    have hdeg_of_ih : ∀ g : ArithFormula F n,
        (∃ d : ℕ, 1 ≤ d ∧
          RFESymbolicHits a 0 1 (MvPolynomial.homogeneousComponent d g.toMvPolynomial)) →
        1 ≤ (Φ g.toMvPolynomial).natDegree := fun g ⟨d, hd1, hhit⟩ => by
      have hcd : (Φ g.toMvPolynomial).coeff d ≠ 0 := by
        rw [hΦ_coeff]; exact hhit
      exact hd1.trans (Polynomial.le_natDegree_of_ne_zero hcd)
    have hΦ₁_ne : Φ f₁.toMvPolynomial ≠ 0 :=
      hΦ_ne f₁ hro.1 (fun h => hdeg_of_ih f₁ (ih₁ hro.1 h)) hne₁
    have hΦ₂_ne : Φ f₂.toMvPolynomial ≠ 0 :=
      hΦ_ne f₂ hro.2.1 (fun h => hdeg_of_ih f₂ (ih₂ hro.2.1 h)) hne₂
    have hcases : (∀ c : F, f₁.toMvPolynomial ≠ C c) ∨ (∀ c : F, f₂.toMvPolynomial ≠ C c) := by
      by_contra hboth
      push Not at hboth
      obtain ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ := hboth
      exact hnonconst (c₁ * c₂) (by simp [ArithFormula.toMvPolynomial, hc₁, hc₂])
    have hdeg_prod : 1 ≤ (Φ (f₁.toMvPolynomial * f₂.toMvPolynomial)).natDegree := by
      rw [map_mul, Polynomial.natDegree_mul hΦ₁_ne hΦ₂_ne]
      rcases hcases with h1 | h2
      · have := hdeg_of_ih f₁ (ih₁ hro.1 h1); omega
      · have := hdeg_of_ih f₂ (ih₂ hro.2.1 h2); omega
    let d := (Φ (f₁.toMvPolynomial * f₂.toMvPolynomial)).natDegree
    refine ⟨d, hdeg_prod, ?_⟩
    have hlead : (Φ (f₁.toMvPolynomial * f₂.toMvPolynomial)).coeff d ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr
        (mul_ne_zero hΦ₁_ne hΦ₂_ne |> fun h => by rwa [← map_mul] at h)
    rwa [hΦ_coeff] at hlead

/-- **`RFE^0_1` hits every nonzero read-once arithmetic formula (symbolic form)**
(`s.test.tex` L371-412). -/
theorem rfe_hits_readOnceFormula_symbolic {a : Fin n → F} (ha : Function.Injective a)
    {f : ArithFormula F n} (hro : f.IsReadOnce) (hne : f.toMvPolynomial ≠ 0) :
    RFESymbolicHits a 0 1 f.toMvPolynomial := by
  by_cases hc : ∃ c : F, f.toMvPolynomial = C c
  · obtain ⟨c, hfc⟩ := hc
    exact rfe_hits_low_degree_symbolic ha hne (by rw [hfc]; simp)
  · push Not at hc
    obtain ⟨d, _, hhit⟩ := readOnceFormula_exists_pos_homog_hit ha hro hc
    intro hmem
    exact hhit (rfe_homog_iff_symbolic.mp hmem d)

/-- **`RFE^0_1` hits every nonzero read-once arithmetic formula (pointwise form over infinite
fields)** (`s.test.tex` L371-412). -/
theorem rfe_hits_readOnceFormula [Infinite F] {a : Fin n → F} (ha : Function.Injective a)
    {f : ArithFormula F n} (hro : f.IsReadOnce) (hne : f.toMvPolynomial ≠ 0) :
    RFEHits a 0 1 f.toMvPolynomial :=
  rfeHits_iff_rfeSymbolicHits.mpr (rfe_hits_readOnceFormula_symbolic ha hro hne)

end ReadOnceFormulas

end Papers.arxiv_2211_01062
