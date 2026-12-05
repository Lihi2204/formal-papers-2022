module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Polishchuk, Chen Wang, "Linear
   subspaces in cubic hypersurfaces", arXiv:2206.09121, https://arxiv.org/abs/2206.09121, DOI:
   https://doi.org/10.1007/s11856-024-2675-0. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09121.LinearIdeals

/-!
# Exact Quadratic Intersection of Three Pairwise Disjoint Linear Subspaces

This module formalizes Section 2.2 of `arXiv:2206.09121v1`, computing the `2 × 2` minor basis and
exact dimension `k.choose 2` of the quadratic homogeneous component of `(P_1) ∩ (P_2) ∩ (P_3)` for
three pairwise disjoint subspaces of homogeneous linear forms over an arbitrary field `K`.

## Main declarations

* `Papers.arxiv_2206_09121.quadraticPart_inf_three_coord_eq_span_minors`: explicit `2 × 2`
  minor basis of `((x_1, ..., x_k) ∩ (y_1, ..., y_k) ∩ (x_1 + y_1, ..., x_k + y_k))_2`.
* `Papers.arxiv_2206_09121.finrank_homogeneousPart_two_inf_three_pairwise_disjoint`: general
  formula `dim_K ((P_1) ∩ (P_2) ∩ (P_3))_2 = k.choose 2` for pairwise disjoint subspaces.
* `Papers.arxiv_2206_09121.finrank_homogeneousPart_two_inf_three_disjoint`: specialization to
  `r`-dimensional pairwise disjoint subspaces (`main.tex:319-324`).

## Source correspondence

* Section 2.2 (`main.tex:319-361`, `\label{example-lem}` and unlabelled Claim):
  `quadraticPart_inf_three_coord_eq_span_minors` and
  `finrank_homogeneousPart_two_inf_three_disjoint`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2206_09121

noncomputable section

private lemma sum_fin_skew_mem {K V : Type*} [Semiring K] [AddCommGroup V] [Module K V]
    {M : Submodule K V} {k : ℕ} (t : Fin k → Fin k → V)
    (hdiag : ∀ i : Fin k, t i i = 0)
    (hoff : ∀ i j : Fin k, i < j → t i j + t j i ∈ M) :
    (∑ i : Fin k, ∑ j : Fin k, t i j) ∈ M := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : ∀ f : Fin (k + 1) → V,
        (∑ i : Fin (k + 1), f i) = f (Fin.last k) + ∑ i : Fin k, f i.castSucc := by
      intro f
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (Fin.last k))]
      congr 1
      have herase :
          (Finset.univ : Finset (Fin (k + 1))).erase (Fin.last k) =
            Finset.univ.image Fin.castSucc := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, and_true, true_and]
        constructor
        · intro hx
          have hlt : x.1 < k := by have := x.2; have hne : x.1 ≠ k := fun h ↦ hx (Fin.ext h); omega
          exact ⟨⟨x.1, hlt⟩, Fin.ext rfl⟩
        · rintro ⟨i, rfl⟩
          exact ne_of_lt (Fin.castSucc_lt_last i)
      rw [herase, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective k h)]
    rw [hsplit]
    simp_rw [hsplit]
    rw [hdiag (Fin.last k), zero_add, Finset.sum_add_distrib]
    have rearr :
        (∑ x : Fin k, t (Fin.last k) x.castSucc) +
          ((∑ x : Fin k, t x.castSucc (Fin.last k)) +
            ∑ x : Fin k, ∑ i : Fin k, t x.castSucc i.castSucc) =
          (∑ x : Fin k, (t x.castSucc (Fin.last k) + t (Fin.last k) x.castSucc)) +
            ∑ x : Fin k, ∑ i : Fin k, t x.castSucc i.castSucc := by
      rw [← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun x _ ↦ add_comm _ _
    rw [rearr]
    refine add_mem (Submodule.sum_mem M fun x _ ↦ hoff _ _ (Fin.castSucc_lt_last x)) ?_
    exact ih (fun i j ↦ t i.castSucc j.castSucc) (fun i ↦ hdiag i.castSucc)
      (fun i j hij ↦ hoff i.castSucc j.castSucc hij)

private lemma single_pair_inj_disjoint {τ : Type*} {x₁ x₂ y₁ y₂ : τ}
    (hx₁y₂ : x₁ ≠ y₂)
    (hEq : Finsupp.single x₁ (1 : ℕ) + Finsupp.single y₁ 1 =
      Finsupp.single x₂ 1 + Finsupp.single y₂ 1) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hx : x₁ = x₂ := by
    by_contra hne
    have hval := congrArg (fun d : τ →₀ ℕ ↦ d x₁) hEq
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hx₁y₂, zero_add] at hval
    omega
  subst hx
  have hy : y₁ = y₂ := by
    by_contra hne
    have hval := congrArg (fun d : τ →₀ ℕ ↦ d y₁) hEq
    by_cases hxy₁ : y₁ = x₁
    · subst hxy₁
      rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hne] at hval
      omega
    · rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hxy₁,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hval
      omega
  exact ⟨rfl, hy⟩

private lemma eq_sum_coord_prod_of_mem_inf_two {K : Type*} [CommRing K]
    {k m₁ m₂ m₃ : ℕ}
    {q : MvPolynomial (((Fin k ⊕ Fin m₁) ⊕ (Fin k ⊕ Fin m₂)) ⊕ Fin m₃) K}
    (hq1 : q ∈ linearIdeal (coordSubspace K (Set.range (Sum.inl ∘ Sum.inl))))
    (hq2 : q ∈ linearIdeal (coordSubspace K (Set.range (Sum.inl ∘ Sum.inr))))
    (hq_hom : q.IsHomogeneous 2) :
    q = ∑ u : Fin k ⊕ Fin m₁, ∑ v : Fin k ⊕ Fin m₂,
      MvPolynomial.C
        (q.coeff (Finsupp.single (Sum.inl (Sum.inl u)) 1 +
          Finsupp.single (Sum.inl (Sum.inr v)) 1)) *
        MvPolynomial.X (Sum.inl (Sum.inl u)) *
        MvPolynomial.X (Sum.inl (Sum.inr v)) := by
  classical
  let τ := ((Fin k ⊕ Fin m₁) ⊕ (Fin k ⊕ Fin m₂)) ⊕ Fin m₃
  let a : (Fin k ⊕ Fin m₁) → (Fin k ⊕ Fin m₂) → K := fun u v ↦
    q.coeff (Finsupp.single (Sum.inl (Sum.inl u)) 1 + Finsupp.single (Sum.inl (Sum.inr v)) 1)
  have hdisj₁₂ : Disjoint (Set.range (Sum.inl ∘ Sum.inl : Fin k ⊕ Fin m₁ → τ))
      (Set.range (Sum.inl ∘ Sum.inr : Fin k ⊕ Fin m₂ → τ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    cases hv
  ext d
  have hterm : ∀ (u : Fin k ⊕ Fin m₁) (v : Fin k ⊕ Fin m₂),
      (MvPolynomial.C (a u v) * MvPolynomial.X (Sum.inl (Sum.inl u) : τ) *
          MvPolynomial.X (Sum.inl (Sum.inr v) : τ)).coeff d =
        if Finsupp.single (Sum.inl (Sum.inl u) : τ) 1 +
            Finsupp.single (Sum.inl (Sum.inr v) : τ) 1 = d then a u v else 0 := by
    intro u v
    rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
    split_ifs
    · exact mul_one _
    · exact mul_zero _
  have hsum_eq :
      (∑ u : Fin k ⊕ Fin m₁, ∑ v : Fin k ⊕ Fin m₂,
        MvPolynomial.C
          (q.coeff (Finsupp.single (Sum.inl (Sum.inl u)) 1 +
            Finsupp.single (Sum.inl (Sum.inr v)) 1)) *
          MvPolynomial.X (Sum.inl (Sum.inl u)) *
          MvPolynomial.X (Sum.inl (Sum.inr v))).coeff d =
        ∑ u : Fin k ⊕ Fin m₁, ∑ v : Fin k ⊕ Fin m₂,
          if Finsupp.single (Sum.inl (Sum.inl u) : τ) 1 +
              Finsupp.single (Sum.inl (Sum.inr v) : τ) 1 = d then a u v else 0 := by
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [MvPolynomial.coeff_sum]
    exact Finset.sum_congr rfl fun v _ ↦ hterm u v
  rw [hsum_eq]
  by_cases hd_supp : d ∈ q.support
  · have hcd : q.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd_supp
    have hd_deg : d.degree = 2 := by rw [Finsupp.degree_eq_weight_one]; exact hq_hom hcd
    obtain ⟨x, ⟨u, rfl⟩, hdx⟩ := (mem_linearIdeal_coordSubspace_iff _ q).mp hq1 d hd_supp
    obtain ⟨y, ⟨v, rfl⟩, hdy⟩ := (mem_linearIdeal_coordSubspace_iff _ q).mp hq2 d hd_supp
    have hd_eq := eq_single_add_single_of_degree_two_disjoint hdisj₁₂ hd_deg ⟨u, rfl⟩ ⟨v, rfl⟩
      hdx hdy
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · simp [hd_eq, a]
      · intro v' _ hv'
        have hne : Finsupp.single (Sum.inl (Sum.inl u) : τ) 1 +
            Finsupp.single (Sum.inl (Sum.inr v')) 1 ≠ d := by
          rw [hd_eq]
          intro hEq
          have := (single_pair_inj_disjoint (by simp) hEq).2
          exact hv' (by cases this; rfl)
        simp [hne]
      · simp
    · intro u' _ hu'
      refine Finset.sum_eq_zero fun v' _ ↦ ?_
      have hne : Finsupp.single (Sum.inl (Sum.inl u') : τ) 1 +
          Finsupp.single (Sum.inl (Sum.inr v')) 1 ≠ d := by
        rw [hd_eq]
        intro hEq
        have := (single_pair_inj_disjoint (by simp) hEq).1
        exact hu' (by cases this; rfl)
      simp [hne]
    · simp
  · have hcd0 : q.coeff d = 0 := by
      by_contra hne
      exact hd_supp (MvPolynomial.mem_support_iff.mpr hne)
    rw [hcd0]
    symm
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs with hEq
    · dsimp [a]; rw [hEq, hcd0]
    · rfl

private lemma coeff_vanish_outside_kk {K : Type*} [CommRing K] {k m₁ m₂ : ℕ}
    (a : (Fin k ⊕ Fin m₁) → (Fin k ⊕ Fin m₂) → K)
    (hcoeff : ∀ m : Fin k ⊕ Fin m₁ ⊕ Fin m₂ →₀ ℕ,
      (∑ u : Fin k ⊕ Fin m₁, ∑ v : Fin k ⊕ Fin m₂,
        match u, v with
        | Sum.inl i, Sum.inl j =>
          if Finsupp.single (Sum.inl i : Fin k ⊕ Fin m₁ ⊕ Fin m₂) 1 +
              Finsupp.single (Sum.inl j) 1 = m
          then - a (Sum.inl i) (Sum.inl j) else 0
        | Sum.inl i, Sum.inr b' =>
          if Finsupp.single (Sum.inl i : Fin k ⊕ Fin m₁ ⊕ Fin m₂) 1 +
              Finsupp.single (Sum.inr (Sum.inr b')) 1 = m
          then a (Sum.inl i) (Sum.inr b') else 0
        | Sum.inr a', Sum.inl j =>
          if Finsupp.single (Sum.inr (Sum.inl a') : Fin k ⊕ Fin m₁ ⊕ Fin m₂) 1 +
              Finsupp.single (Sum.inl j) 1 = m
          then - a (Sum.inr a') (Sum.inl j) else 0
        | Sum.inr a', Sum.inr b' =>
          if Finsupp.single (Sum.inr (Sum.inl a') : Fin k ⊕ Fin m₁ ⊕ Fin m₂) 1 +
              Finsupp.single (Sum.inr (Sum.inr b')) 1 = m
          then a (Sum.inr a') (Sum.inr b') else 0) = 0) :
    (∀ (a' : Fin m₁) (b' : Fin m₂), a (Sum.inr a') (Sum.inr b') = 0) ∧
    (∀ (a' : Fin m₁) (j : Fin k), a (Sum.inr a') (Sum.inl j) = 0) ∧
    (∀ (i : Fin k) (b' : Fin m₂), a (Sum.inl i) (Sum.inr b') = 0) := by
  classical
  let τΨ := Fin k ⊕ Fin m₁ ⊕ Fin m₂
  let Idx₂ := Fin k ⊕ Fin m₂
  have ha_inr_inr : ∀ (a' : Fin m₁) (b' : Fin m₂), a (Sum.inr a') (Sum.inr b') = 0 := by
    intro a' b'
    let m0 : τΨ →₀ ℕ :=
      Finsupp.single (Sum.inr (Sum.inl a')) 1 + Finsupp.single (Sum.inr (Sum.inr b')) 1
    have h0 := hcoeff m0
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero, zero_add] at h0
    swap
    · intro i _
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro b₂ _
        have hne : Finsupp.single (Sum.inl i : τΨ) 1 +
            Finsupp.single (Sum.inr (Sum.inr b₂)) 1 ≠ m0 := fun hEq ↦ by
          have := congrArg (fun d : τΨ →₀ ℕ ↦ d (Sum.inl i)) hEq
          simp [m0] at this
        simp [hne]
      · intro j _
        have hne : Finsupp.single (Sum.inl i : τΨ) 1 + Finsupp.single (Sum.inl j) 1 ≠ m0 :=
          fun hEq ↦ by
            have := congrArg (fun d : τΨ →₀ ℕ ↦ d (Sum.inl i)) hEq
            simp [m0, Finsupp.single_apply] at this
        simp [hne]
    rw [Finset.sum_eq_single a'] at h0
    · rw [Fintype.sum_sum_type] at h0
      have hlj : (∑ j : Fin k,
          if Finsupp.single (Sum.inr (Sum.inl a') : τΨ) 1 + Finsupp.single (Sum.inl j) 1 = m0
          then - a (Sum.inr a') (Sum.inl j) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : Finsupp.single (Sum.inr (Sum.inl a') : τΨ) 1 +
            Finsupp.single (Sum.inl j) 1 ≠ m0 := fun hEq ↦ by
          have := congrArg (fun d : τΨ →₀ ℕ ↦ d (Sum.inl j)) hEq
          simp [m0] at this
        simp [hne]
      rw [hlj, zero_add, Finset.sum_eq_single b'] at h0
      · simpa [m0] using h0
      · intro b₂ _ hb₂
        have hne : Finsupp.single (Sum.inr (Sum.inl a') : τΨ) 1 +
            Finsupp.single (Sum.inr (Sum.inr b₂)) 1 ≠ m0 := fun hEq ↦
          hb₂ (by have := (single_pair_inj_disjoint (by simp) hEq).2; cases this; rfl)
        simp [hne]
      · simp
    · intro a₂ _ ha₂
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro b₂ _
        have hne : Finsupp.single (Sum.inr (Sum.inl a₂) : τΨ) 1 +
            Finsupp.single (Sum.inr (Sum.inr b₂)) 1 ≠ m0 := fun hEq ↦
          ha₂ (by have := (single_pair_inj_disjoint (by simp) hEq).1; cases this; rfl)
        simp [hne]
      · intro j _
        have hne : Finsupp.single (Sum.inr (Sum.inl a₂) : τΨ) 1 +
            Finsupp.single (Sum.inl j) 1 ≠ m0 := fun hEq ↦ by
          have := congrArg (fun d : τΨ →₀ ℕ ↦ d (Sum.inl j)) hEq
          simp [m0] at this
        simp [hne]
    · simp
  have ha_inr_inl : ∀ (a' : Fin m₁) (j : Fin k), a (Sum.inr a') (Sum.inl j) = 0 := by
    intro a' j
    let m0 : τΨ →₀ ℕ := Finsupp.single (Sum.inr (Sum.inl a')) 1 + Finsupp.single (Sum.inl j) 1
    have h0 := hcoeff m0
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero, zero_add] at h0
    swap
    · intro i _
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro b₂ _
        have hne : Finsupp.single (Sum.inl i : τΨ) 1 +
            Finsupp.single (Sum.inr (Sum.inr b₂)) 1 ≠ m0 := fun hEq ↦ by
          have hval := congrArg (fun d : τΨ →₀ ℕ ↦ d (Sum.inr (Sum.inr b₂))) hEq
          dsimp only [m0] at hval
          rw [Finsupp.add_apply, Finsupp.add_apply,
            Finsupp.single_eq_of_ne (by rintro ⟨⟩), Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by rintro ⟨⟩),
            Finsupp.single_eq_of_ne (by rintro ⟨⟩)] at hval
          omega
        simp [hne]
      · intro j₂ _
        have hne : Finsupp.single (Sum.inl i : τΨ) 1 + Finsupp.single (Sum.inl j₂) 1 ≠ m0 :=
          fun hEq ↦ by
            have := congrArg (fun d : τΨ →₀ ℕ ↦ d (Sum.inr (Sum.inl a'))) hEq
            simp [m0] at this
        simp [hne]
    rw [Finset.sum_eq_single a'] at h0
    · rw [Fintype.sum_sum_type] at h0
      have hr : (∑ b₂ : Fin m₂,
          if Finsupp.single (Sum.inr (Sum.inl a') : τΨ) 1 +
              Finsupp.single (Sum.inr (Sum.inr b₂)) 1 = m0
          then a (Sum.inr a') (Sum.inr b₂) else 0) = 0 :=
        Finset.sum_eq_zero fun b₂ _ ↦ by simp [ha_inr_inr a' b₂]
      rw [hr, add_zero, Finset.sum_eq_single j] at h0
      · exact neg_eq_zero.mp (by simpa [m0] using h0)
      · intro j₂ _ hj₂
        have hne : Finsupp.single (Sum.inr (Sum.inl a') : τΨ) 1 +
            Finsupp.single (Sum.inl j₂) 1 ≠ m0 := fun hEq ↦
          hj₂ (by have := (single_pair_inj_disjoint (by simp) hEq).2; cases this; rfl)
        simp [hne]
      · simp
    · intro a₂ _ ha₂
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro b₂ _; simp [ha_inr_inr a₂ b₂]
      · intro j₂ _
        have hne : Finsupp.single (Sum.inr (Sum.inl a₂) : τΨ) 1 +
            Finsupp.single (Sum.inl j₂) 1 ≠ m0 := fun hEq ↦
          ha₂ (by have := (single_pair_inj_disjoint (by simp) hEq).1; cases this; rfl)
        simp [hne]
    · simp
  have ha_inl_inr : ∀ (i : Fin k) (b' : Fin m₂), a (Sum.inl i) (Sum.inr b') = 0 := by
    intro i b'
    let m0 : τΨ →₀ ℕ := Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr (Sum.inr b')) 1
    have h0 := hcoeff m0
    rw [Fintype.sum_sum_type, add_comm, Finset.sum_eq_zero, zero_add] at h0
    swap
    · intro a₂ _
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro b₂ _; simp [ha_inr_inr a₂ b₂]
      · intro j₂ _; simp [ha_inr_inl a₂ j₂]
    rw [Finset.sum_eq_single i] at h0
    · rw [Fintype.sum_sum_type] at h0
      have hlj : (∑ j₂ : Fin k,
          if Finsupp.single (Sum.inl i : τΨ) 1 + Finsupp.single (Sum.inl j₂) 1 = m0
          then - a (Sum.inl i) (Sum.inl j₂) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j₂ _ ↦ ?_
        have hne : Finsupp.single (Sum.inl i : τΨ) 1 + Finsupp.single (Sum.inl j₂) 1 ≠ m0 :=
          fun hEq ↦ by
            have := congrArg (fun d : τΨ →₀ ℕ ↦ d (Sum.inr (Sum.inr b'))) hEq
            simp [m0] at this
        simp [hne]
      rw [hlj, zero_add, Finset.sum_eq_single b'] at h0
      · simpa [m0] using h0
      · intro b₂ _ hb₂
        have hne : Finsupp.single (Sum.inl i : τΨ) 1 +
            Finsupp.single (Sum.inr (Sum.inr b₂)) 1 ≠ m0 := fun hEq ↦
          hb₂ (by have := (single_pair_inj_disjoint (by simp) hEq).2; cases this; rfl)
        simp [hne]
      · simp
    · intro i₂ _ hi₂
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro b₂ _
        have hne : Finsupp.single (Sum.inl i₂ : τΨ) 1 +
            Finsupp.single (Sum.inr (Sum.inr b₂)) 1 ≠ m0 := fun hEq ↦
          hi₂ (by have := (single_pair_inj_disjoint (by simp) hEq).1; cases this; rfl)
        simp [hne]
      · intro j₂ _
        have hne : Finsupp.single (Sum.inl i₂ : τΨ) 1 + Finsupp.single (Sum.inl j₂) 1 ≠ m0 :=
          fun hEq ↦ by
            have := congrArg (fun d : τΨ →₀ ℕ ↦ d (Sum.inr (Sum.inr b'))) hEq
            simp [m0] at this
        simp [hne]
    · simp
  exact ⟨ha_inr_inr, ha_inr_inl, ha_inl_inr⟩

private lemma coeff_skew_on_kk {K : Type*} [CommRing K] {k : ℕ}
    (b : Fin k → Fin k → K)
    (hcoeff : ∀ m : Fin k →₀ ℕ,
      (∑ i : Fin k, ∑ j : Fin k,
        if Finsupp.single i 1 + Finsupp.single j 1 = m then - b i j else 0) = 0) :
    (∀ i : Fin k, b i i = 0) ∧ (∀ i j : Fin k, i < j → b j i = - b i j) := by
  classical
  have hdiag : ∀ i : Fin k, b i i = 0 := by
    intro i
    let m0 : Fin k →₀ ℕ := Finsupp.single i 1 + Finsupp.single i 1
    have h0 := hcoeff m0
    rw [Finset.sum_eq_single i] at h0
    · rw [Finset.sum_eq_single i] at h0
      · exact neg_eq_zero.mp (by simpa [m0] using h0)
      · intro j _ hj
        have hne : Finsupp.single i 1 + Finsupp.single j 1 ≠ m0 := fun hEq ↦ by
          have := congrArg (fun d : Fin k →₀ ℕ ↦ d i) hEq
          rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hj.symm] at this
          simp [m0] at this
        simp [hne]
      · simp
    · intro i₂ _ hi₂
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : Finsupp.single i₂ 1 + Finsupp.single j 1 ≠ m0 := fun hEq ↦ by
        have := congrArg (fun d : Fin k →₀ ℕ ↦ d i₂) hEq
        simp [m0, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hi₂] at this
      simp [hne]
    · simp
  have hskew : ∀ i j : Fin k, i < j → b j i = - b i j := by
    intro i j hij
    have hij_ne : i ≠ j := ne_of_lt hij
    let m0 : Fin k →₀ ℕ := Finsupp.single i 1 + Finsupp.single j 1
    have h0 := hcoeff m0
    have hpair_eq : ∀ i' j' : Fin k,
        Finsupp.single i' 1 + Finsupp.single j' 1 = m0 ↔
          (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) := by
      intro i' j'
      refine ⟨fun hEq ↦ ?_, fun h ↦ ?_⟩
      · have hi_mem : i' = i ∨ j' = i := by
          by_contra hnot; push Not at hnot
          have := congrArg (fun d : Fin k →₀ ℕ ↦ d i) hEq
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hnot.1.symm,
            Finsupp.single_eq_of_ne hnot.2.symm] at this
          have hm0i : m0 i = 1 := by simp [m0, Finsupp.single_eq_of_ne hij_ne]
          omega
        have hj_mem : i' = j ∨ j' = j := by
          by_contra hnot; push Not at hnot
          have := congrArg (fun d : Fin k →₀ ℕ ↦ d j) hEq
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hnot.1.symm,
            Finsupp.single_eq_of_ne hnot.2.symm] at this
          have hm0j : m0 j = 1 := by simp [m0, Finsupp.single_eq_of_ne hij_ne.symm]
          omega
        rcases hi_mem with rfl | rfl <;> rcases hj_mem with rfl | rfl
        · exact (hij_ne rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hij_ne rfl).elim
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact add_comm _ _
    simp_rw [hpair_eq] at h0
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩)] at h0
    have hrest : (∑ x ∈ (Finset.univ.erase i).erase j, ∑ j' : Fin k,
        if x = i ∧ j' = j ∨ x = j ∧ j' = i then - b x j' else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
      have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
      have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [hxi, hxj]
    rw [hrest, add_zero] at h0
    have hsum_i : (∑ j' : Fin k,
        if i = i ∧ j' = j ∨ i = j ∧ j' = i then - b i j' else 0) = - b i j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [hij_ne, hj']
      · simp
    have hsum_j : (∑ j' : Fin k,
        if j = i ∧ j' = j ∨ j = j ∧ j' = i then - b j j' else 0) = - b j i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j' _ hj'; simp [hij_ne.symm, hj']
      · simp
    rw [hsum_i, hsum_j, ← neg_add, neg_eq_zero] at h0
    exact eq_neg_of_add_eq_zero_right h0
  exact ⟨hdiag, hskew⟩

private lemma quadraticPart_inf_three_extended_coord {K : Type*} [Field K]
    (k m₁ m₂ m₃ : ℕ)
    (P₃ : Submodule K ↥(LinearForms (((Fin k ⊕ Fin m₁) ⊕ (Fin k ⊕ Fin m₂)) ⊕ Fin m₃) K))
    (hP₃_lo :
      Submodule.span K
        (Set.range fun i : Fin k ↦
          varLinearForm K (Sum.inl (Sum.inl (Sum.inl i))) +
            varLinearForm K (Sum.inl (Sum.inr (Sum.inl i)))) ≤ P₃)
    (hP₃_hi :
      P₃ ≤
        Submodule.span K
          (Set.range fun i : Fin k ↦
            varLinearForm K (Sum.inl (Sum.inl (Sum.inl i))) +
              varLinearForm K (Sum.inl (Sum.inr (Sum.inl i)))) ⊔
          coordSubspace K (Set.range Sum.inr)) :
    homogeneousPart
      (linearIdeal (coordSubspace K (Set.range (Sum.inl ∘ Sum.inl))) ⊓
        linearIdeal (coordSubspace K (Set.range (Sum.inl ∘ Sum.inr))) ⊓
        linearIdeal P₃) 2 =
      Submodule.span K
        (Set.range fun p : {p : Fin k × Fin k // p.1 < p.2} ↦
          (MvPolynomial.X (Sum.inl (Sum.inl (Sum.inl p.1.1))) *
            MvPolynomial.X (Sum.inl (Sum.inr (Sum.inl p.1.2))) -
            MvPolynomial.X (Sum.inl (Sum.inl (Sum.inl p.1.2))) *
              MvPolynomial.X (Sum.inl (Sum.inr (Sum.inl p.1.1))) :
                MvPolynomial (((Fin k ⊕ Fin m₁) ⊕ (Fin k ⊕ Fin m₂)) ⊕ Fin m₃) K)) := by
  classical
  let τ := ((Fin k ⊕ Fin m₁) ⊕ (Fin k ⊕ Fin m₂)) ⊕ Fin m₃
  let xIdx : Fin k → τ := fun i ↦ Sum.inl (Sum.inl (Sum.inl i))
  let yIdx : Fin k → τ := fun j ↦ Sum.inl (Sum.inr (Sum.inl j))
  let minor : {p : Fin k × Fin k // p.1 < p.2} → MvPolynomial τ K := fun p ↦
    MvPolynomial.X (xIdx p.1.1) * MvPolynomial.X (yIdx p.1.2) -
      MvPolynomial.X (xIdx p.1.2) * MvPolynomial.X (yIdx p.1.1)
  let M : Submodule K (MvPolynomial τ K) := Submodule.span K (Set.range minor)
  refine le_antisymm ?_ ?_
  · intro q hq
    rcases mem_homogeneousPart.mp hq with ⟨⟨⟨hq1, hq2⟩, hq3⟩, hq_hom⟩
    let Idx₁ := Fin k ⊕ Fin m₁
    let Idx₂ := Fin k ⊕ Fin m₂
    let a : Idx₁ → Idx₂ → K := fun u v ↦
      q.coeff (Finsupp.single (Sum.inl (Sum.inl u)) 1 + Finsupp.single (Sum.inl (Sum.inr v)) 1)
    have hq_sum := eq_sum_coord_prod_of_mem_inf_two hq1 hq2 hq_hom
    let τΨ := Fin k ⊕ Fin m₁ ⊕ Fin m₂
    let ψ : MvPolynomial τ K →ₐ[K] MvPolynomial τΨ K :=
      MvPolynomial.aeval fun idx ↦
        match idx with
        | Sum.inl (Sum.inl (Sum.inl i)) => MvPolynomial.X (Sum.inl i)
        | Sum.inl (Sum.inl (Sum.inr a')) => MvPolynomial.X (Sum.inr (Sum.inl a'))
        | Sum.inl (Sum.inr (Sum.inl j)) => - MvPolynomial.X (Sum.inl j)
        | Sum.inl (Sum.inr (Sum.inr b')) => MvPolynomial.X (Sum.inr (Sum.inr b'))
        | Sum.inr _ => 0
    have hψ_ker : linearIdeal P₃ ≤ RingHom.ker ψ.toRingHom := by
      refine (linearIdeal_mono hP₃_hi).trans ?_
      rw [linearIdeal_sup, sup_le_iff]
      constructor
      · rw [linearIdeal_def, Ideal.span_le]
        rintro _ ⟨ℓ, hℓ, rfl⟩
        induction hℓ using Submodule.span_induction with
        | mem x hx => rcases hx with ⟨i, rfl⟩; simp [RingHom.mem_ker, ψ]
        | zero => simp
        | add x y _ _ hx hy => rw [Submodule.coe_add]; exact Ideal.add_mem _ hx hy
        | smul c x _ hx =>
          rw [SetLike.val_smul, MvPolynomial.smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ hx
      · rw [linearIdeal_coordSubspace, Ideal.span_le]
        rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
        change ψ (MvPolynomial.X (Sum.inr t)) = 0
        simp [ψ]
    have hψq : ψ q = 0 := hψ_ker hq3
    have hψC : ∀ c : K, ψ (MvPolynomial.C c) = MvPolynomial.C c := ψ.commutes
    have hcoeff_neg : ∀ (g : MvPolynomial τΨ K) (m : τΨ →₀ ℕ), (-g).coeff m = -g.coeff m :=
      fun g m ↦ by
        have h : (g + -g).coeff m = g.coeff m + (-g).coeff m := rfl
        rw [add_neg_cancel] at h
        exact eq_neg_of_add_eq_zero_right h.symm
    rw [hq_sum, map_sum] at hψq
    simp_rw [map_sum, map_mul, hψC] at hψq
    have hcoeff_ψ : ∀ m : τΨ →₀ ℕ,
        (∑ u : Idx₁, ∑ v : Idx₂,
          match u, v with
          | Sum.inl i, Sum.inl j =>
            if Finsupp.single (Sum.inl i : τΨ) 1 + Finsupp.single (Sum.inl j) 1 = m
            then - a (Sum.inl i) (Sum.inl j) else 0
          | Sum.inl i, Sum.inr b' =>
            if Finsupp.single (Sum.inl i : τΨ) 1 + Finsupp.single (Sum.inr (Sum.inr b')) 1 = m
            then a (Sum.inl i) (Sum.inr b') else 0
          | Sum.inr a', Sum.inl j =>
            if Finsupp.single (Sum.inr (Sum.inl a') : τΨ) 1 + Finsupp.single (Sum.inl j) 1 = m
            then - a (Sum.inr a') (Sum.inl j) else 0
          | Sum.inr a', Sum.inr b' =>
            if Finsupp.single (Sum.inr (Sum.inl a') : τΨ) 1 +
                Finsupp.single (Sum.inr (Sum.inr b')) 1 = m
            then a (Sum.inr a') (Sum.inr b') else 0) = 0 := by
      intro m
      conv_rhs => rw [show (0 : K) = (0 : MvPolynomial τΨ K).coeff m from rfl, ← hψq]
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      symm
      cases u <;> cases v <;>
      · simp only [ψ, a, MvPolynomial.aeval_X]
        try rw [mul_neg, hcoeff_neg]
        rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
        split_ifs <;> simp
    obtain ⟨ha_inr_inr, ha_inr_inl, ha_inl_inr⟩ := coeff_vanish_outside_kk a hcoeff_ψ
    have hcoeff_kk : ∀ m : Fin k →₀ ℕ,
        (∑ i : Fin k, ∑ j : Fin k,
          if Finsupp.single i 1 + Finsupp.single j 1 = m
          then - a (Sum.inl i) (Sum.inl j) else 0) = 0 := by
      intro m
      let m' : τΨ →₀ ℕ := m.embDomain ⟨Sum.inl, Sum.inl_injective⟩
      have h0 := hcoeff_ψ m'
      rw [Fintype.sum_sum_type, add_comm, Finset.sum_eq_zero, zero_add] at h0
      swap
      · intro a₂ _
        rw [Fintype.sum_sum_type, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
        · intro b₂ _; simp [ha_inr_inr a₂ b₂]
        · intro j₂ _; simp [ha_inr_inl a₂ j₂]
      conv_rhs => rw [← h0]
      symm
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_sum_type]
      have hb0 : (∑ b₂ : Fin m₂,
          if Finsupp.single (Sum.inl i : τΨ) 1 + Finsupp.single (Sum.inr (Sum.inr b₂)) 1 = m'
          then a (Sum.inl i) (Sum.inr b₂) else 0) = 0 :=
        Finset.sum_eq_zero fun b₂ _ ↦ by simp [ha_inl_inr i b₂]
      rw [hb0, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only
      have hemb_iff :
          Finsupp.single (Sum.inl i : τΨ) 1 + Finsupp.single (Sum.inl j) 1 = m' ↔
            Finsupp.single i 1 + Finsupp.single j 1 = m := by
        have h1 : ∀ z : Fin k,
            (Finsupp.single (Sum.inl i : τΨ) 1) (Sum.inl z) = (Finsupp.single i 1) z := fun z ↦ by
          by_cases hiz : z = i
          · subst hiz; simp
          · rw [Finsupp.single_eq_of_ne (show Sum.inl z ≠ (Sum.inl i : τΨ) by simpa using hiz),
              Finsupp.single_eq_of_ne hiz]
        have h2 : ∀ z : Fin k,
            (Finsupp.single (Sum.inl j : τΨ) 1) (Sum.inl z) = (Finsupp.single j 1) z := fun z ↦ by
          by_cases hjz : z = j
          · subst hjz; simp
          · rw [Finsupp.single_eq_of_ne (show Sum.inl z ≠ (Sum.inl j : τΨ) by simpa using hjz),
              Finsupp.single_eq_of_ne hjz]
        constructor
        · intro hEq
          ext z
          have hz := congrArg (fun d : τΨ →₀ ℕ ↦ d (Sum.inl z)) hEq
          rw [Finsupp.add_apply, h1 z, h2 z] at hz
          dsimp only [m'] at hz
          rw [Finsupp.embDomain_apply (f := ⟨Sum.inl, Sum.inl_injective⟩)] at hz
          simpa [Finsupp.add_apply] using hz
        · rintro rfl
          ext x
          cases x with
          | inl z =>
            rw [Finsupp.add_apply, h1 z, h2 z]
            dsimp only [m']
            rw [Finsupp.embDomain_apply (f := ⟨Sum.inl, Sum.inl_injective⟩)]
            simp [Finsupp.add_apply]
          | inr w =>
            have hnot : (Sum.inr w : τΨ) ∉
                Set.range (⟨Sum.inl, Sum.inl_injective⟩ : Fin k ↪ τΨ) := by
              rintro ⟨_, ⟨⟩⟩
            rw [Finsupp.add_apply,
              Finsupp.single_eq_of_ne (by rintro ⟨⟩),
              Finsupp.single_eq_of_ne (by rintro ⟨⟩), add_zero]
            dsimp only [m']
            rw [Finsupp.embDomain_of_notMem_range]
            exact hnot
      by_cases hc1 : Finsupp.single (Sum.inl i : τΨ) 1 + Finsupp.single (Sum.inl j) 1 = m'
      · have hc2 : Finsupp.single i 1 + Finsupp.single j 1 = m := hemb_iff.mp hc1
        simp [hc1, hc2]
      · have hc2 : Finsupp.single i 1 + Finsupp.single j 1 ≠ m := fun h ↦ hc1 (hemb_iff.mpr h)
        simp [hc1, hc2]
    obtain ⟨ha_diag, ha_skew⟩ := coeff_skew_on_kk (fun i j ↦ a (Sum.inl i) (Sum.inl j)) hcoeff_kk
    have hq_kk :
        q = ∑ i : Fin k, ∑ j : Fin k,
          MvPolynomial.C (a (Sum.inl i) (Sum.inl j)) *
            MvPolynomial.X (xIdx i) * MvPolynomial.X (yIdx j) := by
      rw [hq_sum, Fintype.sum_sum_type]
      have hR : (∑ a' : Fin m₁, ∑ v : Idx₂,
          MvPolynomial.C (a (Sum.inr a') v) *
            MvPolynomial.X (Sum.inl (Sum.inl (Sum.inr a')) : τ) *
            MvPolynomial.X (Sum.inl (Sum.inr v) : τ)) =
          (0 : MvPolynomial τ K) := by
        refine Finset.sum_eq_zero fun a' _ ↦ ?_
        rw [Fintype.sum_sum_type, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
        · intro b'; simp [ha_inr_inr a' b']
        · intro j; simp [ha_inr_inl a' j]
      rw [hR, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_sum_type]
      have hrb : (∑ b' : Fin m₂,
          MvPolynomial.C (a (Sum.inl i) (Sum.inr b')) * MvPolynomial.X (xIdx i) *
            MvPolynomial.X (Sum.inl (Sum.inr (Sum.inr b')))) = 0 :=
        Finset.sum_eq_zero fun b' _ ↦ by simp [ha_inl_inr i b']
      rw [hrb, add_zero]
    rw [hq_kk]
    refine sum_fin_skew_mem _ (fun i ↦ by simp [ha_diag i]) fun i j hij ↦ ?_
    rw [ha_skew i j hij, map_neg]
    have hminor_eq :
        MvPolynomial.C (a (Sum.inl i) (Sum.inl j)) * MvPolynomial.X (xIdx i) *
            MvPolynomial.X (yIdx j) +
          - MvPolynomial.C (a (Sum.inl i) (Sum.inl j)) * MvPolynomial.X (xIdx j) *
            MvPolynomial.X (yIdx i) =
          a (Sum.inl i) (Sum.inl j) • minor ⟨(i, j), hij⟩ := by
      dsimp [minor]; rw [MvPolynomial.smul_eq_C_mul]; ring
    rw [hminor_eq]
    exact Submodule.smul_mem M _ (Submodule.subset_span ⟨⟨(i, j), hij⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, mem_homogeneousPart]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · dsimp [minor]
      rw [linearIdeal_coordSubspace]
      exact sub_mem
        (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨xIdx p.1.1, ⟨Sum.inl p.1.1, rfl⟩, rfl⟩))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨xIdx p.1.2, ⟨Sum.inl p.1.2, rfl⟩, rfl⟩))
    · dsimp [minor]
      rw [linearIdeal_coordSubspace]
      exact sub_mem
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨yIdx p.1.2, ⟨Sum.inl p.1.2, rfl⟩, rfl⟩))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨yIdx p.1.1, ⟨Sum.inl p.1.1, rfl⟩, rfl⟩))
    · refine linearIdeal_mono hP₃_lo ?_
      have hid : minor p =
          ((varLinearForm K (xIdx p.1.1) + varLinearForm K (yIdx p.1.1) : ↥(LinearForms τ K)) :
              MvPolynomial τ K) * MvPolynomial.X (yIdx p.1.2) -
            ((varLinearForm K (xIdx p.1.2) + varLinearForm K (yIdx p.1.2) : ↥(LinearForms τ K)) :
              MvPolynomial τ K) * MvPolynomial.X (yIdx p.1.1) := by
        dsimp [minor]; simp only [coe_varLinearForm]; ring
      change minor p ∈ _
      rw [hid]
      exact sub_mem
        (Ideal.mul_mem_right _ _ (mem_linearIdeal_of_mem (Submodule.subset_span ⟨p.1.1, rfl⟩)))
        (Ideal.mul_mem_right _ _ (mem_linearIdeal_of_mem (Submodule.subset_span ⟨p.1.2, rfl⟩)))
    · dsimp [minor]
      exact ((MvPolynomial.isHomogeneous_X K _).mul (MvPolynomial.isHomogeneous_X K _)).sub
        ((MvPolynomial.isHomogeneous_X K _).mul (MvPolynomial.isHomogeneous_X K _))

private lemma linearIndependent_minors {K : Type*} [Field K] (k m₁ m₂ m₃ : ℕ) :
    LinearIndependent K
      (fun p : {p : Fin k × Fin k // p.1 < p.2} ↦
        (MvPolynomial.X (Sum.inl (Sum.inl (Sum.inl p.1.1))) *
          MvPolynomial.X (Sum.inl (Sum.inr (Sum.inl p.1.2))) -
          MvPolynomial.X (Sum.inl (Sum.inl (Sum.inl p.1.2))) *
            MvPolynomial.X (Sum.inl (Sum.inr (Sum.inl p.1.1))) :
              MvPolynomial (((Fin k ⊕ Fin m₁) ⊕ (Fin k ⊕ Fin m₂)) ⊕ Fin m₃) K)) := by
  classical
  let τ := ((Fin k ⊕ Fin m₁) ⊕ (Fin k ⊕ Fin m₂)) ⊕ Fin m₃
  let xIdx : Fin k → τ := fun i ↦ Sum.inl (Sum.inl (Sum.inl i))
  let yIdx : Fin k → τ := fun j ↦ Sum.inl (Sum.inr (Sum.inl j))
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  let d₀ : τ →₀ ℕ := Finsupp.single (xIdx p.1.1) 1 + Finsupp.single (yIdx p.1.2) 1
  have hc0 :
      ((∑ q : {p : Fin k × Fin k // p.1 < p.2},
        g q • (MvPolynomial.X (xIdx q.1.1) * MvPolynomial.X (yIdx q.1.2) -
          MvPolynomial.X (xIdx q.1.2) * MvPolynomial.X (yIdx q.1.1))) :
            MvPolynomial τ K).coeff d₀ = 0 := by
    rw [hg]; rfl
  rw [MvPolynomial.coeff_sum] at hc0
  have hterm : ∀ q : {p : Fin k × Fin k // p.1 < p.2},
      ((g q • (MvPolynomial.X (xIdx q.1.1) * MvPolynomial.X (yIdx q.1.2) -
          MvPolynomial.X (xIdx q.1.2) * MvPolynomial.X (yIdx q.1.1)) :
            MvPolynomial τ K)).coeff d₀ =
        if q = p then g p else 0 := by
    intro q
    have hsub_coeff : ∀ a b : MvPolynomial τ K, (a - b).coeff d₀ = a.coeff d₀ - b.coeff d₀ := by
      intro a b
      have h1 : ((a - b) + b).coeff d₀ = (a - b).coeff d₀ + b.coeff d₀ := rfl
      rw [sub_add_cancel] at h1
      exact eq_sub_of_add_eq h1.symm
    rw [MvPolynomial.coeff_smul, smul_eq_mul, hsub_coeff, MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial]
    have hne_swap :
        Finsupp.single (xIdx q.1.2) 1 + Finsupp.single (yIdx q.1.1) 1 ≠ d₀ := by
      intro hEq
      have h12 := single_pair_inj_disjoint (by dsimp [xIdx, yIdx]; rintro ⟨⟩) hEq
      have hq1 : q.1.2 = p.1.1 := Sum.inl_injective (Sum.inl_injective (Sum.inl_injective h12.1))
      have hq2 : q.1.1 = p.1.2 := Sum.inl_injective (Sum.inr_injective (Sum.inl_injective h12.2))
      have := q.2; have := p.2
      omega
    simp only [hne_swap, ↓reduceIte, sub_zero]
    by_cases hqp : q = p
    · subst hqp; simp [d₀]
    · have hne_same :
          Finsupp.single (xIdx q.1.1) 1 + Finsupp.single (yIdx q.1.2) 1 ≠ d₀ := by
        intro hEq
        have h12 := single_pair_inj_disjoint (by dsimp [xIdx, yIdx]; rintro ⟨⟩) hEq
        have hq1 : q.1.1 = p.1.1 := Sum.inl_injective (Sum.inl_injective (Sum.inl_injective h12.1))
        have hq2 : q.1.2 = p.1.2 := Sum.inl_injective (Sum.inr_injective (Sum.inl_injective h12.2))
        exact hqp (Subtype.ext (Prod.ext hq1 hq2))
      simp [hne_same, hqp]
  simp_rw [hterm] at hc0
  simpa using hc0

/-- Explicit `2 × 2` minor basis of the quadratic homogeneous component of
`(x_1, ..., x_k) ∩ (y_1, ..., y_k) ∩ (x_1 + y_1, ..., x_k + y_k)` in
`MvPolynomial (Fin k ⊕ Fin k) K`. -/
theorem quadraticPart_inf_three_coord_eq_span_minors {K : Type*} [Field K] (k : ℕ) :
    homogeneousPart
      (linearIdeal (coordSubspace K (Set.range (Sum.inl : Fin k → Fin k ⊕ Fin k))) ⊓
        linearIdeal (coordSubspace K (Set.range (Sum.inr : Fin k → Fin k ⊕ Fin k))) ⊓
        linearIdeal
          (Submodule.span K
            (Set.range fun i : Fin k ↦
              varLinearForm K (Sum.inl i) + varLinearForm K (Sum.inr i)))) 2 =
      Submodule.span K
        (Set.range fun p : {p : Fin k × Fin k // p.1 < p.2} ↦
          (MvPolynomial.X (Sum.inl p.1.1) * MvPolynomial.X (Sum.inr p.1.2) -
            MvPolynomial.X (Sum.inl p.1.2) * MvPolynomial.X (Sum.inr p.1.1) :
              MvPolynomial (Fin k ⊕ Fin k) K)) := by
  let τ := ((Fin k ⊕ Fin 0) ⊕ (Fin k ⊕ Fin 0)) ⊕ Fin 0
  let eqv : (Fin k ⊕ Fin k) ≃ τ :=
    { toFun := fun s ↦
        match s with
        | Sum.inl i => Sum.inl (Sum.inl (Sum.inl i))
        | Sum.inr j => Sum.inl (Sum.inr (Sum.inl j))
      invFun := fun t ↦
        match t with
        | Sum.inl (Sum.inl (Sum.inl i)) => Sum.inl i
        | Sum.inl (Sum.inl (Sum.inr a)) => Fin.elim0 a
        | Sum.inl (Sum.inr (Sum.inl j)) => Sum.inr j
        | Sum.inl (Sum.inr (Sum.inr b)) => Fin.elim0 b
        | Sum.inr c => Fin.elim0 c
      left_inv := fun s ↦ by cases s <;> rfl
      right_inv := fun t ↦ by
        rcases t with ((i | a) | (j | b)) | c
        · rfl
        · exact Fin.elim0 a
        · rfl
        · exact Fin.elim0 b
        · exact Fin.elim0 c }
  let eL : ↥(LinearForms τ K) ≃ₗ[K] ↥(LinearForms (Fin k ⊕ Fin k) K) :=
    coordBasisEquiv (fun t ↦ varLinearForm K (eqv.symm t))
      (by
        intro ℓ _
        have htop : ℓ ∈ Submodule.span K (Set.range (linearFormsBasis (Fin k ⊕ Fin k) K)) := by
          rw [(linearFormsBasis (Fin k ⊕ Fin k) K).span_eq]; trivial
        refine Submodule.span_mono ?_ htop
        rintro _ ⟨s, rfl⟩
        exact ⟨eqv s, by simp⟩)
      (by rw [finrank_linearForms, Fintype.card_congr eqv])
  let P₃_τ : Submodule K ↥(LinearForms τ K) :=
    Submodule.span K
      (Set.range fun i : Fin k ↦
        varLinearForm K (Sum.inl (Sum.inl (Sum.inl i))) +
          varLinearForm K (Sum.inl (Sum.inr (Sum.inl i))))
  have hP₃_hi : P₃_τ ≤ P₃_τ ⊔ coordSubspace K (Set.range Sum.inr) := le_sup_left
  have hExt := quadraticPart_inf_three_extended_coord (K := K) k 0 0 0 P₃_τ le_rfl hP₃_hi
  have hmap1 : (coordSubspace K (Set.range (Sum.inl ∘ Sum.inl : Fin k ⊕ Fin 0 → τ))).map
      eL.toLinearMap = coordSubspace K (Set.range Sum.inl) := by
    rw [coordSubspace_def, coordSubspace_def, Submodule.map_span, ← Set.image_comp]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_range, Function.comp_apply, LinearEquiv.coe_coe]
    dsimp only [eL]
    simp only [coordBasisEquiv_varLinearForm]
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      cases u with
      | inl i => exact ⟨Sum.inl i, ⟨i, rfl⟩, rfl⟩
      | inr a => exact Fin.elim0 a
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨Sum.inl (Sum.inl (Sum.inl i)), ⟨Sum.inl i, rfl⟩, rfl⟩
  have hmap2 : (coordSubspace K (Set.range (Sum.inl ∘ Sum.inr : Fin k ⊕ Fin 0 → τ))).map
      eL.toLinearMap = coordSubspace K (Set.range Sum.inr) := by
    rw [coordSubspace_def, coordSubspace_def, Submodule.map_span, ← Set.image_comp]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_range, Function.comp_apply, LinearEquiv.coe_coe]
    dsimp only [eL]
    simp only [coordBasisEquiv_varLinearForm]
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      cases v with
      | inl j => exact ⟨Sum.inr j, ⟨j, rfl⟩, rfl⟩
      | inr b => exact Fin.elim0 b
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨Sum.inl (Sum.inr (Sum.inl j)), ⟨Sum.inl j, rfl⟩, rfl⟩
  have hmap3 : P₃_τ.map eL.toLinearMap =
      Submodule.span K
        (Set.range fun i : Fin k ↦ varLinearForm K (Sum.inl i) + varLinearForm K (Sum.inr i)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
    ext x
    simp only [Set.mem_range, Function.comp_apply, map_add, LinearEquiv.coe_coe]
    exact exists_congr fun i ↦ by dsimp only [eL, eqv]; simp
  let fam : Fin 3 → Submodule K ↥(LinearForms τ K) :=
    ![coordSubspace K (Set.range (Sum.inl ∘ Sum.inl)),
      coordSubspace K (Set.range (Sum.inl ∘ Sum.inr)), P₃_τ]
  have hiInf_τ :
      (⨅ t : Fin 3, linearIdeal (fam t)) =
        linearIdeal (coordSubspace K (Set.range (Sum.inl ∘ Sum.inl))) ⊓
          linearIdeal (coordSubspace K (Set.range (Sum.inl ∘ Sum.inr))) ⊓ linearIdeal P₃_τ := by
    ext g
    simp only [Ideal.mem_iInf, Ideal.mem_inf]
    exact ⟨fun h ↦ ⟨⟨h 0, h 1⟩, h 2⟩, fun ⟨⟨h0, h1⟩, h2⟩ i ↦ by fin_cases i <;> assumption⟩
  have hiInf_map :
      Ideal.map (liftLinearEquiv eL).toRingHom (⨅ t : Fin 3, linearIdeal (fam t)) =
        linearIdeal (coordSubspace K (Set.range Sum.inl)) ⊓
          linearIdeal (coordSubspace K (Set.range Sum.inr)) ⊓
          linearIdeal
            (Submodule.span K
              (Set.range fun i : Fin k ↦
                varLinearForm K (Sum.inl i) + varLinearForm K (Sum.inr i))) := by
    rw [map_liftLinearEquiv_iInf_linearIdeal]
    ext g
    simp only [Ideal.mem_iInf, Ideal.mem_inf]
    refine ⟨fun h ↦ ⟨⟨?_, ?_⟩, ?_⟩, fun ⟨⟨h0, h1⟩, h2⟩ i ↦ ?_⟩
    · simpa [fam, hmap1] using h 0
    · simpa [fam, hmap2] using h 1
    · simpa [fam, hmap3] using h 2
    · fin_cases i
      · simpa [fam, hmap1] using h0
      · simpa [fam, hmap2] using h1
      · simpa [fam, hmap3] using h2
  rw [← hiInf_map]
  have hpart_img :
      homogeneousPart (Ideal.map (liftLinearEquiv eL).toRingHom (⨅ t, linearIdeal (fam t))) 2 =
        (homogeneousPart (⨅ t, linearIdeal (fam t)) 2).map (liftLinearEquiv eL).toLinearMap := by
    ext g
    simp only [Submodule.mem_map, AlgEquiv.toLinearMap_apply, mem_homogeneousPart]
    constructor
    · rintro ⟨hgI, hg2⟩
      refine ⟨(liftLinearEquiv eL).symm g, ⟨?_, ?_⟩, (liftLinearEquiv eL).apply_symm_apply g⟩
      · have h' := Ideal.mem_map_of_mem (liftLinearEquiv eL).symm.toRingHom hgI
        rw [Ideal.map_map] at h'
        have hcomp : (liftLinearEquiv eL).symm.toRingHom.comp (liftLinearEquiv eL).toRingHom =
            RingHom.id _ := RingHom.ext fun z ↦ (liftLinearEquiv eL).symm_apply_apply z
        rwa [hcomp, Ideal.map_id] at h'
      · rw [liftLinearEquiv_symm, liftLinearEquiv_apply]
        exact isHomogeneous_liftLinearMap eL.symm.toLinearMap hg2
    · rintro ⟨h, ⟨hhI, hh2⟩, rfl⟩
      refine ⟨Ideal.mem_map_of_mem _ hhI, ?_⟩
      rw [liftLinearEquiv_apply]
      exact isHomogeneous_liftLinearMap eL.toLinearMap hh2
  rw [hpart_img, hiInf_τ, hExt, Submodule.map_span, ← Set.range_comp]
  congr 1
  ext g
  simp only [Set.mem_range, Function.comp_apply]
  refine exists_congr fun p ↦ ?_
  rw [AlgEquiv.toLinearMap_apply, liftLinearEquiv_apply, map_sub, map_mul, map_mul,
    liftLinearMap_X, liftLinearMap_X, liftLinearMap_X, liftLinearMap_X, LinearEquiv.coe_coe]
  dsimp only [eL, eqv]
  simp

private lemma exists_pairwise_disjoint_projections {σ K : Type*} [Field K]
    (P₁ P₂ P₃ : Submodule K ↥(LinearForms σ K))
    (h12 : P₁ ⊓ P₂ = ⊥) (h13 : P₁ ⊓ P₃ = ⊥) (h23 : P₂ ⊓ P₃ = ⊥) :
    ∃ (π₁ π₂ : ↥(LinearForms σ K) →ₗ[K] ↥(LinearForms σ K))
      (P₁' P₂' P₃' U : Submodule K ↥(LinearForms σ K)),
      (∀ w, π₁ w ∈ P₁) ∧ (∀ w, π₂ w ∈ P₂) ∧
      (∀ w ∈ P₁ ⊔ P₂, π₁ w + π₂ w = w) ∧
      (P₃ ⊓ (P₁ ⊔ P₂)).map π₁ ⊔ P₁' = P₁ ∧ ((P₃ ⊓ (P₁ ⊔ P₂)).map π₁) ⊓ P₁' = ⊥ ∧
      Module.finrank K ↥((P₃ ⊓ (P₁ ⊔ P₂)).map π₁) = Module.finrank K ↥(P₃ ⊓ (P₁ ⊔ P₂)) ∧
      (P₃ ⊓ (P₁ ⊔ P₂)).map π₂ ⊔ P₂' = P₂ ∧ ((P₃ ⊓ (P₁ ⊔ P₂)).map π₂) ⊓ P₂' = ⊥ ∧
      Module.finrank K ↥((P₃ ⊓ (P₁ ⊔ P₂)).map π₂) = Module.finrank K ↥(P₃ ⊓ (P₁ ⊔ P₂)) ∧
      (P₃ ⊓ (P₁ ⊔ P₂)) ⊔ P₃' = P₃ ∧ (P₁ ⊔ P₂) ⊓ P₃' = ⊥ ∧
      IsCompl ((P₁ ⊔ P₂) ⊔ P₃') U := by
  let E : Submodule K ↥(LinearForms σ K) := P₃ ⊓ (P₁ ⊔ P₂)
  obtain ⟨U₁₂, hU₁₂⟩ := Submodule.exists_isCompl (P₁ ⊔ P₂)
  have hCompl₁ : IsCompl P₁ (P₂ ⊔ U₁₂) := by
    refine ⟨disjoint_iff.mpr ?_,
      codisjoint_iff.mpr ((sup_assoc P₁ P₂ U₁₂).symm.trans hU₁₂.sup_eq_top)⟩
    rw [eq_bot_iff]
    intro x ⟨hx₁, hx₂U⟩
    rcases Submodule.mem_sup.mp hx₂U with ⟨p₂, hp₂, u, hu, rfl⟩
    have hu_in : u ∈ (P₁ ⊔ P₂) ⊓ U₁₂ :=
      ⟨by simpa using sub_mem (Submodule.mem_sup_left hx₁) (Submodule.mem_sup_right hp₂), hu⟩
    have hu0 : u ∈ (⊥ : Submodule K ↥(LinearForms σ K)) := hU₁₂.inf_eq_bot ▸ hu_in
    rw [Submodule.mem_bot] at hu0; subst hu0; rw [add_zero] at hx₁ ⊢
    exact h12 ▸ ⟨hx₁, hp₂⟩
  have hCompl₂ : IsCompl P₂ (P₁ ⊔ U₁₂) := by
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · rw [eq_bot_iff]
      intro x ⟨hx₂, hx₁U⟩
      rcases Submodule.mem_sup.mp hx₁U with ⟨p₁, hp₁, u, hu, rfl⟩
      have hu_in : u ∈ (P₁ ⊔ P₂) ⊓ U₁₂ :=
        ⟨by simpa using sub_mem (Submodule.mem_sup_right hx₂) (Submodule.mem_sup_left hp₁), hu⟩
      have hu0 : u ∈ (⊥ : Submodule K ↥(LinearForms σ K)) := hU₁₂.inf_eq_bot ▸ hu_in
      rw [Submodule.mem_bot] at hu0; subst hu0; rw [add_zero] at hx₂ ⊢
      exact h12 ▸ ⟨hp₁, hx₂⟩
    · calc
        P₂ ⊔ (P₁ ⊔ U₁₂) = (P₁ ⊔ P₂) ⊔ U₁₂ := by ac_rfl
        _ = ⊤ := hU₁₂.sup_eq_top
  let π₁ := P₁.projection (P₂ ⊔ U₁₂) hCompl₁
  let π₂ := P₂.projection (P₁ ⊔ U₁₂) hCompl₂
  have hsum₁₂ : ∀ w ∈ P₁ ⊔ P₂, π₁ w + π₂ w = w := by
    intro w hw
    rcases Submodule.mem_sup.mp hw with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    rw [map_add, map_add,
      P₁.projection_apply_of_mem_left hCompl₁ hp₁,
      P₁.projection_apply_of_mem_right hCompl₁ (Submodule.mem_sup_left hp₂),
      P₂.projection_apply_of_mem_right hCompl₂ (Submodule.mem_sup_left hp₁),
      P₂.projection_apply_of_mem_left hCompl₂ hp₂, add_zero, zero_add]
  have hinj₁ : Disjoint E (LinearMap.ker π₁) := by
    rw [disjoint_iff, eq_bot_iff]
    intro w ⟨hwE, hwKer⟩
    change π₁ w = 0 at hwKer
    have hw_eq := (hsum₁₂ w hwE.2).symm
    rw [hwKer, zero_add] at hw_eq
    exact h23 ▸ ⟨hw_eq ▸ P₂.projection_apply_mem hCompl₂ w, hwE.1⟩
  have hinj₂ : Disjoint E (LinearMap.ker π₂) := by
    rw [disjoint_iff, eq_bot_iff]
    intro w ⟨hwE, hwKer⟩
    change π₂ w = 0 at hwKer
    have hw_eq := (hsum₁₂ w hwE.2).symm
    rw [hwKer, add_zero] at hw_eq
    exact h13 ▸ ⟨hw_eq ▸ P₁.projection_apply_mem hCompl₁ w, hwE.1⟩
  let E₁ := E.map π₁
  let E₂ := E.map π₂
  obtain ⟨P₁'_sub, hP₁'_sub⟩ := Submodule.exists_isCompl (E₁.comap P₁.subtype)
  let P₁' := P₁'_sub.map P₁.subtype
  have hE₁P₁'_sup : E₁ ⊔ P₁' = P₁ := by
    refine le_antisymm
      (sup_le (by rintro _ ⟨w, _, rfl⟩; exact P₁.projection_apply_mem hCompl₁ w)
        (Submodule.map_subtype_le P₁ P₁'_sub)) fun x hx₁ ↦ ?_
    have htop : (⟨x, hx₁⟩ : P₁) ∈ (E₁.comap P₁.subtype) ⊔ P₁'_sub := by
      rw [hP₁'_sub.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨u, hu, v, hv, huv⟩
    have hx_eq : x = (u : ↥(LinearForms σ K)) + (v : ↥(LinearForms σ K)) := by
      simpa using (congrArg Subtype.val huv).symm
    rw [hx_eq]; exact Submodule.add_mem_sup hu ⟨v, hv, rfl⟩
  have hE₁P₁'_inf : E₁ ⊓ P₁' = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hxE₁, ⟨y, hy, rfl⟩⟩
    have hy0 : y ∈ (⊥ : Submodule K ↥P₁) := hP₁'_sub.inf_eq_bot ▸ ⟨hxE₁, hy⟩
    rw [Submodule.mem_bot] at hy0; simp [hy0]
  obtain ⟨P₂'_sub, hP₂'_sub⟩ := Submodule.exists_isCompl (E₂.comap P₂.subtype)
  let P₂' := P₂'_sub.map P₂.subtype
  have hE₂P₂'_sup : E₂ ⊔ P₂' = P₂ := by
    refine le_antisymm
      (sup_le (by rintro _ ⟨w, _, rfl⟩; exact P₂.projection_apply_mem hCompl₂ w)
        (Submodule.map_subtype_le P₂ P₂'_sub)) fun x hx₂ ↦ ?_
    have htop : (⟨x, hx₂⟩ : P₂) ∈ (E₂.comap P₂.subtype) ⊔ P₂'_sub := by
      rw [hP₂'_sub.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨u, hu, v, hv, huv⟩
    have hx_eq : x = (u : ↥(LinearForms σ K)) + (v : ↥(LinearForms σ K)) := by
      simpa using (congrArg Subtype.val huv).symm
    rw [hx_eq]; exact Submodule.add_mem_sup hu ⟨v, hv, rfl⟩
  have hE₂P₂'_inf : E₂ ⊓ P₂' = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hxE₂, ⟨y, hy, rfl⟩⟩
    have hy0 : y ∈ (⊥ : Submodule K ↥P₂) := hP₂'_sub.inf_eq_bot ▸ ⟨hxE₂, hy⟩
    rw [Submodule.mem_bot] at hy0; simp [hy0]
  obtain ⟨P₃'_sub, hP₃'_sub⟩ := Submodule.exists_isCompl (E.comap P₃.subtype)
  let P₃' := P₃'_sub.map P₃.subtype
  have hEP₃'_sup : E ⊔ P₃' = P₃ := by
    refine le_antisymm (sup_le inf_le_left (Submodule.map_subtype_le P₃ P₃'_sub)) fun x hx₃ ↦ ?_
    have htop : (⟨x, hx₃⟩ : P₃) ∈ (E.comap P₃.subtype) ⊔ P₃'_sub := by
      rw [hP₃'_sub.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨u, hu, v, hv, huv⟩
    have hx_eq : x = (u : ↥(LinearForms σ K)) + (v : ↥(LinearForms σ K)) := by
      simpa using (congrArg Subtype.val huv).symm
    rw [hx_eq]; exact Submodule.add_mem_sup hu ⟨v, hv, rfl⟩
  have hP₁₂_P₃'_inf : (P₁ ⊔ P₂) ⊓ P₃' = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hx₁₂, ⟨y, hy, rfl⟩⟩
    have hy0 : y ∈ (⊥ : Submodule K ↥P₃) := hP₃'_sub.inf_eq_bot ▸ ⟨⟨y.2, hx₁₂⟩, hy⟩
    rw [Submodule.mem_bot] at hy0; simp [hy0]
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl ((P₁ ⊔ P₂) ⊔ P₃')
  have hdim_E₁ : Module.finrank K E₁ = Module.finrank K E := by
    let f₁ : E →ₗ[K] E₁ :=
      { toFun := fun x ↦ ⟨π₁ x.1, ⟨x.1, x.2, rfl⟩⟩
        map_add' := fun x y ↦ Subtype.ext (map_add π₁ x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul π₁ c x.1) }
    have hf₁_inj : Function.Injective f₁ := by
      intro x y hxy
      have hsub : x.1 - y.1 ∈ E ⊓ LinearMap.ker π₁ :=
        ⟨sub_mem x.2 y.2, by
          change π₁ (x.1 - y.1) = 0
          rw [map_sub, sub_eq_zero]
          exact congrArg (Subtype.val : ↥E₁ → ↥(LinearForms σ K)) hxy⟩
      have h0 : x.1 - y.1 ∈ (⊥ : Submodule K ↥(LinearForms σ K)) := hinj₁.eq_bot ▸ hsub
      rw [Submodule.mem_bot] at h0
      exact Subtype.ext (sub_eq_zero.mp h0)
    have hf₁_surj : Function.Surjective f₁ := fun ⟨_, w, hw, rfl⟩ ↦ ⟨⟨w, hw⟩, rfl⟩
    exact (LinearEquiv.ofBijective f₁ ⟨hf₁_inj, hf₁_surj⟩).symm.finrank_eq
  have hdim_E₂ : Module.finrank K E₂ = Module.finrank K E := by
    let f₂ : E →ₗ[K] E₂ :=
      { toFun := fun x ↦ ⟨π₂ x.1, ⟨x.1, x.2, rfl⟩⟩
        map_add' := fun x y ↦ Subtype.ext (map_add π₂ x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul π₂ c x.1) }
    have hf₂_inj : Function.Injective f₂ := by
      intro x y hxy
      have hsub : x.1 - y.1 ∈ E ⊓ LinearMap.ker π₂ :=
        ⟨sub_mem x.2 y.2, by
          change π₂ (x.1 - y.1) = 0
          rw [map_sub, sub_eq_zero]
          exact congrArg (Subtype.val : ↥E₂ → ↥(LinearForms σ K)) hxy⟩
      have h0 : x.1 - y.1 ∈ (⊥ : Submodule K ↥(LinearForms σ K)) := hinj₂.eq_bot ▸ hsub
      rw [Submodule.mem_bot] at h0
      exact Subtype.ext (sub_eq_zero.mp h0)
    have hf₂_surj : Function.Surjective f₂ := fun ⟨_, w, hw, rfl⟩ ↦ ⟨⟨w, hw⟩, rfl⟩
    exact (LinearEquiv.ofBijective f₂ ⟨hf₂_inj, hf₂_surj⟩).symm.finrank_eq
  exact ⟨π₁, π₂, P₁', P₂', P₃', U,
    fun w ↦ P₁.projection_apply_mem hCompl₁ w,
    fun w ↦ P₂.projection_apply_mem hCompl₂ w,
    hsum₁₂, hE₁P₁'_sup, hE₁P₁'_inf, hdim_E₁, hE₂P₂'_sup, hE₂P₂'_inf, hdim_E₂,
    hEP₃'_sup, hP₁₂_P₃'_inf, hU⟩

/-- General pairwise-disjoint three-subspace quadratic dimension formula: if `P₁, P₂, P₃` have
pairwise trivial intersections and `k = dim_K (P₃ ∩ (P₁ + P₂))`, then
`dim_K ((P₁) ∩ (P₂) ∩ (P₃))_2 = k.choose 2`. -/
lemma finrank_homogeneousPart_two_inf_three_pairwise_disjoint {σ K : Type*} [Field K] [Finite σ]
    (P₁ P₂ P₃ : Submodule K ↥(LinearForms σ K))
    (h12 : P₁ ⊓ P₂ = ⊥) (h13 : P₁ ⊓ P₃ = ⊥) (h23 : P₂ ⊓ P₃ = ⊥) :
    Module.finrank K
      (homogeneousPart (linearIdeal P₁ ⊓ linearIdeal P₂ ⊓ linearIdeal P₃) 2) =
      (Module.finrank K ↥(P₃ ⊓ (P₁ ⊔ P₂))).choose 2 := by
  cases nonempty_fintype σ
  obtain ⟨π₁, π₂, P₁', P₂', P₃', U, hπ₁_mem, hπ₂_mem, hsum₁₂, hE₁P₁'_sup, hE₁P₁'_inf, hdim_E₁,
    hE₂P₂'_sup, hE₂P₂'_inf, hdim_E₂, hEP₃'_sup, hP₁₂_P₃'_inf, hU⟩ :=
    exists_pairwise_disjoint_projections P₁ P₂ P₃ h12 h13 h23
  let E : Submodule K ↥(LinearForms σ K) := P₃ ⊓ (P₁ ⊔ P₂)
  let k := Module.finrank K E
  let bE := Module.finBasis K E
  let m₁ := Module.finrank K P₁'
  let m₂ := Module.finrank K P₂'
  let m₃ := Module.finrank K P₃'
  let m₄ := Module.finrank K U
  let τ := ((Fin k ⊕ Fin m₁) ⊕ (Fin k ⊕ Fin m₂)) ⊕ (Fin m₃ ⊕ Fin m₄)
  let b₁' := Module.finBasis K P₁'
  let b₂' := Module.finBasis K P₂'
  let b₃' := Module.finBasis K P₃'
  let bU := Module.finBasis K U
  let v : τ → ↥(LinearForms σ K) := fun t ↦
    match t with
    | Sum.inl (Sum.inl (Sum.inl i)) => π₁ (bE i : ↥(LinearForms σ K))
    | Sum.inl (Sum.inl (Sum.inr a)) => (b₁' a : ↥(LinearForms σ K))
    | Sum.inl (Sum.inr (Sum.inl j)) => π₂ (bE j : ↥(LinearForms σ K))
    | Sum.inl (Sum.inr (Sum.inr b)) => (b₂' b : ↥(LinearForms σ K))
    | Sum.inr (Sum.inl c) => (b₃' c : ↥(LinearForms σ K))
    | Sum.inr (Sum.inr d) => (bU d : ↥(LinearForms σ K))
  have hE₁_span : E.map π₁ ≤ Submodule.span K
      (Set.range fun i : Fin k ↦ π₁ (bE i : ↥(LinearForms σ K))) := by
    rintro _ ⟨w, hwE, rfl⟩
    have hw_b : (⟨w, hwE⟩ : E) ∈ Submodule.span K (Set.range bE) := by rw [bE.span_eq]; trivial
    have hw_map : π₁ w ∈ (Submodule.span K (Set.range bE)).map (π₁.comp E.subtype) :=
      ⟨⟨w, hwE⟩, hw_b, rfl⟩
    rwa [Submodule.map_span, ← Set.range_comp] at hw_map
  have hE₂_span : E.map π₂ ≤ Submodule.span K
      (Set.range fun j : Fin k ↦ π₂ (bE j : ↥(LinearForms σ K))) := by
    rintro _ ⟨w, hwE, rfl⟩
    have hw_b : (⟨w, hwE⟩ : E) ∈ Submodule.span K (Set.range bE) := by rw [bE.span_eq]; trivial
    have hw_map : π₂ w ∈ (Submodule.span K (Set.range bE)).map (π₂.comp E.subtype) :=
      ⟨⟨w, hwE⟩, hw_b, rfl⟩
    rwa [Submodule.map_span, ← Set.range_comp] at hw_map
  have hspan_v : (⊤ : Submodule K ↥(LinearForms σ K)) ≤ Submodule.span K (Set.range v) := by
    have h12_sup : P₁ ⊔ P₂ = (E.map π₁ ⊔ P₁') ⊔ (E.map π₂ ⊔ P₂') := by
      dsimp only [E]
      exact congrArg₂ (· ⊔ ·) hE₁P₁'_sup.symm hE₂P₂'_sup.symm
    rw [← hU.sup_eq_top, h12_sup]
    refine sup_le (sup_le (sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)) ?_) ?_
    · exact hE₁_span.trans
        (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl (Sum.inl (Sum.inl i)), rfl⟩))
    · intro x hx
      have hx' : x ∈ (Submodule.span K (Set.range b₁')).map P₁'.subtype := by
        rw [b₁'.span_eq]; exact ⟨⟨x, hx⟩, trivial, rfl⟩
      rw [Submodule.map_span, ← Set.range_comp] at hx'
      exact Submodule.span_mono
        (by rintro _ ⟨a, rfl⟩; exact ⟨Sum.inl (Sum.inl (Sum.inr a)), rfl⟩) hx'
    · exact hE₂_span.trans
        (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨Sum.inl (Sum.inr (Sum.inl j)), rfl⟩))
    · intro x hx
      have hx' : x ∈ (Submodule.span K (Set.range b₂')).map P₂'.subtype := by
        rw [b₂'.span_eq]; exact ⟨⟨x, hx⟩, trivial, rfl⟩
      rw [Submodule.map_span, ← Set.range_comp] at hx'
      exact Submodule.span_mono
        (by rintro _ ⟨b, rfl⟩; exact ⟨Sum.inl (Sum.inr (Sum.inr b)), rfl⟩) hx'
    · intro x hx
      have hx' : x ∈ (Submodule.span K (Set.range b₃')).map P₃'.subtype := by
        rw [b₃'.span_eq]; exact ⟨⟨x, hx⟩, trivial, rfl⟩
      rw [Submodule.map_span, ← Set.range_comp] at hx'
      exact Submodule.span_mono (by rintro _ ⟨c, rfl⟩; exact ⟨Sum.inr (Sum.inl c), rfl⟩) hx'
    · intro x hx
      have hx' : x ∈ (Submodule.span K (Set.range bU)).map U.subtype := by
        rw [bU.span_eq]; exact ⟨⟨x, hx⟩, trivial, rfl⟩
      rw [Submodule.map_span, ← Set.range_comp] at hx'
      exact Submodule.span_mono (by rintro _ ⟨d, rfl⟩; exact ⟨Sum.inr (Sum.inr d), rfl⟩) hx'
  have hcard_τ : Fintype.card τ = Module.finrank K ↥(LinearForms σ K) := by
    have hdU := Submodule.finrank_sup_add_finrank_inf_eq ((P₁ ⊔ P₂) ⊔ P₃') U
    rw [hU.sup_eq_top, hU.inf_eq_bot, finrank_bot, add_zero, finrank_top] at hdU
    have hd₃ := Submodule.finrank_sup_add_finrank_inf_eq (P₁ ⊔ P₂) P₃'
    rw [hP₁₂_P₃'_inf, finrank_bot, add_zero] at hd₃
    have hd₁₂ := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₂
    rw [h12, finrank_bot, add_zero] at hd₁₂
    have hd₁ := Submodule.finrank_sup_add_finrank_inf_eq (E.map π₁) P₁'
    rw [hE₁P₁'_sup, hE₁P₁'_inf, finrank_bot, add_zero, hdim_E₁] at hd₁
    have hd₂ := Submodule.finrank_sup_add_finrank_inf_eq (E.map π₂) P₂'
    rw [hE₂P₂'_sup, hE₂P₂'_inf, finrank_bot, add_zero, hdim_E₂] at hd₂
    dsimp only [τ, E, k, m₁, m₂, m₃, m₄] at *
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  let eqSum : τ ≃ (((Fin k ⊕ Fin m₁) ⊕ (Fin k ⊕ Fin m₂)) ⊕ Fin (m₃ + m₄)) :=
    (Equiv.refl _).sumCongr finSumFinEquiv
  let v' : (((Fin k ⊕ Fin m₁) ⊕ (Fin k ⊕ Fin m₂)) ⊕ Fin (m₃ + m₄)) → ↥(LinearForms σ K) :=
    v ∘ eqSum.symm
  have hspan_v' : (⊤ : Submodule K ↥(LinearForms σ K)) ≤ Submodule.span K (Set.range v') := by
    have hrng : Set.range v' = Set.range v := by ext x; simp [v', eqSum.symm.surjective.exists]
    rwa [hrng]
  have hcard_v' :
      Fintype.card (((Fin k ⊕ Fin m₁) ⊕ (Fin k ⊕ Fin m₂)) ⊕ Fin (m₃ + m₄)) =
        Module.finrank K ↥(LinearForms σ K) := by
    rw [← Fintype.card_congr eqSum, hcard_τ]
  let e := coordBasisEquiv v' hspan_v' hcard_v'
  have hv'_inl : ∀ s : (Fin k ⊕ Fin m₁) ⊕ (Fin k ⊕ Fin m₂),
      v' (Sum.inl s) = v (Sum.inl s) := fun _ ↦ rfl
  have hmap₁ : (coordSubspace K (Set.range (Sum.inl ∘ Sum.inl))).map e.toLinearMap = P₁ := by
    rw [coordSubspace_def, Submodule.map_span, ← Set.image_comp]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      rw [Function.comp_apply, LinearEquiv.coe_coe]
      dsimp only [e, Function.comp_apply]
      rw [coordBasisEquiv_varLinearForm, hv'_inl]
      cases u with
      | inl i => exact hπ₁_mem _
      | inr a => exact hE₁P₁'_sup ▸ Submodule.mem_sup_right (b₁' a).2
    · rw [← hE₁P₁'_sup]
      refine sup_le ?_ ?_
      · refine hE₁_span.trans (Submodule.span_mono ?_)
        rintro _ ⟨i, rfl⟩
        exact ⟨Sum.inl (Sum.inl (Sum.inl i)), ⟨Sum.inl i, rfl⟩, by
          simp only [Function.comp_apply, LinearEquiv.coe_coe, e, coordBasisEquiv_varLinearForm,
            hv'_inl, v]⟩
      · intro x hx
        have hx' : x ∈ (Submodule.span K (Set.range b₁')).map P₁'.subtype := by
          rw [b₁'.span_eq]; exact ⟨⟨x, hx⟩, trivial, rfl⟩
        rw [Submodule.map_span, ← Set.range_comp] at hx'
        refine Submodule.span_mono ?_ hx'
        rintro _ ⟨a, rfl⟩
        exact ⟨Sum.inl (Sum.inl (Sum.inr a)), ⟨Sum.inr a, rfl⟩, by
          simp only [Function.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply, e,
            coordBasisEquiv_varLinearForm, hv'_inl, v]⟩
  have hmap₂ : (coordSubspace K (Set.range (Sum.inl ∘ Sum.inr))).map e.toLinearMap = P₂ := by
    rw [coordSubspace_def, Submodule.map_span, ← Set.image_comp]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      rw [Function.comp_apply, LinearEquiv.coe_coe]
      dsimp only [e, Function.comp_apply]
      rw [coordBasisEquiv_varLinearForm, hv'_inl]
      cases u with
      | inl j => exact hπ₂_mem _
      | inr b => exact hE₂P₂'_sup ▸ Submodule.mem_sup_right (b₂' b).2
    · rw [← hE₂P₂'_sup]
      refine sup_le ?_ ?_
      · refine hE₂_span.trans (Submodule.span_mono ?_)
        rintro _ ⟨j, rfl⟩
        exact ⟨Sum.inl (Sum.inr (Sum.inl j)), ⟨Sum.inl j, rfl⟩, by
          simp only [Function.comp_apply, LinearEquiv.coe_coe, e, coordBasisEquiv_varLinearForm,
            hv'_inl, v]⟩
      · intro x hx
        have hx' : x ∈ (Submodule.span K (Set.range b₂')).map P₂'.subtype := by
          rw [b₂'.span_eq]; exact ⟨⟨x, hx⟩, trivial, rfl⟩
        rw [Submodule.map_span, ← Set.range_comp] at hx'
        refine Submodule.span_mono ?_ hx'
        rintro _ ⟨b, rfl⟩
        exact ⟨Sum.inl (Sum.inr (Sum.inr b)), ⟨Sum.inr b, rfl⟩, by
          simp only [Function.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply, e,
            coordBasisEquiv_varLinearForm, hv'_inl, v]⟩
  let P₃_coord := P₃.comap e.toLinearMap
  have hmap₃ : P₃_coord.map e.toLinearMap = P₃ :=
    Submodule.map_comap_eq_of_surjective e.surjective P₃
  have hP₃_lo :
      Submodule.span K
        (Set.range fun i : Fin k ↦
          varLinearForm K (Sum.inl (Sum.inl (Sum.inl i))) +
            varLinearForm K (Sum.inl (Sum.inr (Sum.inl i)))) ≤ P₃_coord := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, map_add, LinearEquiv.coe_coe]
    dsimp only [e]
    rw [coordBasisEquiv_varLinearForm, coordBasisEquiv_varLinearForm]
    change π₁ (bE i : ↥(LinearForms σ K)) + π₂ (bE i : ↥(LinearForms σ K)) ∈ P₃
    rw [hsum₁₂ (bE i : ↥(LinearForms σ K)) (bE i).2.2]
    exact (bE i).2.1
  have hP₃_hi :
      P₃_coord ≤
        Submodule.span K
          (Set.range fun i : Fin k ↦
            varLinearForm K (Sum.inl (Sum.inl (Sum.inl i))) +
              varLinearForm K (Sum.inl (Sum.inr (Sum.inl i)))) ⊔
          coordSubspace K (Set.range Sum.inr) := by
    intro y hy
    rw [Submodule.mem_comap, ← hEP₃'_sup] at hy
    rcases Submodule.mem_sup.mp hy with ⟨w, hwE, z, hz₃', hwz⟩
    have hw_b : (⟨w, hwE⟩ : E) ∈ Submodule.span K (Set.range bE) := by rw [bE.span_eq]; trivial
    have hz_b : (⟨z, hz₃'⟩ : P₃') ∈ Submodule.span K (Set.range b₃') := by
      rw [b₃'.span_eq]; trivial
    let subL := Submodule.span K
      (Set.range fun i : Fin k ↦
        varLinearForm K (Sum.inl (Sum.inl (Sum.inl i)) :
            (((Fin k ⊕ Fin m₁) ⊕ (Fin k ⊕ Fin m₂)) ⊕ Fin (m₃ + m₄))) +
          varLinearForm K (Sum.inl (Sum.inr (Sum.inl i))))
    have hw_im : e.symm w ∈ subL := by
      have hw_m : w ∈ (Submodule.span K (Set.range bE)).map E.subtype := ⟨⟨w, hwE⟩, hw_b, rfl⟩
      rw [Submodule.map_span, ← Set.range_comp] at hw_m
      have hw_s :
          e.symm w ∈ (Submodule.span K (Set.range (E.subtype ∘ bE))).map e.symm.toLinearMap :=
        ⟨w, hw_m, rfl⟩
      rw [Submodule.map_span, ← Set.range_comp] at hw_s
      refine Submodule.span_mono ?_ hw_s
      rintro _ ⟨i, rfl⟩
      refine ⟨i, e.injective ?_⟩
      rw [map_add]
      dsimp only [e]
      rw [coordBasisEquiv_varLinearForm, coordBasisEquiv_varLinearForm]
      simp only [Function.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, v',
        eqSum, v]
      exact hsum₁₂ (bE i : ↥(LinearForms σ K)) (bE i).2.2
    have hz_im : e.symm z ∈ coordSubspace K (Set.range Sum.inr) := by
      have hz_m : z ∈ (Submodule.span K (Set.range b₃')).map P₃'.subtype := ⟨⟨z, hz₃'⟩, hz_b, rfl⟩
      rw [Submodule.map_span, ← Set.range_comp] at hz_m
      have hz_s :
          e.symm z ∈ (Submodule.span K (Set.range (P₃'.subtype ∘ b₃'))).map e.symm.toLinearMap :=
        ⟨z, hz_m, rfl⟩
      rw [Submodule.map_span, ← Set.range_comp] at hz_s
      rw [coordSubspace_def]
      refine Submodule.span_mono ?_ hz_s
      rintro _ ⟨c, rfl⟩
      refine ⟨Sum.inr (finSumFinEquiv (Sum.inl c)), ⟨_, rfl⟩, e.injective ?_⟩
      simp only [Function.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]
      dsimp only [e]
      rw [coordBasisEquiv_varLinearForm]
      change v (eqSum.symm (Sum.inr (finSumFinEquiv (Sum.inl c)))) = (b₃' c : ↥(LinearForms σ K))
      dsimp only [eqSum]
      rw [Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr, Equiv.symm_apply_apply]
    have hy_eq : y = e.symm w + e.symm z :=
      e.injective (by rw [map_add, e.apply_symm_apply, e.apply_symm_apply, hwz]; rfl)
    rw [hy_eq]
    exact Submodule.add_mem_sup hw_im hz_im
  let fam : Fin 3 →
      Submodule K ↥(LinearForms (((Fin k ⊕ Fin m₁) ⊕ (Fin k ⊕ Fin m₂)) ⊕ Fin (m₃ + m₄)) K) :=
    ![coordSubspace K (Set.range (Sum.inl ∘ Sum.inl)),
      coordSubspace K (Set.range (Sum.inl ∘ Sum.inr)), P₃_coord]
  have hiInf_map :
      Ideal.map (liftLinearEquiv e).toRingHom (⨅ t : Fin 3, linearIdeal (fam t)) =
        linearIdeal P₁ ⊓ linearIdeal P₂ ⊓ linearIdeal P₃ := by
    rw [map_liftLinearEquiv_iInf_linearIdeal]
    ext g
    simp only [Ideal.mem_iInf, Ideal.mem_inf]
    refine ⟨fun h ↦ ⟨⟨?_, ?_⟩, ?_⟩, fun ⟨⟨h0, h1⟩, h2⟩ i ↦ ?_⟩
    · simpa [fam, hmap₁] using h 0
    · simpa [fam, hmap₂] using h 1
    · simpa [fam, hmap₃] using h 2
    · fin_cases i
      · simpa [fam, hmap₁] using h0
      · simpa [fam, hmap₂] using h1
      · simpa [fam, hmap₃] using h2
  have hiInf_coord :
      (⨅ t : Fin 3, linearIdeal (fam t)) =
        linearIdeal (coordSubspace K (Set.range (Sum.inl ∘ Sum.inl))) ⊓
          linearIdeal (coordSubspace K (Set.range (Sum.inl ∘ Sum.inr))) ⊓
          linearIdeal P₃_coord := by
    ext g
    simp only [Ideal.mem_iInf, Ideal.mem_inf]
    exact ⟨fun h ↦ ⟨⟨h 0, h 1⟩, h 2⟩, fun ⟨⟨h0, h1⟩, h2⟩ i ↦ by fin_cases i <;> assumption⟩
  rw [← hiInf_map, finrank_homogeneousPart_map_liftLinearEquiv, hiInf_coord,
    quadraticPart_inf_three_extended_coord k m₁ m₂ (m₃ + m₄) P₃_coord hP₃_lo hP₃_hi,
    finrank_span_eq_card (linearIndependent_minors k m₁ m₂ (m₃ + m₄)), card_lt_pairs]

/-- If `P₁, P₂, P₃` are `r`-dimensional subspaces of homogeneous linear forms with pairwise
trivial intersections and `k = dim_K (P₃ ∩ (P₁ + P₂))`, then the quadratic homogeneous part of
`(P₁) ∩ (P₂) ∩ (P₃)` has dimension `k.choose 2`. -/
theorem finrank_homogeneousPart_two_inf_three_disjoint {σ K : Type*} [Field K] [Finite σ]
    (P₁ P₂ P₃ : Submodule K ↥(LinearForms σ K)) (r : ℕ)
    (_h₁ : Module.finrank K P₁ = r) (_h₂ : Module.finrank K P₂ = r)
    (_h₃ : Module.finrank K P₃ = r)
    (h12 : P₁ ⊓ P₂ = ⊥) (h13 : P₁ ⊓ P₃ = ⊥) (h23 : P₂ ⊓ P₃ = ⊥) :
    Module.finrank K
      (homogeneousPart (linearIdeal P₁ ⊓ linearIdeal P₂ ⊓ linearIdeal P₃) 2) =
      (Module.finrank K ↥(P₃ ⊓ (P₁ ⊔ P₂))).choose 2 :=
  finrank_homogeneousPart_two_inf_three_pairwise_disjoint P₁ P₂ P₃ h12 h13 h23

end

end Papers.arxiv_2206_09121
