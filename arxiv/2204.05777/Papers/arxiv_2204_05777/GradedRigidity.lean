module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Bitsch and Alexandru Constantinescu,
   "The first Cotangent Cohomology Module for Matroids", arXiv:2204.05777 (v1),
   https://arxiv.org/abs/2204.05777. Original paper copyright (c) 2022 William Bitsch and
   Alexandru Constantinescu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2204_05777.CotangentCohomologyCorollaries

/-!
# Graded Characterization of Algebraic Rigidity

Formalizes the graded characterization of algebraic rigidity (`T^1(Δ) = 0 ↔ ∀ c, T^1_c(Δ) = 0`)
and proves algebraic rigidity of the basic complexes `⊥`, `⊤`, `U_ι^0`, and `U_ι^{#ι}` used in
Section 5 of `arXiv:2204.05777v1` (`BC_T1forMatroids.tex`).

## Main results

- `isAlgebraicallyRigid_iff_forall_graded`: for `[Finite ι]`, `Δ` is algebraically rigid over `K`
  iff every multigraded component `T^1_c(Δ)` vanishes (`Subsingleton (gradedFirstCotangent K Δ c)`).
- `isAlgebraicallyRigid_bot`, `isAlgebraicallyRigid_top`,
  `isAlgebraicallyRigid_uniformComplex_zero`, `isAlgebraicallyRigid_uniformComplex_top`:
  algebraic rigidity of `⊥`, `⊤`, `U_ι^0`, and `U_ι^{#ι}`.
-/

public section

open MvPolynomial

namespace Papers.arxiv_2204_05777

/-! ### 1. Graded characterization of algebraic rigidity -/

section GradedRigidity

universe u

variable {ι : Type u} (K : Type u) [Field K] (Δ : LowerSet (Finset ι))

/-- The `c`-graded component `D_c` of a `K`-derivation `D : Der_K(S, S)`, obtained by restricting
`D (X v)` to monomials of multidegree `e_v + c`. -/
@[nolint defsWithUnderscore]
noncomputable def derivationGradedProj (c : ι → ℤ)
    (D : Derivation K (MvPolynomial ι K) (MvPolynomial ι K)) :
    Derivation K (MvPolynomial ι K) (MvPolynomial ι K) := by
  classical
  exact MvPolynomial.mkDerivation K fun v ↦
    ∑ n ∈ (D (X v)).support with
      (fun i ↦ (n i : ℤ)) = (fun i ↦ ((Finsupp.single v 1) i : ℤ) + c i),
      monomial n ((D (X v)).coeff n)

lemma derivationGradedProj_mem (c : ι → ℤ)
    (D : Derivation K (MvPolynomial ι K) (MvPolynomial ι K)) :
    derivationGradedProj K c D ∈ gradedDerivationSubmodule K c := by
  classical
  intro m n hn
  dsimp only [derivationGradedProj] at hn
  rw [mkDerivation_monomial, Finsupp.sum, one_smul, MvPolynomial.coeff_sum] at hn
  obtain ⟨i, hi_supp, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hmi : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi_supp)
  rw [smul_eq_mul, Finset.mul_sum, MvPolynomial.coeff_sum] at hi_ne
  obtain ⟨d, hd_filt, hd_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi_ne
  rw [Finset.mem_filter] at hd_filt
  rw [monomial_mul_monomial, coeff_monomial] at hd_ne
  split_ifs at hd_ne with heq
  · subst heq
    ext j
    have hdj := congrFun hd_filt.2 j
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at hdj ⊢
    by_cases hij : i = j
    · subst hij; simp at hdj ⊢; omega
    · simp [hij] at hdj ⊢; omega
  · exact absurd rfl hd_ne

lemma coeff_derivationGradedProj_monomial_of_deg (c : ι → ℤ)
    (D : Derivation K (MvPolynomial ι K) (MvPolynomial ι K)) {m n : ι →₀ ℕ}
    (hdeg : (fun j ↦ (n j : ℤ)) = (fun j ↦ (m j : ℤ) + c j)) :
    (derivationGradedProj K c D (monomial m 1)).coeff n = (D (monomial m 1)).coeff n := by
  classical
  have hD_eq : MvPolynomial.mkDerivation K (fun v ↦ D (X v)) = D :=
    derivation_ext fun v ↦ mkDerivation_X K (fun w ↦ D (X w)) v
  conv_rhs => rw [← hD_eq]
  dsimp only [derivationGradedProj]
  rw [mkDerivation_monomial, mkDerivation_monomial, Finsupp.sum, Finsupp.sum,
    one_smul, one_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hmi : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  rw [smul_eq_mul, smul_eq_mul]
  by_cases hle : m - Finsupp.single i 1 ≤ n
  · set d := n - (m - Finsupp.single i 1)
    have hnd : m - Finsupp.single i 1 + d = n := add_tsub_cancel_of_le hle
    have hd_deg : (fun j ↦ (d j : ℤ)) = (fun j ↦ ((Finsupp.single i 1) j : ℤ) + c j) := by
      ext j
      have hnj := congrFun hdeg j
      have hlej : (m - Finsupp.single i 1 : ι →₀ ℕ) j ≤ n j := hle j
      change ((n - (m - Finsupp.single i 1) : ι →₀ ℕ) j : ℤ) = ((Finsupp.single i 1) j : ℤ) + c j
      simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hlej ⊢
      by_cases hij : i = j
      · subst hij; simp at hnj hlej ⊢; omega
      · simp [hij] at hnj hlej ⊢; omega
    have hcoeff_single : ∀ p : MvPolynomial ι K,
        (monomial (m - Finsupp.single i 1) (m i : K) * p).coeff n = (m i : K) * p.coeff d := by
      intro p; rw [← hnd, coeff_monomial_mul]
    rw [hcoeff_single, hcoeff_single]
    congr 1
    rw [MvPolynomial.coeff_sum]
    by_cases hsupp : d ∈ (D (X i)).support
    · rw [Finset.sum_eq_single d]
      · rw [coeff_monomial, ite_eq_left rfl]
      · intro b _ hbd; rw [coeff_monomial, ite_eq_right hbd]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hsupp, hd_deg⟩) hnot
    · have hc0 : (D (X i)).coeff d = 0 := MvPolynomial.notMem_support_iff.mp hsupp
      rw [hc0, Finset.sum_eq_zero]
      intro b hb; rw [Finset.mem_filter] at hb; rw [coeff_monomial, ite_eq_right]
      rintro rfl; exact hsupp hb.1
  · have hzero : ∀ p : MvPolynomial ι K,
        (monomial (m - Finsupp.single i 1) (m i : K) * p).coeff n = 0 := by
      intro p
      rw [← mul_one (m i : K), ← C_mul_monomial, mul_assoc, coeff_C_mul, mul_eq_zero]
      right
      rw [p.as_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [← mul_one (p.coeff b), ← C_mul_monomial, ← mul_assoc,
        mul_comm (monomial (m - Finsupp.single i 1) 1) (C (p.coeff b)),
        mul_assoc, coeff_C_mul, monomial_mul_monomial, one_mul, coeff_monomial,
        ite_eq_right (fun (heq : (m - Finsupp.single i 1) + b = n) ↦ hle (heq ▸ le_self_add)),
        mul_zero]
    rw [hzero, hzero]

/-- Monomial action extracting the `c`-homogeneous component of `φ : I_Δ →_S K[Δ]`
at `X^m ∈ I_Δ`. -/
@[nolint defsWithUnderscore]
noncomputable def idealHomMonomialProj [Finite ι] (c : ι → ℤ)
    (φ : (stanleyReisnerIdeal K Δ.toSetLowerSet) →ₗ[MvPolynomial ι K]
      StanleyReisnerRing K Δ.toSetLowerSet)
    (m : ι →₀ ℕ) (hm : monomial m 1 ∈ stanleyReisnerIdeal K Δ.toSetLowerSet) :
    StanleyReisnerRing K Δ.toSetLowerSet := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  exact if hnonneg : ∀ i, 0 ≤ (m i : ℤ) + c i then
    let n : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ ((m i : ℤ) + c i).toNat
    let f := (stanleyReisnerLinearEquiv K Δ.toSetLowerSet (φ ⟨monomial m 1, hm⟩) :
      MvPolynomial ι K)
    stanleyReisnerMk K Δ.toSetLowerSet (monomial n (f.coeff n))
  else 0

private lemma idealHomMonomialProj_monomial_mul [Finite ι] (c : ι → ℤ)
    (φ : (stanleyReisnerIdeal K Δ.toSetLowerSet) →ₗ[MvPolynomial ι K]
      StanleyReisnerRing K Δ.toSetLowerSet)
    (d m : ι →₀ ℕ) (hm : monomial m 1 ∈ stanleyReisnerIdeal K Δ.toSetLowerSet)
    (hdm : monomial (d + m) 1 ∈ stanleyReisnerIdeal K Δ.toSetLowerSet) :
    idealHomMonomialProj K Δ c φ (d + m) hdm =
      monomial d (1 : K) • idealHomMonomialProj K Δ c φ m hm := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hφ_smul : φ ⟨monomial (d + m) 1, hdm⟩ =
      monomial d (1 : K) • φ ⟨monomial m 1, hm⟩ := by
    have hgen : (⟨monomial (d + m) 1, hdm⟩ : stanleyReisnerIdeal K Δ.toSetLowerSet) =
        monomial d (1 : K) • ⟨monomial m 1, hm⟩ := by
      apply Subtype.ext
      change monomial (d + m) (1 : K) = monomial d 1 * monomial m 1
      rw [monomial_mul_monomial, mul_one]
    rw [hgen, φ.map_smul]
  have hf_rel :
      (stanleyReisnerLinearEquiv K Δ.toSetLowerSet (φ ⟨monomial (d + m) 1, hdm⟩) :
        MvPolynomial ι K) =
      faceTruncate K Δ.toSetLowerSet
        (monomial d (1 : K) *
          (stanleyReisnerLinearEquiv K Δ.toSetLowerSet (φ ⟨monomial m 1, hm⟩) :
            MvPolynomial ι K)) := by
    have hsymm :
        (stanleyReisnerLinearEquiv K Δ.toSetLowerSet).symm
          ⟨(stanleyReisnerLinearEquiv K Δ.toSetLowerSet (φ ⟨monomial m 1, hm⟩) :
              MvPolynomial ι K),
            (stanleyReisnerLinearEquiv K Δ.toSetLowerSet (φ ⟨monomial m 1, hm⟩)).2⟩ =
        φ ⟨monomial m 1, hm⟩ := by simp
    rw [hφ_smul]
    conv_lhs => rw [← hsymm, stanleyReisnerLinearEquiv_symm_apply,
      Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      stanleyReisnerMk_def, Ideal.Quotient.mkₐ_eq_mk K,
      ← (Ideal.Quotient.mk (stanleyReisnerIdeal K Δ.toSetLowerSet)).map_mul,
      ← Ideal.Quotient.mkₐ_eq_mk K, ← stanleyReisnerMk_def,
      coe_stanleyReisnerLinearEquiv_mk]
  dsimp only [idealHomMonomialProj]
  by_cases h1 : ∀ i, 0 ≤ ((d + m) i : ℤ) + c i
  · rw [dite_eq_left h1]
    set n' : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ (((d + m) i : ℤ) + c i).toNat
    by_cases h2 : ∀ i, 0 ≤ (m i : ℤ) + c i
    · rw [dite_eq_left h2]
      set n : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ ((m i : ℤ) + c i).toNat
      have hn'_eq : n' = d + n := by
        ext i
        have hi1 : 0 ≤ (d i : ℤ) + (m i : ℤ) + c i := by
          have := h1 i; simp only [Finsupp.add_apply, Nat.cast_add] at this; omega
        have hi2 : 0 ≤ (m i : ℤ) + c i := h2 i
        change (((d + m) i : ℤ) + c i).toNat = d i + ((m i : ℤ) + c i).toNat
        simp only [Finsupp.add_apply, Nat.cast_add]
        omega
      have hcoeff_eq :
          (stanleyReisnerLinearEquiv K Δ.toSetLowerSet (φ ⟨monomial (d + m) 1, hdm⟩) :
            MvPolynomial ι K).coeff n' =
          if (n'.support : Set ι) ∈ Δ.toSetLowerSet then
            (stanleyReisnerLinearEquiv K Δ.toSetLowerSet (φ ⟨monomial m 1, hm⟩) :
              MvPolynomial ι K).coeff n
          else 0 := by
        rw [hf_rel, coeff_faceTruncate]
        split_ifs with hsupp
        · rw [hn'_eq, coeff_monomial_mul, one_mul]
        · rfl
      by_cases hsupp : (n'.support : Set ι) ∈ Δ.toSetLowerSet
      · rw [hcoeff_eq, ite_eq_left hsupp, hn'_eq,
          Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
          ← Ideal.Quotient.mkₐ_eq_mk K, ← stanleyReisnerMk_def, ← map_mul,
          monomial_mul_monomial, one_mul]
      · rw [hcoeff_eq, ite_eq_right hsupp, monomial_zero, map_zero,
          Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
          ← Ideal.Quotient.mkₐ_eq_mk K, ← stanleyReisnerMk_def, ← map_mul,
          monomial_mul_monomial, one_mul, ← hn'_eq]
        symm
        rw [stanleyReisnerMk_eq_zero_iff, mem_stanleyReisnerIdeal_iff]
        intro k hk
        rw [support_monomial] at hk
        split_ifs at hk with hc0
        · simp at hk
        · rw [Finset.mem_singleton] at hk; subst hk; exact hsupp
    · rw [dite_eq_right h2, smul_zero]
      have hnot_le : ¬ (d ≤ n') := by
        intro hle
        apply h2
        intro i
        have hlei : d i ≤ (((d + m) i : ℤ) + c i).toNat := hle i
        have hi1 : 0 ≤ (d i : ℤ) + (m i : ℤ) + c i := by
          have := h1 i; simp only [Finsupp.add_apply, Nat.cast_add] at this; omega
        simp only [Finsupp.add_apply, Nat.cast_add] at hlei
        omega
      have hcoeff0 :
          (stanleyReisnerLinearEquiv K Δ.toSetLowerSet (φ ⟨monomial (d + m) 1, hdm⟩) :
            MvPolynomial ι K).coeff n' = 0 := by
        rw [hf_rel, coeff_faceTruncate]
        split_ifs with hsupp
        · set g := (stanleyReisnerLinearEquiv K Δ.toSetLowerSet (φ ⟨monomial m 1, hm⟩) :
            MvPolynomial ι K)
          rw [← mul_one (1 : K), ← C_mul_monomial, mul_assoc, coeff_C_mul, one_mul,
            g.as_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          rw [← mul_one (g.coeff b), ← C_mul_monomial, ← mul_assoc,
            mul_comm (monomial d 1) (C (g.coeff b)),
            mul_assoc, coeff_C_mul, monomial_mul_monomial, one_mul, coeff_monomial,
            ite_eq_right (fun (heq : d + b = n') ↦ hnot_le (heq ▸ le_self_add)), mul_zero]
        · rfl
      rw [hcoeff0, monomial_zero, map_zero]
  · rw [dite_eq_right h1]
    have h2 : ¬ ∀ i, 0 ≤ (m i : ℤ) + c i := by
      intro h2; apply h1; intro i
      have hi2 := h2 i; simp only [Finsupp.add_apply, Nat.cast_add]; omega
    rw [dite_eq_right h2, smul_zero]

private lemma sum_idealHomMonomialProj_subset [Finite ι] (c : ι → ℤ)
    (φ : (stanleyReisnerIdeal K Δ.toSetLowerSet) →ₗ[MvPolynomial ι K]
      StanleyReisnerRing K Δ.toSetLowerSet)
    [DecidablePred fun m : ι →₀ ℕ ↦ monomial m (1 : K) ∈ stanleyReisnerIdeal K Δ.toSetLowerSet]
    {u : MvPolynomial ι K} {S : Finset (ι →₀ ℕ)} (hu : u.support ⊆ S) :
    (∑ m ∈ u.support,
      if hm : monomial m (1 : K) ∈ stanleyReisnerIdeal K Δ.toSetLowerSet then
        u.coeff m • idealHomMonomialProj K Δ c φ m hm
      else 0) =
    ∑ m ∈ S,
      if hm : monomial m (1 : K) ∈ stanleyReisnerIdeal K Δ.toSetLowerSet then
        u.coeff m • idealHomMonomialProj K Δ c φ m hm
      else 0 := by
  refine Finset.sum_subset hu fun m _ hmu ↦ ?_
  have hc0 : u.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hmu
  split_ifs <;> simp [hc0]

/-- The `c`-graded component `φ_c ∈ Hom_S(I_Δ, K[Δ])_c` of any `S`-linear map
`φ : I_Δ →_S K[Δ]`. -/
@[nolint defsWithUnderscore]
noncomputable def idealHomGradedProj [Finite ι] (c : ι → ℤ)
    (φ : (stanleyReisnerIdeal K Δ.toSetLowerSet) →ₗ[MvPolynomial ι K]
      StanleyReisnerRing K Δ.toSetLowerSet) :
    gradedIdealHomSubmodule K Δ c where
  val :=
    { toFun := fun x ↦
        let _ := Classical.decPred
          fun m : ι →₀ ℕ ↦ monomial m (1 : K) ∈ stanleyReisnerIdeal K Δ.toSetLowerSet
        ∑ m ∈ x.1.support,
          if hm : monomial m (1 : K) ∈ stanleyReisnerIdeal K Δ.toSetLowerSet then
            x.1.coeff m • idealHomMonomialProj K Δ c φ m hm
          else 0
      map_add' := fun x y ↦ by
        classical
        let S := (x + y).1.support ∪ x.1.support ∪ y.1.support
        change (∑ m ∈ (x + y).1.support, _) = (∑ m ∈ x.1.support, _) + (∑ m ∈ y.1.support, _)
        rw [sum_idealHomMonomialProj_subset K Δ c φ
            (Finset.subset_union_left.trans Finset.subset_union_left),
          sum_idealHomMonomialProj_subset K Δ c φ
            (Finset.subset_union_right.trans Finset.subset_union_left),
          sum_idealHomMonomialProj_subset K Δ c φ Finset.subset_union_right,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs
        · rw [Submodule.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]
        · simp
      map_smul' := fun s x ↦ by
        classical
        rw [RingHom.id_apply]
        have hmono := isMonomialIdeal_stanleyReisnerIdeal K Δ.toSetLowerSet
        suffices h : ∀ p ∈ stanleyReisnerIdeal K Δ.toSetLowerSet,
            (∑ m ∈ (s * p).support,
              if hm : monomial m (1 : K) ∈ stanleyReisnerIdeal K Δ.toSetLowerSet then
                (s * p).coeff m • idealHomMonomialProj K Δ c φ m hm
              else 0) =
            s • ∑ m ∈ p.support,
              if hm : monomial m (1 : K) ∈ stanleyReisnerIdeal K Δ.toSetLowerSet then
                p.coeff m • idealHomMonomialProj K Δ c φ m hm
              else 0 from h x.1 x.2
        intro p hp
        induction s using MvPolynomial.induction_on' with
        | add s₁ s₂ ih₁ ih₂ =>
          rw [add_mul, add_smul, ← ih₁, ← ih₂]
          let S := (s₁ * p + s₂ * p).support ∪ (s₁ * p).support ∪ (s₂ * p).support
          rw [sum_idealHomMonomialProj_subset K Δ c φ
              (Finset.subset_union_left.trans Finset.subset_union_left),
            sum_idealHomMonomialProj_subset K Δ c φ
              (Finset.subset_union_right.trans Finset.subset_union_left),
            sum_idealHomMonomialProj_subset K Δ c φ Finset.subset_union_right,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          split_ifs
          · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]
          · simp
        | monomial d r =>
          have hmul_eq : monomial d r * p =
              ∑ m ∈ p.support, monomial (d + m) (r * p.coeff m) := by
            conv_lhs => rw [p.as_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [monomial_mul_monomial]
          have hsupp_sub : (monomial d r * p).support ⊆ p.support.image (d + ·) := by
            intro k hk
            rw [hmul_eq, mem_support_iff, MvPolynomial.coeff_sum] at hk
            obtain ⟨m, hm_supp, hm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
            rw [coeff_monomial] at hm_ne
            split_ifs at hm_ne with heq
            · subst heq; exact Finset.mem_image.mpr ⟨m, hm_supp, rfl⟩
            · exact absurd rfl hm_ne
          rw [Finset.sum_subset hsupp_sub (fun k _ hk ↦ by
            have hc0 : (monomial d r * p).coeff k = 0 := MvPolynomial.notMem_support_iff.mp hk
            split_ifs <;> simp [hc0])]
          rw [Finset.sum_image (fun m₁ _ m₂ _ h ↦ add_right_injective d h), Finset.smul_sum]
          refine Finset.sum_congr rfl fun m hm_supp ↦ ?_
          have hm_mem : monomial m (1 : K) ∈ stanleyReisnerIdeal K Δ.toSetLowerSet :=
            isMonomialIdeal_iff.mp hmono hp m hm_supp
          have hdm_mem : monomial (d + m) (1 : K) ∈ stanleyReisnerIdeal K Δ.toSetLowerSet := by
            have hmul1 : monomial (d + m) (1 : K) = monomial d 1 * monomial m 1 := by
              rw [monomial_mul_monomial, mul_one]
            rw [hmul1]
            exact Ideal.mul_mem_left _ _ hm_mem
          have hcoeff_dm : (monomial d r * p).coeff (d + m) = r * p.coeff m := by
            conv_lhs => rw [← mul_one r, ← C_mul_monomial, mul_assoc, coeff_C_mul,
              coeff_monomial_mul, one_mul]
          have hmon_dr : monomial d r = r • monomial d (1 : K) := by
            rw [smul_monomial, smul_eq_mul, mul_one]
          rw [dite_eq_left hdm_mem, dite_eq_left hm_mem, hcoeff_dm, hmon_dr,
            idealHomMonomialProj_monomial_mul K Δ c φ d m hm_mem hdm_mem,
            mul_smul, smul_assoc]
          congr 1
          exact smul_comm (p.coeff m) (monomial d (1 : K)) _ }
  property := fun m hm n hn ↦ by
    classical
    have : Fintype ι := Fintype.ofFinite ι
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at hn
    rw [Finset.sum_subset (MvPolynomial.support_monomial_subset (s := m) (a := (1 : K)))
      (fun k _ hk ↦ by
        have hc0 : (monomial m (1 : K)).coeff k = 0 := MvPolynomial.notMem_support_iff.mp hk
        split_ifs <;> simp [hc0])] at hn
    rw [Finset.sum_singleton, dite_eq_left hm, coeff_monomial, ite_eq_left rfl, one_smul] at hn
    dsimp only [idealHomMonomialProj] at hn
    split_ifs at hn with hnonneg
    · set n₀ : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ ((m i : ℤ) + c i).toNat
      rw [coe_stanleyReisnerLinearEquiv_mk, coeff_faceTruncate] at hn
      split_ifs at hn with hsupp
      · rw [coeff_monomial] at hn
        split_ifs at hn with heq
        · subst heq
          ext i
          have hi : 0 ≤ (m i : ℤ) + c i := hnonneg i
          change (((m i : ℤ) + c i).toNat : ℤ) = (m i : ℤ) + c i
          omega
        · exact absurd rfl hn
      · exact absurd rfl hn
    · rw [map_zero, Submodule.coe_zero, AddMonoidAlgebra.coeff_zero] at hn
      exact absurd rfl hn

private lemma idealHomGradedProj_apply_monomial [Finite ι] (c : ι → ℤ)
    (φ : (stanleyReisnerIdeal K Δ.toSetLowerSet) →ₗ[MvPolynomial ι K]
      StanleyReisnerRing K Δ.toSetLowerSet)
    (m : ι →₀ ℕ) (hm : monomial m 1 ∈ stanleyReisnerIdeal K Δ.toSetLowerSet) :
    (idealHomGradedProj K Δ c φ).1 ⟨monomial m 1, hm⟩ =
      idealHomMonomialProj K Δ c φ m hm := by
  classical
  dsimp only [idealHomGradedProj, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_subset (MvPolynomial.support_monomial_subset (s := m) (a := (1 : K)))
    (fun k _ hk ↦ by
      have hc0 : (monomial m (1 : K)).coeff k = 0 := MvPolynomial.notMem_support_iff.mp hk
      split_ifs <;> simp [hc0])]
  rw [Finset.sum_singleton, dite_eq_left hm, coeff_monomial, ite_eq_left rfl, one_smul]

private lemma idealHom_eq_of_eq_on_minNonfaces
    (ψ₁ ψ₂ : (stanleyReisnerIdeal K Δ.toSetLowerSet) →ₗ[MvPolynomial ι K]
      StanleyReisnerRing K Δ.toSetLowerSet)
    (hgen : ∀ (C : Finset ι) (_hC : C ∈ complexMinNonfaces Δ)
      (hm : monomial (indicatorFinsupp C) (1 : K) ∈ stanleyReisnerIdeal K Δ.toSetLowerSet),
      ψ₁ ⟨monomial (indicatorFinsupp C) 1, hm⟩ = ψ₂ ⟨monomial (indicatorFinsupp C) 1, hm⟩) :
    ψ₁ = ψ₂ := by
  ext ⟨x, hx⟩
  rw [stanleyReisnerIdeal_eq_span_isMinimalNonFace] at hx
  induction hx using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨C, hC, rfl⟩ := hq
    have hC' : C ∈ complexMinNonfaces Δ := by rw [complexMinNonfaces_def]; exact hC
    have hC_not : C ∉ Δ := (mem_complexMinNonfaces_iff.mp hC').1
    have hm : monomial (indicatorFinsupp C) (1 : K) ∈ stanleyReisnerIdeal K Δ.toSetLowerSet := by
      rw [monomial_one_mem_stanleyReisnerIdeal_iff, support_indicatorFinsupp]; exact hC_not
    have hgen_eq :
        (⟨squarefreeMonomial K C,
          squarefreeMonomial_mem_stanleyReisnerIdeal K
            (fun h ↦ hC_not (LowerSet.mem_toSetLowerSet_coe.mp h))⟩ :
          stanleyReisnerIdeal K Δ.toSetLowerSet) =
        ⟨monomial (indicatorFinsupp C) 1, hm⟩ :=
      Subtype.ext (squarefreeMonomial_eq_monomial_indicatorFinsupp K C)
    rw [hgen_eq]
    exact hgen C hC' hm
  | zero =>
    have h0 : (⟨0, Submodule.zero_mem _⟩ : stanleyReisnerIdeal K Δ.toSetLowerSet) = 0 := rfl
    rw [h0, map_zero, map_zero]
  | add u v hu hv ihu ihv =>
    have hu' : u ∈ stanleyReisnerIdeal K Δ.toSetLowerSet := by
      rw [stanleyReisnerIdeal_eq_span_isMinimalNonFace]; exact hu
    have hv' : v ∈ stanleyReisnerIdeal K Δ.toSetLowerSet := by
      rw [stanleyReisnerIdeal_eq_span_isMinimalNonFace]; exact hv
    have huv : (⟨u + v, Submodule.add_mem _ hu' hv'⟩ :
        stanleyReisnerIdeal K Δ.toSetLowerSet) = ⟨u, hu'⟩ + ⟨v, hv'⟩ := rfl
    rw [huv, map_add, map_add, ihu hu', ihv hv']
  | smul s u hu ihu =>
    have hu' : u ∈ stanleyReisnerIdeal K Δ.toSetLowerSet := by
      rw [stanleyReisnerIdeal_eq_span_isMinimalNonFace]; exact hu
    have hsu : (⟨s • u, Ideal.mul_mem_left _ s hu'⟩ :
        stanleyReisnerIdeal K Δ.toSetLowerSet) = s • ⟨u, hu'⟩ := rfl
    rw [hsu, map_smul, map_smul, ihu hu']

/-- **Graded characterization of algebraic rigidity**: when `[Finite ι]`, `Δ` is algebraically
rigid over `K` (`T^1(Δ) = 0`) iff `T^1_c(Δ) = 0` for every multidegree `c : ι → ℤ`. -/
theorem isAlgebraicallyRigid_iff_forall_graded [Finite ι] :
    IsAlgebraicallyRigid K Δ ↔ ∀ c : ι → ℤ, Subsingleton (gradedFirstCotangent K Δ c) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [isAlgebraicallyRigid_def, Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  simp_rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff', LinearMap.mem_range]
  refine ⟨fun hrigid c φ ↦ ?_, fun hgraded φ ↦ ?_⟩
  · obtain ⟨D, hD⟩ := hrigid φ.1
    refine ⟨⟨derivationGradedProj K c D, derivationGradedProj_mem K c D⟩, Subtype.ext ?_⟩
    apply idealHom_eq_of_eq_on_minNonfaces K Δ
    intro C _ hm
    rw [← hD]
    apply (stanleyReisnerLinearEquiv K Δ.toSetLowerSet).injective
    ext n
    change ((stanleyReisnerLinearEquiv K Δ.toSetLowerSet
      (stanleyReisnerMk K Δ.toSetLowerSet
        (derivationGradedProj K c D (monomial (indicatorFinsupp C) 1))) :
        MvPolynomial ι K)).coeff n =
      ((stanleyReisnerLinearEquiv K Δ.toSetLowerSet
        (stanleyReisnerMk K Δ.toSetLowerSet (D (monomial (indicatorFinsupp C) 1))) :
        MvPolynomial ι K)).coeff n
    rw [coe_stanleyReisnerLinearEquiv_mk, coe_stanleyReisnerLinearEquiv_mk,
      coeff_faceTruncate, coeff_faceTruncate]
    split_ifs with hsupp
    · by_cases hdeg : (fun j ↦ (n j : ℤ)) = (fun j ↦ (indicatorFinsupp C j : ℤ) + c j)
      · exact coeff_derivationGradedProj_monomial_of_deg K c D hdeg
      · have hlhs0 :
            (derivationGradedProj K c D (monomial (indicatorFinsupp C) 1)).coeff n = 0 := by
          by_contra hn0; exact hdeg (derivationGradedProj_mem K c D (indicatorFinsupp C) n hn0)
        have hrhs0 : (D (monomial (indicatorFinsupp C) 1)).coeff n = 0 := by
          by_contra hn0
          apply hdeg
          apply φ.2 (indicatorFinsupp C) hm n
          rw [← hD]
          change ((stanleyReisnerLinearEquiv K Δ.toSetLowerSet
            (stanleyReisnerMk K Δ.toSetLowerSet (D (monomial (indicatorFinsupp C) 1))) :
            MvPolynomial ι K)).coeff n ≠ 0
          rw [coe_stanleyReisnerLinearEquiv_mk, coeff_faceTruncate, ite_eq_left hsupp]
          exact hn0
        rw [hlhs0, hrhs0]
    · rfl
  · choose D_of hD_of using fun c ↦ hgraded c (idealHomGradedProj K Δ c φ)
    let M_min : Finset (Finset ι) := (complexMinNonfaces Δ).toFinset
    let S_deg : Finset (ι → ℤ) :=
      M_min.biUnion fun C ↦
        if hC : C ∈ complexMinNonfaces Δ then
          let hm : monomial (indicatorFinsupp C) (1 : K) ∈
              stanleyReisnerIdeal K Δ.toSetLowerSet := by
            rw [monomial_one_mem_stanleyReisnerIdeal_iff, support_indicatorFinsupp]
            exact (mem_complexMinNonfaces_iff.mp hC).1
          let f := (stanleyReisnerLinearEquiv K Δ.toSetLowerSet
            (φ ⟨monomial (indicatorFinsupp C) 1, hm⟩) : MvPolynomial ι K)
          f.support.image fun n ↦ fun i ↦ (n i : ℤ) - (indicatorFinsupp C i : ℤ)
        else ∅
    refine ⟨∑ c ∈ S_deg, (D_of c).1, ?_⟩
    rw [map_sum]
    apply idealHom_eq_of_eq_on_minNonfaces K Δ
    intro C hC hm
    have hsum_apply :
        (∑ c ∈ S_deg, derToIdealHom K Δ (D_of c).1) ⟨monomial (indicatorFinsupp C) 1, hm⟩ =
        ∑ c ∈ S_deg, (idealHomGradedProj K Δ c φ).1 ⟨monomial (indicatorFinsupp C) 1, hm⟩ := by
      rw [LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hc_eq : derToIdealHom K Δ (D_of c).1 = (idealHomGradedProj K Δ c φ).1 :=
        congrArg Subtype.val (hD_of c)
      rw [hc_eq]
    rw [hsum_apply]
    apply (stanleyReisnerLinearEquiv K Δ.toSetLowerSet).injective
    rw [map_sum]
    ext n
    rw [Submodule.coe_sum, MvPolynomial.coeff_sum]
    set f := (stanleyReisnerLinearEquiv K Δ.toSetLowerSet
      (φ ⟨monomial (indicatorFinsupp C) 1, hm⟩) : MvPolynomial ι K)
    by_cases hn_supp : n ∈ f.support
    · let c₀ : ι → ℤ := fun i ↦ (n i : ℤ) - (indicatorFinsupp C i : ℤ)
      have hc₀_mem : c₀ ∈ S_deg := by
        refine Finset.mem_biUnion.mpr ⟨C, Set.mem_toFinset.mpr hC, ?_⟩
        rw [dite_eq_left hC]
        exact Finset.mem_image.mpr ⟨n, hn_supp, rfl⟩
      rw [Finset.sum_eq_single c₀]
      · rw [idealHomGradedProj_apply_monomial]
        dsimp only [idealHomMonomialProj]
        have hnonneg : ∀ i, 0 ≤ (indicatorFinsupp C i : ℤ) + c₀ i := fun i ↦ by
          simp only [c₀]; omega
        rw [dite_eq_left hnonneg]
        set n₀ : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦
          ((indicatorFinsupp C i : ℤ) + c₀ i).toNat
        have hn₀_eq : n₀ = n := by
          ext i
          change (((indicatorFinsupp C i : ℤ) + c₀ i).toNat) = n i
          simp only [c₀]; omega
        have hn_mem : (n.support : Set ι) ∈ Δ.toSetLowerSet :=
          (mem_faceSupportedSubmodule_iff K).mp
            (stanleyReisnerLinearEquiv K Δ.toSetLowerSet
              (φ ⟨monomial (indicatorFinsupp C) 1, hm⟩)).2 n hn_supp
        rw [hn₀_eq, coe_stanleyReisnerLinearEquiv_mk,
          coeff_faceTruncate_of_mem K _ hn_mem, coeff_monomial, ite_eq_left rfl]
      · intro c _ hcc₀
        by_contra hcoeff0
        have hdeg := (idealHomGradedProj K Δ c φ).2 (indicatorFinsupp C) hm n hcoeff0
        apply hcc₀; ext i; have hi := congrFun hdeg i; simp only [c₀] at hi ⊢; omega
      · intro hnot; exact absurd hc₀_mem hnot
    · have hf0 : f.coeff n = 0 := MvPolynomial.notMem_support_iff.mp hn_supp
      rw [hf0, Finset.sum_eq_zero]
      intro c _
      by_contra hcoeff0
      have hdeg := (idealHomGradedProj K Δ c φ).2 (indicatorFinsupp C) hm n hcoeff0
      rw [idealHomGradedProj_apply_monomial] at hcoeff0
      dsimp only [idealHomMonomialProj] at hcoeff0
      split_ifs at hcoeff0 with hnonneg
      · set n₀ : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦
          ((indicatorFinsupp C i : ℤ) + c i).toNat
        have hn₀_eq : n₀ = n := by
          ext i; have hi := congrFun hdeg i
          change (((indicatorFinsupp C i : ℤ) + c i).toNat) = n i; omega
        rw [hn₀_eq, coe_stanleyReisnerLinearEquiv_mk, coeff_faceTruncate] at hcoeff0
        split_ifs at hcoeff0 with hsupp
        · rw [coeff_monomial, ite_eq_left rfl] at hcoeff0; exact hcoeff0 hf0
        · exact hcoeff0 rfl
      · rw [map_zero, Submodule.coe_zero, AddMonoidAlgebra.coeff_zero] at hcoeff0
        exact hcoeff0 rfl

/-- The empty simplicial complex `⊥` is algebraically rigid (`T^1(⊥) = 0`). -/
theorem isAlgebraicallyRigid_bot :
    IsAlgebraicallyRigid K (⊥ : LowerSet (Finset ι)) := by
  have hsub : Subsingleton (StanleyReisnerRing K (⊥ : LowerSet (Finset ι)).toSetLowerSet) := by
    rw [← not_nontrivial_iff_subsingleton, nontrivial_stanleyReisnerRing_iff,
      LowerSet.toSetLowerSet_bot]
    exact not_not.mpr rfl
  rw [isAlgebraicallyRigid_def, Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  intro φ; refine ⟨0, ?_⟩; ext x; exact Subsingleton.elim _ _

/-- The full simplex `⊤` is algebraically rigid (`T^1(⊤) = 0`). -/
theorem isAlgebraicallyRigid_top :
    IsAlgebraicallyRigid K (⊤ : LowerSet (Finset ι)) := by
  have hsub : Subsingleton (stanleyReisnerIdeal K (⊤ : LowerSet (Finset ι)).toSetLowerSet) := by
    rw [LowerSet.toSetLowerSet_top, stanleyReisnerIdeal_top]; infer_instance
  rw [isAlgebraicallyRigid_def, Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  intro φ; refine ⟨0, ?_⟩; ext x; rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- The zero-dimensional uniform complex `U_ι^0 = {∅}` is algebraically rigid. -/
theorem isAlgebraicallyRigid_uniformComplex_zero :
    IsAlgebraicallyRigid K (uniformComplex ι 0) := by
  classical
  rw [isAlgebraicallyRigid_def, Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  intro φ
  have hsing_not : ∀ v : ι, (({v} : Finset ι) : Set ι) ∉ (uniformComplex ι 0).toSetLowerSet := by
    intro v h
    have hcard := LowerSet.mem_toSetLowerSet_coe.mp h
    rw [mem_uniformComplex_iff, Finset.card_singleton] at hcard; omega
  have hv_mem : ∀ v : ι, X v ∈ stanleyReisnerIdeal K (uniformComplex ι 0).toSetLowerSet := by
    intro v
    rw [← squarefreeMonomial_singleton]
    exact squarefreeMonomial_mem_stanleyReisnerIdeal K (hsing_not v)
  let r : ι → K := fun v ↦
    ((stanleyReisnerLinearEquiv K (uniformComplex ι 0).toSetLowerSet
      (φ ⟨X v, hv_mem v⟩) : MvPolynomial ι K)).coeff 0
  refine ⟨MvPolynomial.mkDerivation K fun v ↦ C (r v), ?_⟩
  apply idealHom_eq_of_eq_on_minNonfaces K (uniformComplex ι 0)
  intro C hC hm
  rw [complexMinNonfaces_uniformComplex, Set.mem_ofPred_eq, Finset.card_eq_one] at hC
  obtain ⟨v, rfl⟩ := hC
  have hgen :
      (⟨monomial (indicatorFinsupp ({v} : Finset ι)) 1, hm⟩ :
        stanleyReisnerIdeal K (uniformComplex ι 0).toSetLowerSet) =
      ⟨X v, hv_mem v⟩ := by
    apply Subtype.ext
    dsimp only
    rw [← squarefreeMonomial_eq_monomial_indicatorFinsupp, squarefreeMonomial_singleton]
  rw [hgen]
  apply (stanleyReisnerLinearEquiv K (uniformComplex ι 0).toSetLowerSet).injective
  ext n
  change ((stanleyReisnerLinearEquiv K (uniformComplex ι 0).toSetLowerSet
    (stanleyReisnerMk K (uniformComplex ι 0).toSetLowerSet
      ((MvPolynomial.mkDerivation K fun w ↦ C (r w)) (X v))) : MvPolynomial ι K)).coeff n =
    ((stanleyReisnerLinearEquiv K (uniformComplex ι 0).toSetLowerSet
      (φ ⟨X v, hv_mem v⟩) : MvPolynomial ι K)).coeff n
  rw [mkDerivation_X, coe_stanleyReisnerLinearEquiv_mk, coeff_faceTruncate]
  by_cases hn0 : n = 0
  · subst hn0
    have h0_mem : ((0 : ι →₀ ℕ).support : Set ι) ∈ (uniformComplex ι 0).toSetLowerSet := by
      rw [LowerSet.mem_toSetLowerSet_coe, mem_uniformComplex_iff, Finsupp.support_zero,
        Finset.card_empty]
    rw [ite_eq_left h0_mem, coeff_C, ite_eq_left rfl]
  · have hn_not : (n.support : Set ι) ∉ (uniformComplex ι 0).toSetLowerSet := by
      rw [LowerSet.mem_toSetLowerSet_coe, mem_uniformComplex_iff, not_le]
      exact Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hn0)
    rw [ite_eq_right hn_not]
    symm
    exact (mem_faceSupportedSubmodule_iff_coeff K).mp
      (stanleyReisnerLinearEquiv K (uniformComplex ι 0).toSetLowerSet (φ ⟨X v, hv_mem v⟩)).2
      n hn_not

/-- The full uniform complex `U_ι^{#ι}` on a finite vertex set is algebraically rigid. -/
theorem isAlgebraicallyRigid_uniformComplex_top [Fintype ι] :
    IsAlgebraicallyRigid K (uniformComplex ι (Fintype.card ι)) := by
  have heq : uniformComplex ι (Fintype.card ι) = ⊤ := by
    ext F; simp [mem_uniformComplex_iff, Finset.card_le_univ]
  rw [heq]; exact isAlgebraicallyRigid_top K

end GradedRigidity

end Papers.arxiv_2204_05777
