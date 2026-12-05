module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashanth Amireddy, Ankit Garg, Neeraj
   Kayal, Chandan Saha, Bhargav Thankey, "Low-depth arithmetic circuit lower bounds via shifted
   partials", arXiv:2211.07691, https://arxiv.org/abs/2211.07691. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07691.Prelims
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-!
# Appendix A.3: Separation Between `APP` and Skewed Partials

Formalization of Appendix A.3 (`subsec: app vs skewp`, `app_prelim.tex:68-99`) of
`arXiv:2211.07691`, showing that on the monomial `x₁ ⋯ xₙ` represented as a sum of powers of
degree-`≤ d` polynomials `∑_{i=1}^s Q_i^{e_i}`:

- `skewedPartialDim_prod_X_le_one`: `SkewP_{Y, k}(x₁ ⋯ xₙ) ≤ 1` for every variable subset `Y`.
- `affineProjPartialDim_sum_pow_le`: `APP_{k, n₀}(∑ Q_i^{e_i}) ≤ s * choose (n₀ + k(d - 1)) n₀`.
- `affineProjPartialDim_prod_X_eq`: `APP_{k, k + 1}(x₁ ⋯ xₙ) = choose n k` over any field with at
  least `n` elements (via Vandermonde linear projections).
- `sum_pow_prod_X_size_lb`: `s ≥ 2^{⌊n / (6d)⌋} / (n + 1)^2` over *any* field `K` (lifting to
  `AlgebraicClosure K`).
-/

public section

namespace Papers.arxiv_2211_07691

open MvPolynomial Cslib.Circuits.Arithmetic

section AppVsSkewP

variable {K : Type*} [Field K]

/-- Helper: partial derivative of `∏ i ∈ S, X i` along a multiset `M`. -/
private theorem pderivMultiset_prod_X {n : ℕ} (S : Finset (Fin n)) (M : Multiset (Fin n)) :
    pderivMultiset M (∏ i ∈ S, (X i : MvPolynomial (Fin n) K)) =
      if M.Nodup ∧ ∀ v ∈ M, v ∈ S then ∏ i ∈ S \ M.toFinset, X i else 0 := by
  classical
  induction M using Multiset.induction generalizing S with
  | empty => simp
  | cons v M ih =>
    rw [pderivMultiset_cons_apply, ih S]
    split_ifs with h1 h2 h3
    · have hvS : v ∈ S \ M.toFinset := by
        rw [Finset.mem_sdiff, Multiset.mem_toFinset]
        exact ⟨h2.2 v (Multiset.mem_cons_self v M), (Multiset.nodup_cons.mp h2.1).1⟩
      rw [← Finset.prod_erase_mul _ _ hvS, pderiv_mul, pderiv_X_self, mul_one,
        pderiv_eq_zero_of_notMem_vars, zero_mul, zero_add]
      · congr 1
        ext u
        simp only [Finset.mem_erase, Finset.mem_sdiff, Multiset.mem_toFinset,
          Multiset.mem_cons, not_or]
        tauto
      · intro hv
        have hmem := vars_prod (s := (S \ M.toFinset).erase v)
          (fun i => (X i : MvPolynomial (Fin n) K)) hv
        rw [Finset.mem_biUnion] at hmem
        obtain ⟨u, hu, hvu⟩ := hmem
        rw [vars_X, Finset.mem_singleton] at hvu
        exact (Finset.mem_erase.mp hu).1 hvu.symm
    · have hvnot : v ∉ S \ M.toFinset := by
        intro hmem
        rw [Finset.mem_sdiff, Multiset.mem_toFinset] at hmem
        apply h2
        refine ⟨Multiset.nodup_cons.mpr ⟨hmem.2, h1.1⟩, fun u hu => ?_⟩
        rcases Multiset.mem_cons.mp hu with rfl | hu'
        · exact hmem.1
        · exact h1.2 u hu'
      rw [pderiv_eq_zero_of_notMem_vars]
      intro hv
      have hmem := vars_prod (s := S \ M.toFinset) (fun i => (X i : MvPolynomial (Fin n) K)) hv
      rw [Finset.mem_biUnion] at hmem
      obtain ⟨u, hu, hvu⟩ := hmem
      rw [vars_X, Finset.mem_singleton] at hvu
      exact hvnot (hvu ▸ hu)
    · exfalso
      exact h1 ⟨(Multiset.nodup_cons.mp h3.1).2,
        fun u hu => h3.2 u (Multiset.mem_cons_of_mem hu)⟩
    · rw [map_zero]

/-- **Appendix A.3 (`SkewP` upper bound)** (`app_prelim.tex:73`): for any variable subset
`Y ⊆ Fin n` and any `k : ℕ`, `SkewP_{Y, k}(∏_{i : Fin n} X i) ≤ 1`. -/
theorem skewedPartialDim_prod_X_le_one (n : ℕ) (Y : Finset (Fin n)) (k : ℕ) :
    skewedPartialDim Y k (∏ i : Fin n, (X i : MvPolynomial (Fin n) K)) ≤ 1 := by
  classical
  set q₀ : MvPolynomial (Fin n) K := ∏ i ∈ Yᶜ, X i
  have : FiniteDimensional K
      (Submodule.span K (({q₀} : Finset (MvPolynomial (Fin n) K)) :
        Set (MvPolynomial (Fin n) K))) :=
    FiniteDimensional.span_of_finite K ({q₀} : Finset _).finite_toSet
  refine (skewedPartialDim_le_of_span_le Y k _
    (W := Submodule.span K (({q₀} : Finset (MvPolynomial (Fin n) K)) :
      Set (MvPolynomial (Fin n) K))) ?_).trans
      ((finrank_span_finset_le_card (R := K) ({q₀} : Finset _)).trans (by simp))
  intro M _ hMY
  rw [pderivMultiset_prod_X Finset.univ M]
  split_ifs with hM
  · by_cases hY : M.toFinset = Y
    · have hsdiff : Finset.univ \ M.toFinset = Yᶜ := by
        rw [hY, Finset.compl_eq_univ_sdiff]
      rw [hsdiff, map_prod]
      have heq : ∏ i ∈ Yᶜ, aeval (fun i => if i ∈ Y then (0 : MvPolynomial (Fin n) K) else X i)
          (X i : MvPolynomial (Fin n) K) = q₀ := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hni : i ∉ Y := Finset.mem_compl.mp hi
        simp [hni]
      rw [heq]
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_singleton_self q₀))
    · have hsub : M.toFinset ⊆ Y := fun v hv => hMY v (Multiset.mem_toFinset.mp hv)
      have hssub : M.toFinset ⊂ Y := ssubset_iff_subset_ne.mpr ⟨hsub, hY⟩
      obtain ⟨u, huY, huM⟩ := Finset.exists_of_ssubset hssub
      rw [map_prod, Finset.prod_eq_zero (i := u) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huM⟩)]
      · exact Submodule.zero_mem _
      · simp [huY]
  · rw [map_zero]
    exact Submodule.zero_mem _

/-- Helper: `pderiv` lowers `totalDegree` by at least `1`. -/
theorem totalDegree_pderiv_le_sub_one {σ : Type*} (v : σ) (P : MvPolynomial σ K) :
    (pderiv v P).totalDegree ≤ P.totalDegree - 1 := by
  classical
  rw [totalDegree, Finset.sup_le_iff]
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have hne : P.coeff (m + Finsupp.single v 1) ≠ 0 := by
    intro h; simp [h] at hm
  have hle : (m + Finsupp.single v 1).degree ≤ P.totalDegree :=
    le_totalDegree (mem_support_iff.mpr hne)
  rw [map_add, Finsupp.degree_single] at hle
  change m.degree ≤ P.totalDegree - 1
  omega

/-- Helper: `linearSubst A` does not increase `totalDegree`. -/
theorem totalDegree_linearSubst_le {n n₀ : ℕ} (A : Matrix (Fin n) (Fin n₀) K)
    (P : MvPolynomial (Fin n) K) :
    (linearSubst A P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [linearSubst, aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  have hlin : ∀ i : Fin n,
      (∑ j : Fin n₀, C (A i j) * (X j : MvPolynomial (Fin n₀) K)).totalDegree ≤ 1 := by
    intro i
    refine totalDegree_finsetSum_le fun j _ => ?_
    exact (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])
  have hprod :
      (m.prod fun i e =>
          (∑ j : Fin n₀, C (A i j) * (X j : MvPolynomial (Fin n₀) K)) ^ e).totalDegree ≤
        m.degree := by
    rw [Finsupp.prod, Finsupp.degree]
    refine (totalDegree_finsetProd _ _).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hlin i))
  exact hprod.trans (le_totalDegree hm)

/-- Helper: every `k`-th partial derivative of `Q ^ e` (with `deg Q ≤ d`) has the form
`R * Q ^ (e - k)` with `deg R ≤ k * (d - 1)`. -/
theorem exists_pderivMultiset_pow_eq {n d : ℕ} {Q : MvPolynomial (Fin n) K}
    (hQ : Q.totalDegree ≤ d) (e : ℕ) (X : Multiset (Fin n)) :
    ∃ R : MvPolynomial (Fin n) K,
      R.totalDegree ≤ Multiset.card X * (d - 1) ∧
      pderivMultiset X (Q ^ e) = R * Q ^ (e - Multiset.card X) := by
  induction X using Multiset.induction with
  | empty => exact ⟨1, by simp, by simp⟩
  | cons v X ih =>
    obtain ⟨R, hRdeg, hReq⟩ := ih
    rw [pderivMultiset_cons_apply, hReq, Multiset.card_cons, pderiv_mul]
    by_cases he : e ≤ Multiset.card X
    · have h0 : e - Multiset.card X = 0 := Nat.sub_eq_zero_of_le he
      have h0' : e - (Multiset.card X + 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [h0, h0', pow_zero, pderiv_one, mul_zero, add_zero, mul_one]
      refine ⟨pderiv v R, ?_, by rw [mul_one]⟩
      calc (pderiv v R).totalDegree ≤ R.totalDegree - 1 := totalDegree_pderiv_le_sub_one v R
        _ ≤ R.totalDegree := Nat.sub_le _ _
        _ ≤ Multiset.card X * (d - 1) := hRdeg
        _ ≤ (Multiset.card X + 1) * (d - 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    · have hlt : Multiset.card X < e := Nat.lt_of_not_ge he
      by_cases hd0 : d = 0
      · have hQ0 : Q.totalDegree = 0 := Nat.eq_zero_of_le_zero (hd0 ▸ hQ)
        have hQhom : Q.IsHomogeneous 0 := fun m hm => by
          have hdeg : (Finsupp.weight 1) m ≤ Q.totalDegree := by
            simpa [Finsupp.weight_apply, Pi.one_def, smul_eq_mul, mul_one] using
              le_totalDegree (mem_support_iff.mpr hm)
          omega
        have hpQ : pderiv v Q = 0 := pderiv_eq_zero_of_isHomogeneous_zero v hQhom
        have hpQpow : pderiv v (Q ^ (e - Multiset.card X)) = 0 := by
          rw [pderiv_pow, hpQ, mul_zero]
        have hR0 : R.totalDegree = 0 := Nat.eq_zero_of_le_zero (by simpa [hd0] using hRdeg)
        have hRhom : R.IsHomogeneous 0 := fun m hm => by
          have hdeg : (Finsupp.weight 1) m ≤ R.totalDegree := by
            simpa [Finsupp.weight_apply, Pi.one_def, smul_eq_mul, mul_one] using
              le_totalDegree (mem_support_iff.mpr hm)
          omega
        rw [pderiv_eq_zero_of_isHomogeneous_zero v hRhom, hpQpow, zero_mul, mul_zero, add_zero]
        exact ⟨0, by simp, by simp⟩
      · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
        have hsub : e - Multiset.card X = (e - (Multiset.card X + 1)) + 1 := by omega
        rw [pderiv_pow, hsub, Nat.add_sub_cancel]
        set R' := pderiv v R * Q + R * (↑(e - (Multiset.card X + 1) + 1) * pderiv v Q)
        refine ⟨R', ?_, ?_⟩
        · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
          · by_cases hR0 : R.totalDegree = 0
            · have hRhom : R.IsHomogeneous 0 := fun m hm => by
                have hdeg : (Finsupp.weight 1) m ≤ R.totalDegree := by
                  simpa [Finsupp.weight_apply, Pi.one_def, smul_eq_mul, mul_one] using
                    le_totalDegree (mem_support_iff.mpr hm)
                omega
              rw [pderiv_eq_zero_of_isHomogeneous_zero v hRhom, zero_mul, totalDegree_zero]
              exact Nat.zero_le _
            · calc (pderiv v R * Q).totalDegree
                  ≤ (pderiv v R).totalDegree + Q.totalDegree := totalDegree_mul _ _
                _ ≤ (R.totalDegree - 1) + d :=
                    Nat.add_le_add (totalDegree_pderiv_le_sub_one v R) hQ
                _ ≤ (Multiset.card X * (d - 1) - 1) + d :=
                    Nat.add_le_add_right (Nat.sub_le_sub_right hRdeg 1) d
                _ ≤ (Multiset.card X + 1) * (d - 1) := by
                    have hpos : 1 ≤ Multiset.card X * (d - 1) := by omega
                    zify [hd1, hpos]
                    ring_nf; omega
          · have hC : (↑(e - (Multiset.card X + 1) + 1) : MvPolynomial (Fin n) K) =
                C ((e - (Multiset.card X + 1) + 1 : ℕ) : K) := by simp
            rw [hC]
            have hCmul :
                (C ((e - (Multiset.card X + 1) + 1 : ℕ) : K) * pderiv v Q).totalDegree ≤
                  (pderiv v Q).totalDegree := by
              refine (totalDegree_mul _ _).trans ?_
              rw [totalDegree_C, zero_add]
            calc (R * (C _ * pderiv v Q)).totalDegree
                ≤ R.totalDegree + (C _ * pderiv v Q).totalDegree := totalDegree_mul _ _
              _ ≤ R.totalDegree + (pderiv v Q).totalDegree := Nat.add_le_add_left hCmul _
              _ ≤ Multiset.card X * (d - 1) + (d - 1) :=
                  Nat.add_le_add hRdeg ((totalDegree_pderiv_le_sub_one v Q).trans
                    (Nat.sub_le_sub_right hQ 1))
              _ = (Multiset.card X + 1) * (d - 1) := by ring
        · dsimp only [R']
          rw [pow_succ]
          ring

/-- Hockey-stick identity: `∑ j ∈ range (D + 1), M(n₀, j) = (n₀ + D).choose n₀`. -/
theorem sum_monomialCount_eq_choose (n₀ D : ℕ) :
    ∑ j ∈ Finset.range (D + 1), monomialCount n₀ j = (n₀ + D).choose n₀ := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, ih, monomialCount_eq_choose]
    by_cases hn : n₀ = 0
    · subst hn; simp
    · have hsym : (n₀ + (D + 1) - 1).choose (D + 1) = (n₀ + D).choose (n₀ - 1) := by
        have h1 : n₀ + (D + 1) - 1 = n₀ + D := by omega
        rw [h1, ← Nat.choose_symm (by omega : D + 1 ≤ n₀ + D)]
        congr 1; omega
      rw [hsym]
      have hrec := Nat.choose_succ_succ (n₀ + D) (n₀ - 1)
      have h1 : n₀ - 1 + 1 = n₀ := by omega
      have h2 : n₀ + D + 1 = n₀ + (D + 1) := by omega
      simp only [Nat.succ_eq_add_one, h1, h2] at hrec
      omega

/-- Helper: `restrictTotalDegree (Fin n₀) K D` is finite-dimensional. -/
theorem finiteDimensional_restrictTotalDegree (n₀ D : ℕ) :
    FiniteDimensional K (restrictTotalDegree (Fin n₀) K D) := by
  classical
  let S : Finset (MvPolynomial (Fin n₀) K) :=
    (Finset.range (D + 1)).biUnion fun j => monomialSet K n₀ j
  have hle : restrictTotalDegree (Fin n₀) K D ≤
      Submodule.span K (S : Set (MvPolynomial (Fin n₀) K)) := by
    intro p hp
    rw [mem_restrictTotalDegree] at hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hsm : monomial m (p.coeff m) = p.coeff m • monomial m (1 : K) := by
      simp [smul_monomial]
    rw [hsm]
    refine Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr ?_))
    rw [Finset.mem_biUnion]
    refine ⟨m.degree, Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_totalDegree hm).trans hp)),
      mem_monomialSet_iff.mpr ⟨m, rfl, rfl⟩⟩
  have : FiniteDimensional K (Submodule.span K (S : Set (MvPolynomial (Fin n₀) K))) :=
    FiniteDimensional.span_of_finite K S.finite_toSet
  exact Submodule.finiteDimensional_of_le hle

/-- Cardinality of monomials of degree `≤ D` in `n₀` variables is `(n₀ + D).choose n₀`. -/
theorem finrank_restrictTotalDegree_le (n₀ D : ℕ) :
    Module.finrank K (restrictTotalDegree (Fin n₀) K D) ≤ (n₀ + D).choose n₀ := by
  classical
  let S : Finset (MvPolynomial (Fin n₀) K) :=
    (Finset.range (D + 1)).biUnion fun j => monomialSet K n₀ j
  have hle : restrictTotalDegree (Fin n₀) K D ≤
      Submodule.span K (S : Set (MvPolynomial (Fin n₀) K)) := by
    intro p hp
    rw [mem_restrictTotalDegree] at hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hsm : monomial m (p.coeff m) = p.coeff m • monomial m (1 : K) := by
      simp [smul_monomial]
    rw [hsm]
    refine Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr ?_))
    rw [Finset.mem_biUnion]
    refine ⟨m.degree, Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_totalDegree hm).trans hp)),
      mem_monomialSet_iff.mpr ⟨m, rfl, rfl⟩⟩
  have : FiniteDimensional K (Submodule.span K (S : Set (MvPolynomial (Fin n₀) K))) :=
    FiniteDimensional.span_of_finite K S.finite_toSet
  calc Module.finrank K (restrictTotalDegree (Fin n₀) K D)
      ≤ Module.finrank K (Submodule.span K (S : Set (MvPolynomial (Fin n₀) K))) :=
        Submodule.finrank_mono hle
    _ ≤ S.card := finrank_span_finset_le_card (R := K) S
    _ ≤ ∑ j ∈ Finset.range (D + 1), (monomialSet K n₀ j).card := Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range (D + 1), monomialCount n₀ j :=
        Finset.sum_congr rfl fun j _ => card_monomialSet n₀ j
    _ = (n₀ + D).choose n₀ := sum_monomialCount_eq_choose n₀ D

/-- **Appendix A.3, Claim 1** (`app_prelim.tex:76-83`): for `C = ∑_{i=1}^s Q_i^{e_i}` with
`deg(Q_i) ≤ d`, `APP_{k, n₀}(C) ≤ s * (n₀ + k * (d - 1)).choose n₀`. -/
theorem affineProjPartialDim_sum_pow_le {n s d : ℕ} (k n₀ : ℕ)
    (Q : Fin s → MvPolynomial (Fin n) K) (e : Fin s → ℕ)
    (hQ : ∀ i, (Q i).totalDegree ≤ d) :
    affineProjPartialDim k n₀ (∑ i : Fin s, (Q i) ^ (e i)) ≤
      s * (n₀ + k * (d - 1)).choose n₀ := by
  refine (affineProjPartialDim_sum_le k n₀ Finset.univ fun i => (Q i) ^ (e i)).trans ?_
  calc ∑ i : Fin s, affineProjPartialDim k n₀ ((Q i) ^ (e i))
      ≤ ∑ _i : Fin s, (n₀ + k * (d - 1)).choose n₀ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [affineProjPartialDim_le_iff]
        intro A
        let mulQ : MvPolynomial (Fin n₀) K →ₗ[K] MvPolynomial (Fin n₀) K :=
          LinearMap.mulRight K (linearSubst A ((Q i) ^ (e i - k)))
        have hle : projPartialSpace k A ((Q i) ^ (e i)) ≤
            (restrictTotalDegree (Fin n₀) K (k * (d - 1))).map mulQ := by
          rw [projPartialSpace_eq_span, Submodule.span_le]
          rintro r ⟨p, hp, rfl⟩
          rw [Finset.mem_coe, mem_pderivSet_iff] at hp
          obtain ⟨X, hX, rfl⟩ := hp
          obtain ⟨R, hRdeg, hReq⟩ := exists_pderivMultiset_pow_eq (hQ i) (e i) X
          rw [hX] at hRdeg hReq
          rw [hReq, map_mul]
          refine ⟨linearSubst A R, ?_, rfl⟩
          rw [SetLike.mem_coe, mem_restrictTotalDegree]
          exact (totalDegree_linearSubst_le A R).trans hRdeg
        have : FiniteDimensional K (restrictTotalDegree (Fin n₀) K (k * (d - 1))) :=
          finiteDimensional_restrictTotalDegree n₀ (k * (d - 1))
        calc Module.finrank K (projPartialSpace k A ((Q i) ^ (e i)))
            ≤ Module.finrank K ((restrictTotalDegree (Fin n₀) K (k * (d - 1))).map mulQ) :=
              Submodule.finrank_mono hle
          _ ≤ Module.finrank K (restrictTotalDegree (Fin n₀) K (k * (d - 1))) :=
              Submodule.finrank_map_le mulQ _
          _ ≤ (n₀ + k * (d - 1)).choose n₀ :=
              finrank_restrictTotalDegree_le n₀ (k * (d - 1))
    _ = s * (n₀ + k * (d - 1)).choose n₀ := by simp

/-- **Appendix A.3, Claim 2** (`app_prelim.tex:85-96`): for `n₀ = k + 1` and any field `K`
admitting `n` distinct elements `α : Fin n ↪ K`,
`APP_{k, k + 1}(∏_{i : Fin n} X i) = n.choose k`. -/
theorem affineProjPartialDim_prod_X_eq {n k : ℕ} (α : Fin n ↪ K) :
    affineProjPartialDim k (k + 1) (∏ i : Fin n, (X i : MvPolynomial (Fin n) K)) =
      n.choose k := by
  classical
  set P : MvPolynomial (Fin n) K := ∏ i : Fin n, X i
  apply le_antisymm
  · rw [affineProjPartialDim_le_iff]
    intro A
    let S : Finset (MvPolynomial (Fin n) K) :=
      (Finset.powersetCard k (Finset.univ : Finset (Fin n))).image fun T =>
        ∏ i ∈ Finset.univ \ T, (X i : MvPolynomial (Fin n) K)
    have hsub : projPartialSpace k A P ≤
        Submodule.span K ((S.image (linearSubst A) : Finset (MvPolynomial (Fin (k + 1)) K)) :
          Set (MvPolynomial (Fin (k + 1)) K)) := by
      rw [projPartialSpace_eq_span, Submodule.span_le]
      rintro r ⟨p, hp, rfl⟩
      rw [Finset.mem_coe, mem_pderivSet_iff] at hp
      obtain ⟨M, hMcard, rfl⟩ := hp
      rw [pderivMultiset_prod_X Finset.univ M]
      split_ifs with hM
      · refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ?_))
        rw [Finset.mem_image]
        refine ⟨M.toFinset, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, rfl⟩
        rw [Multiset.toFinset_card_of_nodup hM.1, hMcard]
      · rw [map_zero]; exact Submodule.zero_mem _
    have : FiniteDimensional K (Submodule.span K
        ((S.image (linearSubst A) : Finset (MvPolynomial (Fin (k + 1)) K)) :
          Set (MvPolynomial (Fin (k + 1)) K))) :=
      FiniteDimensional.span_of_finite K (S.image (linearSubst A)).finite_toSet
    calc Module.finrank K (projPartialSpace k A P)
        ≤ Module.finrank K (Submodule.span K
            ((S.image (linearSubst A) : Finset (MvPolynomial (Fin (k + 1)) K)) :
              Set (MvPolynomial (Fin (k + 1)) K))) :=
          Submodule.finrank_mono hsub
      _ ≤ (S.image (linearSubst A)).card := finrank_span_finset_le_card (R := K) _
      _ ≤ S.card := Finset.card_image_le
      _ ≤ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := Finset.card_image_le
      _ = n.choose k := by simp
  · let A : Matrix (Fin n) (Fin (k + 1)) K := Matrix.of fun i r => (α i) ^ (r : ℕ)
    refine le_trans ?_ (finrank_projPartialSpace_le_app k (k + 1) A P)
    let ι := { T : Finset (Fin n) // T.card = k }
    let f : ι → MvPolynomial (Fin (k + 1)) K :=
      fun T => linearSubst A (∏ i ∈ Finset.univ \ T.1, X i)
    have hmem : ∀ T : ι, f T ∈ projPartialSpace k A P := by
      intro T
      rw [projPartialSpace_eq_span]
      refine Submodule.subset_span ⟨∏ i ∈ Finset.univ \ T.1, X i, Finset.mem_coe.mpr ?_, rfl⟩
      rw [mem_pderivSet_iff]
      refine ⟨T.1.val, T.2, ?_⟩
      have hcond : T.1.val.Nodup ∧ ∀ v ∈ T.1.val, v ∈ (Finset.univ : Finset (Fin n)) :=
        ⟨T.1.nodup, fun _ _ => Finset.mem_univ _⟩
      rw [pderivMultiset_prod_X Finset.univ T.1.val]
      simp [hcond]
    have hlin : LinearIndependent K f := by
      rw [Fintype.linearIndependent_iff]
      intro β hβ T'
      let g : Polynomial K := ∏ j ∈ T'.1, (Polynomial.X - Polynomial.C (α j))
      have hgdeg : g.natDegree ≤ k := by
        have h1 : g.natDegree ≤ ∑ j ∈ T'.1, (Polynomial.X - Polynomial.C (α j)).natDegree :=
          Polynomial.natDegree_prod_le T'.1 (fun j => Polynomial.X - Polynomial.C (α j))
        have h2 : ∑ j ∈ T'.1, (Polynomial.X - Polynomial.C (α j)).natDegree ≤ ∑ _j ∈ T'.1, 1 :=
          Finset.sum_le_sum fun j _ => (Polynomial.natDegree_sub_le _ _).trans (by simp)
        exact (h1.trans h2).trans (by simp [T'.2])
      let v : Fin (k + 1) → K := fun r => g.coeff r
      have heval_lin : ∀ i : Fin n,
          MvPolynomial.eval v (linearSubst A (X i)) = g.eval (α i) := by
        intro i
        rw [linearSubst, aeval_X, map_sum]
        have h1 :
            ∑ r : Fin (k + 1),
              MvPolynomial.eval v (C (A i r) * (X r : MvPolynomial (Fin (k + 1)) K)) =
            ∑ r ∈ Finset.range (k + 1), g.coeff r * (α i) ^ r := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_mul, eval_C, eval_X]
          simp [A, v, mul_comm]
        rw [h1, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hgdeg)]
      have heval_zero : ∀ T : ι, T ≠ T' → MvPolynomial.eval v (f T) = 0 := by
        intro T hne
        have hnot : ¬ (T'.1 ⊆ T.1) := by
          intro hsub
          exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [T.2, T'.2])).symm)
        obtain ⟨j, hjT', hjT⟩ := Finset.not_subset.mp hnot
        have hjmem : j ∈ Finset.univ \ T.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjT⟩
        simp only [f, map_prod]
        refine Finset.prod_eq_zero hjmem ?_
        rw [heval_lin j, Polynomial.eval_prod]
        exact Finset.prod_eq_zero hjT' (by simp)
      have heval_ne : MvPolynomial.eval v (f T') ≠ 0 := by
        simp only [f, map_prod]
        rw [Finset.prod_ne_zero_iff]
        intro i hi
        have hiT' : i ∉ T'.1 := (Finset.mem_sdiff.mp hi).2
        rw [heval_lin i, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
        intro j hj
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
        exact α.injective.ne (fun h => hiT' (h ▸ hj))
      have h0 := congrArg (MvPolynomial.eval v) hβ
      rw [map_zero, map_sum, Finset.sum_eq_single T'] at h0
      · rw [smul_eq_C_mul, map_mul, eval_C] at h0
        exact (mul_eq_zero.mp h0).resolve_right heval_ne
      · intro T _ hne
        rw [smul_eq_C_mul, map_mul, eval_C, heval_zero T hne, mul_zero]
      · simp
    have hcard : Fintype.card ι = n.choose k := by
      have heq : ι ≃ (Finset.powersetCard k (Finset.univ : Finset (Fin n))) :=
        { toFun := fun T => ⟨T.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, T.2⟩⟩
          invFun := fun T => ⟨T.1, (Finset.mem_powersetCard.mp T.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin]
    have : FiniteDimensional K (projPartialSpace k A P) :=
      finiteDimensional_projPartialSpace k A P
    let fSub : ι → projPartialSpace k A P := fun T => ⟨f T, hmem T⟩
    have hlinSub : LinearIndependent K fSub :=
      hlin.of_comp (projPartialSpace k A P).subtype
    rw [← hcard]
    exact hlinSub.fintype_card_le_finrank

/-- **Appendix A.3, Sum-of-Powers Lower Bound** (`app_prelim.tex:98-99`):
if `∑_{i : Fin s} (Q i) ^ (e i) = ∏_{j : Fin n} X j` over any field `K`, with
`∀ i, (Q i).totalDegree ≤ d` and `1 ≤ d` and `6 * d ≤ n`, then
`(2 : ℝ) ^ (n / (6 * d)) / ((n : ℝ) + 1) ^ 2 ≤ s` (showing `s = 2 ^ Ω(n / d)` via `APP`
over `AlgebraicClosure K`, without restricting `|K|`). -/
theorem sum_pow_prod_X_size_lb {n s d : ℕ} (hd : 1 ≤ d) (hnd : 6 * d ≤ n)
    (Q : Fin s → MvPolynomial (Fin n) K) (e : Fin s → ℕ)
    (hQ : ∀ i, (Q i).totalDegree ≤ d)
    (heq : ∑ i : Fin s, (Q i) ^ (e i) = ∏ j : Fin n, X j) :
    (2 : ℝ) ^ (n / (6 * d)) / ((n : ℝ) + 1) ^ 2 ≤ (s : ℝ) := by
  classical
  let L := AlgebraicClosure K
  let φ : K →+* L := algebraMap K L
  let QL : Fin s → MvPolynomial (Fin n) L := fun i => map φ (Q i)
  have hQL : ∀ i, (QL i).totalDegree ≤ d := fun i => by
    refine le_trans ?_ (hQ i)
    rw [totalDegree, Finset.sup_le_iff]
    intro m hm
    rw [mem_support_iff, coeff_map] at hm
    exact le_totalDegree (mem_support_iff.mpr fun h => hm (by rw [h, map_zero]))
  have heqL : ∑ i : Fin s, (QL i) ^ (e i) = ∏ j : Fin n, (X j : MvPolynomial (Fin n) L) := by
    have hmap := congrArg (map φ) heq
    simpa [QL, map_sum, map_pow, map_prod, map_X] using hmap
  let α : Fin n ↪ L :=
    ⟨fun i => Infinite.natEmbedding L i.1,
      fun _ _ h => Fin.ext ((Infinite.natEmbedding L).injective h)⟩
  set k := n / (6 * d)
  have hk1 : 1 ≤ k := Nat.div_pos hnd (by omega)
  have hk_le : 6 * d * k ≤ n := Nat.mul_div_le n (6 * d)
  have hkn : k ≤ n := by nlinarith
  have hup := affineProjPartialDim_sum_pow_le (K := L) k (k + 1) QL e hQL
  rw [heqL, affineProjPartialDim_prod_X_eq α] at hup
  have hchoose_lb : ((n : ℝ) / (k : ℝ)) ^ k ≤ (n.choose k : ℝ) := by
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hmul : (n.choose k : ℝ) * (k.factorial : ℝ) =
        ∏ j ∈ Finset.range k, ((n - j : ℕ) : ℝ) := by
      have hnat : n.choose k * k.factorial = ∏ j ∈ Finset.range k, (n - j) := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
      exact_mod_cast hnat
    have hratio : (n.choose k : ℝ) =
        ∏ j ∈ Finset.range k, (((n - j : ℕ) : ℝ) / ((k - j : ℕ) : ℝ)) := by
      rw [Finset.prod_div_distrib, ← hmul]
      have hfac : ∏ j ∈ Finset.range k, ((k - j : ℕ) : ℝ) = (k.factorial : ℝ) := by
        have : ∏ j ∈ Finset.range k, (k - j) = k.factorial := by
          rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
        exact_mod_cast this
      rw [hfac, mul_div_cancel_right₀ _ (by positivity)]
    rw [hratio]
    calc ((n : ℝ) / (k : ℝ)) ^ k = ∏ _j ∈ Finset.range k, ((n : ℝ) / (k : ℝ)) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range k, (((n - j : ℕ) : ℝ) / ((k - j : ℕ) : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j hj => ?_
          have hjk : j < k := Finset.mem_range.mp hj
          have hkj : 0 < k - j := by omega
          have hjn : j ≤ n := by omega
          rw [div_le_div_iff₀ hkpos (by exact_mod_cast hkj)]
          rw [Nat.cast_sub hjn, Nat.cast_sub hjk.le]
          have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
          nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hchoose_ub : ((k + 1 + k * (d - 1)).choose (k + 1) : ℝ) ≤
      (3 * (d : ℝ)) ^ (k + 1) := by
    have hsum : k + 1 + k * (d - 1) = k * d + 1 := by
      have : k * (d - 1) + k = k * d := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
      omega
    rw [hsum]
    have hfac := div_exp_pow_le_factorial (k + 1)
    have hmul : ((k * d + 1).choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) ≤
        ((k * d + 1 : ℕ) : ℝ) ^ (k + 1) := by
      have hnat : (k * d + 1).choose (k + 1) * (k + 1).factorial ≤ (k * d + 1) ^ (k + 1) := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow _ _
      exact_mod_cast hnat
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hkd : ((k * d + 1 : ℕ) : ℝ) ≤ (d : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      have : k * d + 1 ≤ d * (k + 1) := by nlinarith
      exact_mod_cast this
    have hpos : (0 : ℝ) < (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by positivity
    rw [← mul_le_mul_iff_left₀ hpos]
    calc ((k * d + 1).choose (k + 1) : ℝ) * ((((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1))
        ≤ ((k * d + 1).choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) :=
          mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg _)
      _ ≤ ((k * d + 1 : ℕ) : ℝ) ^ (k + 1) := hmul
      _ ≤ ((d : ℝ) * ((k + 1 : ℕ) : ℝ)) ^ (k + 1) := pow_le_pow_left₀ (by positivity) hkd _
      _ = (Real.exp 1 * (d : ℝ)) ^ (k + 1) * ((((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)) := by
          rw [← mul_pow]; congr 1; field_simp [ne_of_gt (Real.exp_pos 1)]
      _ ≤ (3 * (d : ℝ)) ^ (k + 1) * ((((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)) := by
          gcongr
  have hupR : (n.choose k : ℝ) ≤ (s : ℝ) * ((k + 1 + k * (d - 1)).choose (k + 1) : ℝ) := by
    exact_mod_cast hup
  have hratio : (2 : ℝ) ^ k ≤ ((n : ℝ) / (k : ℝ)) ^ k / (3 * (d : ℝ)) ^ k := by
    rw [← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    have h6 : 6 * (d : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
    rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    linarith
  have h3d : 3 * (d : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    have : 3 * d ≤ n := by omega
    have h3dR : 3 * (d : ℝ) ≤ n := by exact_mod_cast this
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [div_le_iff₀ (by positivity)]
  have hchain : (2 : ℝ) ^ k * (3 * (d : ℝ)) ^ k ≤ ((n : ℝ) / (k : ℝ)) ^ k := by
    rwa [le_div_iff₀ (by positivity)] at hratio
  have h1 : (2 : ℝ) ^ k * (3 * (d : ℝ)) ^ k ≤ (s : ℝ) * ((3 * (d : ℝ)) ^ (k + 1)) := by
    calc (2 : ℝ) ^ k * (3 * (d : ℝ)) ^ k
        ≤ ((n : ℝ) / (k : ℝ)) ^ k := hchain
      _ ≤ (n.choose k : ℝ) := hchoose_lb
      _ ≤ (s : ℝ) * ((k + 1 + k * (d - 1)).choose (k + 1) : ℝ) := hupR
      _ ≤ (s : ℝ) * (3 * (d : ℝ)) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left hchoose_ub (Nat.cast_nonneg _)
  have h2 : (2 : ℝ) ^ k ≤ (s : ℝ) * (3 * (d : ℝ)) := by
    rw [pow_succ] at h1
    have hpos3 : (0 : ℝ) < (3 * (d : ℝ)) ^ k := by positivity
    nlinarith
  calc (2 : ℝ) ^ k ≤ (s : ℝ) * (3 * (d : ℝ)) := h2
    _ ≤ (s : ℝ) * ((n : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left h3d (Nat.cast_nonneg _)

end AppVsSkewP

end Papers.arxiv_2211_07691
