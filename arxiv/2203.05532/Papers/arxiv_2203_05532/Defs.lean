module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhibhav Garg, Rafael Oliveira, Akash
   Sengupta, "Robust Radical Sylvester-Gallai Theorem for Quadratics", arXiv:2203.05532,
   https://arxiv.org/abs/2203.05532. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import PaperLib.Combinatorics.Configuration.SylvesterGallai

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Quadratic Form Rank, and Conjectures (`intro.tex`, `prelim.tex`)

Formalizes the foundational objects and problem statements of `arXiv:2203.05532`:
* `Papers.arxiv_2203_05532.linearForms` (`S_1`) and `Papers.arxiv_2203_05532.quadForms` (`S_2`):
  the `K`-submodules of homogeneous polynomials of degrees `1` and `2` in `MvPolynomial σ K`.
* `Papers.arxiv_2203_05532.quadRank` (, `prelim.tex:16-20`): the decomposition
  rank `rank(Q)` of a quadratic form `Q = ∑_{i=1}^s a_i b_i` (`a_i, b_i ∈ S_1`).
* `Papers.arxiv_2203_05532.linSpaceOld` (`Lin(Q)`, , `prelim.tex:31-35`) and
  `Papers.arxiv_2203_05532.linSpace` (`\mathbb{L}(P)`, ,
  , `prelim.tex:36-52`).
* `Papers.arxiv_2203_05532.IsDeltaRadSG2Config` (, `intro.tex:84-93`):
  robust `(δ, 2)`-radical Sylvester–Gallai configurations of irreducible linear and quadratic forms.
* `Papers.arxiv_2203_05532.IsDeltaLinearSGFormConfig` and
  `Papers.arxiv_2203_05532.IsDeltaLCCFormConfig` (`sg-configs.tex:12-28`): 1-to-1 recalls of
  `PaperLib.Configuration.IsDeltaLinearSGConfig` and `PaperLib.Configuration.IsDeltaLCCConfig` on
  polynomial subspaces.
* `Papers.arxiv_2203_05532.GuptaFirstConjecture` (,
  `intro.tex:58-62`) and `Papers.arxiv_2203_05532.GuptaKDCSylvesterGallaiConjecture`
  (, `intro.tex:215-223`).
-/

public section

universe u v

namespace Papers.arxiv_2203_05532

open MvPolynomial PaperLib

section HomogeneousPieces

/-- The `K`-submodule `S_1` of homogeneous degree-`1` polynomials (linear forms, plus `0`) in
`MvPolynomial σ K` (`prelim.tex:7-10`). -/
abbrev linearForms (σ K : Type*) [CommSemiring K] : Submodule K (MvPolynomial σ K) :=
  MvPolynomial.homogeneousSubmodule σ K 1

/-- The `K`-submodule `S_2` of homogeneous degree-`2` polynomials (quadratic forms, plus `0`) in
`MvPolynomial σ K` (`prelim.tex:7-10`). -/
abbrev quadForms (σ K : Type*) [CommSemiring K] : Submodule K (MvPolynomial σ K) :=
  MvPolynomial.homogeneousSubmodule σ K 2

/-- Only `0` is simultaneously homogeneous of degree `1` and of degree `2`. -/
theorem linearForms_inf_quadForms (σ K : Type*) [CommSemiring K] :
    linearForms σ K ⊓ quadForms σ K = ⊥ := by
  rw [eq_bot_iff]
  intro P hP
  rcases hP with ⟨h1, h2⟩
  have h1' : P.IsHomogeneous 1 := h1
  have h2' : P.IsHomogeneous 2 := h2
  by_contra hne
  have hd1 := h1'.totalDegree hne
  have hd2 := h2'.totalDegree hne
  omega

/-- Product of two linear forms is a quadratic form (`S_1 · S_1 ⊆ S_2`). -/
theorem mul_mem_quadForms {σ K : Type*} [CommSemiring K] {a b : MvPolynomial σ K}
    (ha : a ∈ linearForms σ K) (hb : b ∈ linearForms σ K) :
    a * b ∈ quadForms σ K := by
  have ha' : a.IsHomogeneous 1 := ha
  have hb' : b.IsHomogeneous 1 := hb
  exact ha'.mul hb'

/-- Square of a linear form is a quadratic form. -/
theorem sq_mem_quadForms {σ K : Type*} [CommSemiring K] {a : MvPolynomial σ K}
    (ha : a ∈ linearForms σ K) :
    a ^ 2 ∈ quadForms σ K := by
  rw [sq]
  exact mul_mem_quadForms ha ha

end HomogeneousPieces

section QuadRank

/-- Predicate that `(a, b)` is an `s`-term decomposition `Q = ∑_{i=1}^s a_i b_i` of `Q` into
products of homogeneous degree-`1` polynomials (`prelim.tex:16-20`). -/
@[expose]
def IsQuadDecomp {σ K : Type*} [CommSemiring K] (Q : MvPolynomial σ K) (s : ℕ)
    (a b : Fin s → MvPolynomial σ K) : Prop :=
  (∀ i, a i ∈ linearForms σ K) ∧ (∀ i, b i ∈ linearForms σ K) ∧ Q = ∑ i, a i * b i

/-- **Definition 2.1 (Rank of a quadratic form)** (, `prelim.tex:16-20`):
`quadRank Q` is the smallest `s : ℕ` such that `Q = ∑_{i=1}^s a_i b_i` with `a_i, b_i ∈ S_1`. -/
noncomputable def quadRank {σ K : Type*} [CommSemiring K] (Q : MvPolynomial σ K) : ℕ :=
  sInf {s : ℕ | ∃ a b : Fin s → MvPolynomial σ K, IsQuadDecomp Q s a b}

private lemma exists_quadDecomp_monomial {σ K : Type*} [CommSemiring K]
    (m : σ →₀ ℕ) (hm : (m.sum fun _ e ↦ e) = 2) (c : K) :
    ∃ a b : MvPolynomial σ K,
      a ∈ linearForms σ K ∧ b ∈ linearForms σ K ∧ monomial m c = a * b := by
  classical
  have hsum_supp : ∑ x ∈ m.support, m x = 2 := hm
  have hsupp_ne : m.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hsum_supp
  rcases hsupp_ne with ⟨i, hi⟩
  have hmi_ne : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have hmi_pos : 0 < m i := Nat.pos_of_ne_zero hmi_ne
  let m' : σ →₀ ℕ := m - Finsupp.single i 1
  have hm_eq : m = Finsupp.single i 1 + m' := by
    ext k
    by_cases hki : k = i
    · subst hki
      simp only [m', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same]
      omega
    · simp [m', Finsupp.single_eq_of_ne hki]
  have hm'_sum : (m'.sum fun _ e ↦ e) = 1 := by
    have hadd : (m.sum fun _ e ↦ e) =
        ((Finsupp.single i 1).sum fun _ e ↦ e) + (m'.sum fun _ e ↦ e) := by
      rw [hm_eq, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    have hs1 : ((Finsupp.single i (1 : ℕ)).sum fun _ e ↦ e) = 1 := by simp
    omega
  have hm'_supp_sum : ∑ x ∈ m'.support, m' x = 1 := hm'_sum
  have hm'_ne : m'.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hm'_supp_sum
  rcases hm'_ne with ⟨j, hj⟩
  have hmj_ne : m' j ≠ 0 := Finsupp.mem_support_iff.mp hj
  have hmj_pos : 0 < m' j := Nat.pos_of_ne_zero hmj_ne
  have hm'_single : m' = Finsupp.single j 1 := by
    ext k
    by_cases hkj : k = j
    · have hle : m' j ≤ ∑ x ∈ m'.support, m' x :=
        Finset.single_le_sum (f := fun x ↦ m' x) (fun _ _ ↦ Nat.zero_le _) hj
      rw [hkj, Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_eq_of_ne hkj]
      by_contra hmk
      have hk_mem : k ∈ m'.support := Finsupp.mem_support_iff.mpr hmk
      have hpair : ({j, k} : Finset σ) ⊆ m'.support := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hsum_ge : ∑ z ∈ ({j, k} : Finset σ), m' z ≤ ∑ z ∈ m'.support, m' z :=
        Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ ↦ Nat.zero_le _)
      rw [Finset.sum_pair (Ne.symm hkj)] at hsum_ge
      have hmk_pos : 0 < m' k := Nat.pos_of_ne_zero hmk
      omega
  refine ⟨c • X i, X j, ?_, ?_, ?_⟩
  · exact Submodule.smul_mem _ c (isHomogeneous_X K i)
  · exact isHomogeneous_X K j
  · rw [hm_eq, hm'_single, smul_mul_assoc, X, X, monomial_mul_monomial, smul_monomial,
      smul_eq_mul, mul_one, mul_one]

/-- Every quadratic form `Q ∈ S_2` admits at least one finite bilinear decomposition, hence a
minimal decomposition achieving `quadRank Q`. -/
theorem exists_quadRank_repr {σ K : Type*} [CommSemiring K] {Q : MvPolynomial σ K}
    (hQ : Q ∈ quadForms σ K) :
    ∃ a b : Fin (quadRank Q) → MvPolynomial σ K, IsQuadDecomp Q (quadRank Q) a b := by
  classical
  have hne : {s : ℕ | ∃ a b : Fin s → MvPolynomial σ K, IsQuadDecomp Q s a b}.Nonempty := by
    have hQ' : Q.IsHomogeneous 2 := hQ
    let e := Q.support.equivFin.symm
    have hex : ∀ r : Fin Q.support.card,
        ∃ a b : MvPolynomial σ K, a ∈ linearForms σ K ∧ b ∈ linearForms σ K ∧
          monomial (e r).1 (Q.coeff (e r).1) = a * b := by
      intro r
      have hcoeff : Q.coeff (e r).1 ≠ 0 := mem_support_iff.mp (e r).2
      have hdeg : ((e r).1.sum fun _ c ↦ c) = 2 := by
        simpa [Finsupp.weight_apply, smul_eq_mul, mul_one] using hQ' hcoeff
      exact exists_quadDecomp_monomial (e r).1 hdeg (Q.coeff (e r).1)
    refine ⟨Q.support.card, fun r ↦ Classical.choose (hex r),
      fun r ↦ Classical.choose (Classical.choose_spec (hex r)),
      fun r ↦ (Classical.choose_spec (Classical.choose_spec (hex r))).1,
      fun r ↦ (Classical.choose_spec (Classical.choose_spec (hex r))).2.1, ?_⟩
    have hsum_eq : ∑ r : Fin Q.support.card,
        (Classical.choose (hex r)) * (Classical.choose (Classical.choose_spec (hex r))) =
        ∑ r : Fin Q.support.card, monomial (e r).1 (Q.coeff (e r).1) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact (Classical.choose_spec (Classical.choose_spec (hex r))).2.2.symm
    rw [hsum_eq]
    conv_lhs => rw [Q.as_sum]
    rw [← Finset.sum_coe_sort Q.support]
    exact (Equiv.sum_comp e fun x ↦ monomial x.1 (Q.coeff x.1)).symm
  exact Nat.sInf_mem hne

/-- Any `r`-term bilinear representation of `Q` upper-bounds `quadRank Q`. -/
theorem quadRank_le_of_repr {σ K : Type*} [CommSemiring K] {Q : MvPolynomial σ K} {r : ℕ}
    {a b : Fin r → MvPolynomial σ K} (h : IsQuadDecomp Q r a b) :
    quadRank Q ≤ r :=
  Nat.sInf_le ⟨a, b, h⟩

/-- The zero polynomial has quadratic rank `0`. -/
@[simp]
theorem quadRank_zero {σ K : Type*} [CommSemiring K] :
    quadRank (0 : MvPolynomial σ K) = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact quadRank_le_of_repr (a := Fin.elim0) (b := Fin.elim0)
    ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp⟩

/-- A quadratic form `Q ∈ S_2` has `quadRank Q = 0` if and only if `Q = 0`. -/
theorem quadRank_eq_zero_iff {σ K : Type*} [CommSemiring K] {Q : MvPolynomial σ K}
    (hQ : Q ∈ quadForms σ K) :
    quadRank Q = 0 ↔ Q = 0 := by
  constructor
  · intro h0
    rcases exists_quadRank_repr hQ with ⟨a, b, -, -, hsum⟩
    rw [hsum]
    revert a b
    rw [h0]
    intro a b _
    simp
  · rintro rfl
    exact quadRank_zero

/-- Negating a quadratic form preserves `quadRank`. -/
@[simp]
theorem quadRank_neg {σ K : Type*} [CommRing K] (Q : MvPolynomial σ K) :
    quadRank (-Q) = quadRank Q := by
  have hle : ∀ P : MvPolynomial σ K, P ∈ quadForms σ K → quadRank (-P) ≤ quadRank P := by
    intro P hP
    rcases exists_quadRank_repr hP with ⟨a, b, ha, hb, hsum⟩
    refine quadRank_le_of_repr (a := fun i ↦ -a i) (b := b)
      ⟨fun i ↦ Submodule.neg_mem _ (ha i), hb, ?_⟩
    conv_lhs => rw [hsum]
    simp [Finset.sum_neg_distrib]
  by_cases hQ : Q ∈ quadForms σ K
  · exact le_antisymm (hle Q hQ) (by simpa using hle (-Q) (Submodule.neg_mem _ hQ))
  · have hnot1 : ¬ ∃ s a b, IsQuadDecomp Q s a b := by
      rintro ⟨s, a, b, ha, hb, rfl⟩
      exact hQ (Submodule.sum_mem _ fun i _ ↦ mul_mem_quadForms (ha i) (hb i))
    have hnot2 : ¬ ∃ s a b, IsQuadDecomp (-Q) s a b := by
      rintro ⟨s, a, b, ha, hb, hsum⟩
      apply hQ
      have hneg : -Q ∈ quadForms σ K := by
        rw [hsum]
        exact Submodule.sum_mem _ fun i _ ↦ mul_mem_quadForms (ha i) (hb i)
      simpa using Submodule.neg_mem _ hneg
    have hemp1 : {s : ℕ | ∃ a b : Fin s → MvPolynomial σ K, IsQuadDecomp Q s a b} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨a, b, h⟩ ↦ hnot1 ⟨s, a, b, h⟩
    have hemp2 : {s : ℕ | ∃ a b : Fin s → MvPolynomial σ K, IsQuadDecomp (-Q) s a b} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨a, b, h⟩ ↦ hnot2 ⟨s, a, b, h⟩
    simp [quadRank, hemp1, hemp2]

/-- Subadditivity of `quadRank` on quadratic forms `P, Q ∈ S_2`. -/
theorem quadRank_add_le {σ K : Type*} [CommSemiring K] {P Q : MvPolynomial σ K}
    (hP : P ∈ quadForms σ K) (hQ : Q ∈ quadForms σ K) :
    quadRank (P + Q) ≤ quadRank P + quadRank Q := by
  rcases exists_quadRank_repr hP with ⟨a₁, b₁, ha₁, hb₁, hP_eq⟩
  rcases exists_quadRank_repr hQ with ⟨a₂, b₂, ha₂, hb₂, hQ_eq⟩
  refine quadRank_le_of_repr (a := Fin.append a₁ a₂) (b := Fin.append b₁ b₂) ⟨?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simpa [Fin.append_left] using ha₁ j
    · simpa [Fin.append_right] using ha₂ j
  · intro i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simpa [Fin.append_left] using hb₁ j
    · simpa [Fin.append_right] using hb₂ j
  · rw [Fin.sum_univ_add]
    conv_lhs => rw [hP_eq, hQ_eq]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
    · simp [Fin.append_left]
    · simp [Fin.append_right]

/-- Triangle inequality for `quadRank (P - Q)` on quadratic forms `P, Q ∈ S_2`. -/
theorem quadRank_sub_le {σ K : Type*} [CommRing K] {P Q : MvPolynomial σ K}
    (hP : P ∈ quadForms σ K) (hQ : Q ∈ quadForms σ K) :
    quadRank (P - Q) ≤ quadRank P + quadRank Q := by
  rw [sub_eq_add_neg, ← quadRank_neg Q]
  exact quadRank_add_le hP (Submodule.neg_mem _ hQ)

/-- Scaling a quadratic form by `c : K` does not increase `quadRank`. -/
theorem quadRank_smul_le {σ K : Type*} [CommSemiring K] (c : K) {Q : MvPolynomial σ K}
    (hQ : Q ∈ quadForms σ K) :
    quadRank (c • Q) ≤ quadRank Q := by
  rcases exists_quadRank_repr hQ with ⟨a, b, ha, hb, hQ_eq⟩
  refine quadRank_le_of_repr (a := fun i ↦ c • a i) (b := b)
    ⟨fun i ↦ Submodule.smul_mem _ c (ha i), hb, ?_⟩
  conv_lhs => rw [hQ_eq]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ (smul_mul_assoc c (a i) (b i)).symm

/-- Nonzero scalar multiplication preserves `quadRank` over a field. -/
theorem quadRank_smul {σ K : Type*} [Field K] {c : K} (hc : c ≠ 0) {Q : MvPolynomial σ K}
    (hQ : Q ∈ quadForms σ K) :
    quadRank (c • Q) = quadRank Q := by
  refine le_antisymm (quadRank_smul_le c hQ) ?_
  have h1 := quadRank_smul_le c⁻¹ (Submodule.smul_mem _ c hQ)
  rwa [inv_smul_smul₀ hc] at h1

/-- Product of two linear forms has `quadRank` at most `1`. -/
theorem quadRank_mul_le_one {σ K : Type*} [CommSemiring K] {a b : MvPolynomial σ K}
    (ha : a ∈ linearForms σ K) (hb : b ∈ linearForms σ K) :
    quadRank (a * b) ≤ 1 :=
  quadRank_le_of_repr (a := fun _ : Fin 1 ↦ a) (b := fun _ : Fin 1 ↦ b)
    ⟨fun _ ↦ ha, fun _ ↦ hb, by simp⟩

/-- A quadratic form `Q ∈ S_2` has `quadRank Q = 1` iff `Q ≠ 0` and `Q = a * b` for `a, b ∈ S_1`. -/
theorem quadRank_eq_one_iff {σ K : Type*} [CommSemiring K] {Q : MvPolynomial σ K}
    (hQ : Q ∈ quadForms σ K) :
    quadRank Q = 1 ↔ Q ≠ 0 ∧ ∃ a ∈ linearForms σ K, ∃ b ∈ linearForms σ K, Q = a * b := by
  constructor
  · intro h1
    have hne : Q ≠ 0 := by
      rintro rfl
      simp at h1
    rcases exists_quadRank_repr hQ with ⟨a, b, ha, hb, hsum⟩
    revert a b
    rw [h1]
    intro a b ha hb hsum
    exact ⟨hne, a 0, ha 0, b 0, hb 0, by simpa using hsum⟩
  · rintro ⟨hne, a, ha, b, hb, rfl⟩
    have hle : quadRank (a * b) ≤ 1 := quadRank_mul_le_one ha hb
    have hne0 : quadRank (a * b) ≠ 0 := fun h0 ↦ hne ((quadRank_eq_zero_iff hQ).mp h0)
    omega

private lemma not_isUnit_of_mem_linearForms {σ K : Type*} [CommSemiring K] [Nontrivial K]
    {a : MvPolynomial σ K} (ha : a ∈ linearForms σ K) : ¬ IsUnit a := by
  rintro ⟨u, rfl⟩
  have ha' : (u : MvPolynomial σ K).IsHomogeneous 1 := ha
  have hc0 : constantCoeff (u : MvPolynomial σ K) = 0 := by
    rw [constantCoeff_eq]
    by_contra hne
    have hdeg := ha' hne
    simp at hdeg
  have hmul : constantCoeff ((u : MvPolynomial σ K) * ((u⁻¹ : (MvPolynomial σ K)ˣ) :
      MvPolynomial σ K)) = 1 := by
    rw [Units.mul_inv, map_one]
  rw [map_mul, hc0, zero_mul] at hmul
  exact zero_ne_one hmul

/-- Any irreducible quadratic form `Q ∈ S_2` over a field `K` has `2 ≤ quadRank Q`. -/
theorem two_le_quadRank_of_irreducible {σ K : Type*} [Field K] {Q : MvPolynomial σ K}
    (hQ : Q ∈ quadForms σ K) (hirr : Irreducible Q) :
    2 ≤ quadRank Q := by
  by_contra hlt
  have hle1 : quadRank Q ≤ 1 := by omega
  rcases Nat.eq_zero_or_pos (quadRank Q) with h0 | hpos
  · exact hirr.ne_zero ((quadRank_eq_zero_iff hQ).mp h0)
  · have h1 : quadRank Q = 1 := by omega
    rcases (quadRank_eq_one_iff hQ).mp h1 with ⟨-, a, ha, b, hb, rfl⟩
    rcases hirr.isUnit_or_isUnit rfl with hua | hub
    · exact not_isUnit_of_mem_linearForms ha hua
    · exact not_isUnit_of_mem_linearForms hb hub

end QuadRank

section LinearSpacesOfForms

/-- **Definition 2.3 (`Lin(Q)`)** (, `prelim.tex:31-35, 45-46`):
The intrinsic space `Lin(Q) ⊆ S_1` of linear forms associated with a quadratic form `Q`, defined as
the intersection of all subspaces `U ≤ S_1` whose generated `K`-subalgebra `K[U]` contains `Q`.
In `Prelims.lean` we prove that `linSpaceOld Q` equals `span{a_1, ..., a_s, b_1, ..., b_s}` for
every minimal representation `Q = ∑_{i=1}^s a_i b_i` (`s = quadRank Q`). -/
noncomputable def linSpaceOld {σ K : Type*} [CommSemiring K] (Q : MvPolynomial σ K) :
    Submodule K (MvPolynomial σ K) :=
  sInf {U : Submodule K (MvPolynomial σ K) |
    U ≤ linearForms σ K ∧ Q ∈ Algebra.adjoin K (U : Set (MvPolynomial σ K))}

/-- `Lin(Q)` is always a subspace of `S_1` (`linearForms σ K`). -/
theorem linSpaceOld_le_linearForms {σ K : Type*} [CommSemiring K] {Q : MvPolynomial σ K}
    (hQ : Q ∈ quadForms σ K) :
    linSpaceOld Q ≤ linearForms σ K := by
  refine sInf_le ⟨le_rfl, ?_⟩
  rcases exists_quadRank_repr hQ with ⟨a, b, ha, hb, hQ_eq⟩
  rw [hQ_eq]
  exact Subalgebra.sum_mem _ fun i _ ↦
    Subalgebra.mul_mem _ (Algebra.subset_adjoin (ha i)) (Algebra.subset_adjoin (hb i))

/-- If `U ≤ S_1` and `Q ∈ K[U]`, then `Lin(Q) ≤ U`. -/
theorem linSpaceOld_le_of_mem_adjoin {σ K : Type*} [CommSemiring K] {Q : MvPolynomial σ K}
    {U : Submodule K (MvPolynomial σ K)} (hU : U ≤ linearForms σ K)
    (hQ : Q ∈ Algebra.adjoin K (U : Set (MvPolynomial σ K))) :
    linSpaceOld Q ≤ U :=
  sInf_le ⟨hU, hQ⟩

/-- Greatest-lower-bound characterization of `W ≤ Lin(Q)`. -/
theorem le_linSpaceOld_iff {σ K : Type*} [CommSemiring K] {Q : MvPolynomial σ K}
    {W : Submodule K (MvPolynomial σ K)} :
    W ≤ linSpaceOld Q ↔
      ∀ U : Submodule K (MvPolynomial σ K),
        U ≤ linearForms σ K → Q ∈ Algebra.adjoin K (U : Set (MvPolynomial σ K)) → W ≤ U := by
  simp [linSpaceOld]

/-- `Lin(0) = ⊥`. -/
@[simp]
theorem linSpaceOld_zero {σ K : Type*} [CommSemiring K] :
    linSpaceOld (0 : MvPolynomial σ K) = ⊥ := by
  rw [eq_bot_iff]
  exact linSpaceOld_le_of_mem_adjoin bot_le (Subalgebra.zero_mem _)

/-- **Definitions 2.3 & 2.4 (`\mathbb{L}(P)`)** (, ,
`prelim.tex:36-52`):
For a quadratic form `Q ∈ S_2` of rank `s = quadRank Q`, `\mathbb{L}(Q)` is `span_K{Q}` when
`5 ≤ s` and `Lin(Q)` when `s ≤ 4`; for a linear form `ℓ ∈ S_1`, `\mathbb{L}(ℓ) = span_K{ℓ}`. -/
noncomputable def linSpace {σ K : Type*} [CommSemiring K] (P : MvPolynomial σ K) :
    Submodule K (MvPolynomial σ K) := by
  classical
  exact if P ∈ quadForms σ K then
    if 5 ≤ quadRank P then Submodule.span K {P} else linSpaceOld P
  else
    Submodule.span K {P}

/-- On `S_2`, `linSpace Q` equals `span_K{Q}` when `5 ≤ quadRank Q` and `linSpaceOld Q`
otherwise. -/
theorem linSpace_of_mem_quadForms {σ K : Type*} [CommSemiring K] {Q : MvPolynomial σ K}
    (hQ : Q ∈ quadForms σ K) :
    linSpace Q = if 5 ≤ quadRank Q then Submodule.span K {Q} else linSpaceOld Q := by
  classical
  change (if Q ∈ quadForms σ K then _ else _) = _
  split_ifs <;> rfl

/-- On `S_1`, `linSpace ℓ` equals `span_K{ℓ}` (, `prelim.tex:49-52`). -/
theorem linSpace_of_mem_linearForms {σ K : Type*} [CommSemiring K] {ℓ : MvPolynomial σ K}
    (hℓ : ℓ ∈ linearForms σ K) :
    linSpace ℓ = Submodule.span K {ℓ} := by
  classical
  change (if ℓ ∈ quadForms σ K then _ else _) = _
  by_cases hQ : ℓ ∈ quadForms σ K
  · have h0 : ℓ = 0 := by
      have hmem : ℓ ∈ linearForms σ K ⊓ quadForms σ K := ⟨hℓ, hQ⟩
      rwa [linearForms_inf_quadForms, Submodule.mem_bot] at hmem
    subst h0
    split_ifs <;> simp
  · split_ifs
    rfl

end LinearSpacesOfForms

section ConfigurationsAndConjectures

/-- **Definition 1.2 (`(δ, 2)`-rad-SG configurations)** (,
`intro.tex:84-93`):
A finite set `F` of polynomials in `MvPolynomial σ K` is a `(δ, 2)`-rad-SG configuration if
`0 < δ ≤ 1`, every `f ∈ F` is irreducible and homogeneous of degree `1` or `2` (`F ⊆ S_1 ∪ S_2`),
distinct elements satisfy `f ∉ Ideal.span {g}`, and for every `f ∈ F` there exists a subset
`S ⊆ F \ {f}` of size at least `δ * (F.card - 1)` such that for every `g ∈ S` the radical
`(Ideal.span {f, g}).radical` contains a third distinct element `h ∈ F \ {f, g}` (equivalently
`|(Ideal.span {f, g}).radical ∩ F| ≥ 3`). -/
def IsDeltaRadSG2Config {σ K : Type*} [CommRing K] (δ : ℝ)
    (F : Finset (MvPolynomial σ K)) : Prop :=
  0 < δ ∧ δ ≤ 1 ∧
  (∀ f ∈ F, Irreducible f) ∧
  (∀ f ∈ F, f ∈ linearForms σ K ∨ f ∈ quadForms σ K) ∧
  (∀ f ∈ F, ∀ g ∈ F, f ≠ g → f ∉ Ideal.span ({g} : Set (MvPolynomial σ K))) ∧
  (∀ f ∈ F, ∃ S ⊆ F, f ∉ S ∧ δ * ((F.card : ℝ) - 1) ≤ (S.card : ℝ) ∧
    ∀ g ∈ S, ∃ h ∈ F, h ≠ f ∧ h ≠ g ∧
      h ∈ (Ideal.span ({f, g} : Set (MvPolynomial σ K))).radical)

/-- Explicit unfolding of `IsDeltaRadSG2Config` into its defining conjunction. -/
theorem isDeltaRadSG2Config_iff {σ K : Type*} [CommRing K] {δ : ℝ}
    {F : Finset (MvPolynomial σ K)} :
    IsDeltaRadSG2Config δ F ↔
      0 < δ ∧ δ ≤ 1 ∧
      (∀ f ∈ F, Irreducible f) ∧
      (∀ f ∈ F, f ∈ linearForms σ K ∨ f ∈ quadForms σ K) ∧
      (∀ f ∈ F, ∀ g ∈ F, f ≠ g → f ∉ Ideal.span ({g} : Set (MvPolynomial σ K))) ∧
      (∀ f ∈ F, ∃ S ⊆ F, f ∉ S ∧ δ * ((F.card : ℝ) - 1) ≤ (S.card : ℝ) ∧
        ∀ g ∈ S, ∃ h ∈ F, h ≠ f ∧ h ≠ g ∧
          h ∈ (Ideal.span ({f, g} : Set (MvPolynomial σ K))).radical) :=
  Iff.rfl

/-- Equivalence between existence of a third configuration element `h ∈ F \ {f, g}` in
`√(f, g)` and the cardinality formulation `|√(f, g) ∩ F| ≥
  3` of `intro.tex:91` for `f ≠ g` in `F`. -/
theorem exists_third_mem_radical_iff_three_le_card {σ K : Type*} [CommRing K]
    {F : Finset (MvPolynomial σ K)} {f g : MvPolynomial σ K}
    (hf : f ∈ F) (hg : g ∈ F) (hfg : f ≠ g)
    (I : Ideal (MvPolynomial σ K)) [DecidablePred (· ∈ I.radical)]
    (hfI : f ∈ I.radical) (hgI : g ∈ I.radical) :
    (∃ h ∈ F, h ≠ f ∧ h ≠ g ∧ h ∈ I.radical) ↔
      3 ≤ (F.filter (· ∈ I.radical)).card := by
  classical
  constructor
  · rintro ⟨h, hhF, hhf, hhg, hhI⟩
    have hsub : ({f, g, h} : Finset (MvPolynomial σ K)) ⊆ F.filter (· ∈ I.radical) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hf, hfI⟩
      · exact Finset.mem_filter.mpr ⟨hg, hgI⟩
      · exact Finset.mem_filter.mpr ⟨hhF, hhI⟩
    have hcard3 : ({f, g, h} : Finset (MvPolynomial σ K)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hhg.symm]
      · simp [hfg, hhf.symm]
    exact hcard3 ▸ Finset.card_le_card hsub
  · intro hcard
    have hpair : ({f, g} : Finset (MvPolynomial σ K)).card = 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_singleton]
      simp [hfg]
    have hnot_sub : ¬ F.filter (· ∈ I.radical) ⊆ {f, g} := by
      intro hsub
      have hle := Finset.card_le_card hsub
      omega
    rcases Finset.not_subset.mp hnot_sub with ⟨h, hh_filt, hh_not⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh_not
    exact ⟨h, (Finset.mem_filter.mp hh_filt).1, hh_not.1, hh_not.2,
      (Finset.mem_filter.mp hh_filt).2⟩

/-- 1-to-1 paper recall of `δ`-linear Sylvester–Gallai configurations (`sg-configs.tex:12-15`),
instantiating `PaperLib.Configuration.IsDeltaLinearSGConfig`. -/
abbrev IsDeltaLinearSGFormConfig (K : Type u) [Field K] {E : Type v} [AddCommGroup E]
    [Module K E] (δ : ℝ) (F : Finset E) : Prop :=
  PaperLib.Configuration.IsDeltaLinearSGConfig K δ F

/-- 1-to-1 paper recall of `δ`-LCC configurations (`sg-configs.tex:25-28`), instantiating
`PaperLib.Configuration.IsDeltaLCCConfig`. -/
abbrev IsDeltaLCCFormConfig (K : Type u) [Field K] {E : Type v} [AddCommGroup E]
    [Module K E] {m : ℕ} (δ : ℝ) (x : Fin m → E) : Prop :=
  PaperLib.Configuration.IsDeltaLCCConfig K δ x

/-- **Conjecture 1.1 (Gupta's Radical Sylvester–Gallai Conjecture, Conjecture 29 of [Gup14])**
(, `intro.tex:58-62`):
For every degree bound `d ≥ 1`, there is a constant `C` depending only on `d` such that any finite
pairwise non-associated family `F` of irreducible homogeneous polynomials of degree at most `d` in
`K[x_1, ..., x_n]` satisfying the exact radical Sylvester–Gallai property (`∀ Q_1 ≠ Q_2 ∈ F`,
`∃ Q_3 ∈ F \ {Q_1, Q_2}` with `Q_3 ∈ √(Q_1, Q_2)`) generates a `K`-subalgebra of transcendence
degree at most `C`. -/
def GuptaFirstConjecture (K : Type u) [Field K] : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ C : ℕ, ∀ (n : ℕ) (F : Finset (MvPolynomial (Fin n) K)),
    (∀ Q ∈ F, Irreducible Q ∧ ∃ e ≤ d, MvPolynomial.IsHomogeneous Q e) →
    (∀ Q₁ ∈ F, ∀ Q₂ ∈ F, Q₁ ≠ Q₂ → Q₁ ∉ Ideal.span ({Q₂} : Set (MvPolynomial (Fin n) K))) →
    (∀ Q₁ ∈ F, ∀ Q₂ ∈ F, Q₁ ≠ Q₂ →
      ∃ Q₃ ∈ F, Q₃ ≠ Q₁ ∧ Q₃ ≠ Q₂ ∧
        Q₃ ∈ (Ideal.span ({Q₁, Q₂} : Set (MvPolynomial (Fin n) K))).radical) →
    Algebra.trdeg K (Algebra.adjoin K (F : Set (MvPolynomial (Fin n) K))) ≤ (C : Cardinal)

/-- Explicit characterization of `GuptaFirstConjecture`. -/
theorem guptaFirstConjecture_iff (K : Type u) [Field K] :
    GuptaFirstConjecture K ↔
      ∀ d : ℕ, 1 ≤ d → ∃ C : ℕ, ∀ (n : ℕ) (F : Finset (MvPolynomial (Fin n) K)),
        (∀ Q ∈ F, Irreducible Q ∧ ∃ e ≤ d, MvPolynomial.IsHomogeneous Q e) →
        (∀ Q₁ ∈ F, ∀ Q₂ ∈ F, Q₁ ≠ Q₂ →
          Q₁ ∉ Ideal.span ({Q₂} : Set (MvPolynomial (Fin n) K))) →
        (∀ Q₁ ∈ F, ∀ Q₂ ∈ F, Q₁ ≠ Q₂ →
          ∃ Q₃ ∈ F, Q₃ ≠ Q₁ ∧ Q₃ ≠ Q₂ ∧
            Q₃ ∈ (Ideal.span ({Q₁, Q₂} : Set (MvPolynomial (Fin n) K))).radical) →
        Algebra.trdeg K (Algebra.adjoin K (F : Set (MvPolynomial (Fin n) K))) ≤ (C : Cardinal) :=
  Iff.rfl

/-- **Conjecture 1.5 (`(k, d, c)`-Sylvester–Gallai Conjecture, Conjecture 1 of [Gup14])**
(, `intro.tex:215-223`):
For all `k ≥ 2`, `d ≥ 1`, and `c ≥ 1`, there exists a bound `C` depending only on `(k, d, c)` such
that for any `k` finite sets `F_0, ..., F_{k-1}` of irreducible polynomials of total degree at most
`d` in `K[x_1, ..., x_n]` whose principal ideals have empty `k`-fold intersection and such that for
every index `r : Fin k` and every choice of `Q : {i : Fin k // i ≠ r} → K[x_1, ..., x_n]` with
`Q i ∈ F_i`, there exist `P : Fin c → K[x_1, ..., x_n]` in `F_r` with
`∏ j, P j ∈ √(Ideal.span (Set.range Q))`, the transcendence degree of `⋃_i F_i` over `K` is at most
`C`. -/
def GuptaKDCSylvesterGallaiConjecture (K : Type u) [Field K] : Prop :=
  ∀ (k d c : ℕ), 2 ≤ k → 1 ≤ d → 1 ≤ c →
    ∃ C : ℕ, ∀ (n : ℕ) (F : Fin k → Finset (MvPolynomial (Fin n) K)),
      (∀ (i : Fin k), ∀ Q ∈ F i, Irreducible Q ∧ Q.totalDegree ≤ d) →
      (∀ (i j : Fin k), ∀ f ∈ F i, ∀ g ∈ F j,
        Ideal.span ({f} : Set (MvPolynomial (Fin n) K)) =
          Ideal.span ({g} : Set (MvPolynomial (Fin n) K)) → f = g) →
      (⋂ i : Fin k, (F i : Set (MvPolynomial (Fin n) K))) = ∅ →
      (∀ (r : Fin k) (Q : {i : Fin k // i ≠ r} → MvPolynomial (Fin n) K),
        (∀ i, Q i ∈ F i.1) →
        ∃ P : Fin c → MvPolynomial (Fin n) K, (∀ j, P j ∈ F r) ∧
          (∏ j, P j) ∈ (Ideal.span (Set.range Q)).radical) →
      Algebra.trdeg K (Algebra.adjoin K (⋃ i : Fin k, (F i : Set (MvPolynomial (Fin n) K)))) ≤
        (C : Cardinal)

/-- Explicit characterization of `GuptaKDCSylvesterGallaiConjecture`. -/
theorem guptaKDCSylvesterGallaiConjecture_iff (K : Type u) [Field K] :
    GuptaKDCSylvesterGallaiConjecture K ↔
      ∀ (k d c : ℕ), 2 ≤ k → 1 ≤ d → 1 ≤ c →
        ∃ C : ℕ, ∀ (n : ℕ) (F : Fin k → Finset (MvPolynomial (Fin n) K)),
          (∀ (i : Fin k), ∀ Q ∈ F i, Irreducible Q ∧ Q.totalDegree ≤ d) →
          (∀ (i j : Fin k), ∀ f ∈ F i, ∀ g ∈ F j,
            Ideal.span ({f} : Set (MvPolynomial (Fin n) K)) =
              Ideal.span ({g} : Set (MvPolynomial (Fin n) K)) → f = g) →
          (⋂ i : Fin k, (F i : Set (MvPolynomial (Fin n) K))) = ∅ →
          (∀ (r : Fin k) (Q : {i : Fin k // i ≠ r} → MvPolynomial (Fin n) K),
            (∀ i, Q i ∈ F i.1) →
            ∃ P : Fin c → MvPolynomial (Fin n) K, (∀ j, P j ∈ F r) ∧
              (∏ j, P j) ∈ (Ideal.span (Set.range Q)).radical) →
          Algebra.trdeg K
            (Algebra.adjoin K (⋃ i : Fin k, (F i : Set (MvPolynomial (Fin n) K)))) ≤
            (C : Cardinal) :=
  Iff.rfl

end ConfigurationsAndConjectures

end Papers.arxiv_2203_05532
