module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Gross, Tyler L. Kelly, Ran J. Tessler,
   "Mirror Symmetry for open r-spin invariants", arXiv:2203.02423,
   https://arxiv.org/abs/2203.02423. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Vanishing of the Open r-Spin Partition Polynomial

This module formalizes the polynomial vanishing argument from Section 4 of Gross, Kelly, and
Tessler, establishing under standard Lean axioms that the partition-sum polynomial
`∑ P : Finpartition (Finset.univ : Finset (Fin l)), partContrib r l P` in `MvPolynomial (Fin l) ℚ`
vanishes identically for every `r : ℕ` and `l ≥ 2`.

The proof proceeds in five steps:
1. Direct cancellation for `l = 2` (`partContribSum_two`).
2. Total-degree bound `(partContribSum r l).totalDegree ≤ l - 1` (`totalDegree_partContribSum_le`).
3. Vanishing of any `l`-variable polynomial of total degree `< l` whose restriction to every
   coordinate hyperplane `X m = 0` vanishes (`mvPolynomial_eq_zero_of_totalDegree_lt_of_eval_zero`).
4. Invariance of `partContribSum r l` under permutations of `Fin l` (`partContribSum_rename`).
5. Last-element deletion recursion `deleteLast` relating `evalLastZero (partContribSum r (l + 1))`
   to `(l - 1) * partContribSum r l` (`partContribSum_eval_last_zero`), yielding
   `partContribSum_eq_zero` by induction on `l`.
-/

public section

namespace Papers.arxiv_2203_02423

open scoped BigOperators

/-- Polynomial contribution of a set partition `P` of `Fin l` to the open `r`-spin partition sum
in the shifted twist variables `X i = r - a_i`. -/
@[expose] noncomputable def partContrib (r l : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin l))) : MvPolynomial (Fin l) ℚ :=
  (-1 : MvPolynomial (Fin l) ℚ) ^ (P.parts.card - 1) *
    (∏ j ∈ Finset.range (P.parts.card - 1),
      (MvPolynomial.C (((j + 1) * r + 1 : ℚ)) - ∑ i : Fin l, MvPolynomial.X i)) *
    (∏ Q ∈ P.parts, ∏ i ∈ Finset.range (Q.card - 1),
      (MvPolynomial.C ((r + i + 1 : ℚ)) - ∑ m ∈ Q, MvPolynomial.X m))

/-- Definitional unfolding lemma for `partContrib`. -/
theorem partContrib_def (r l : ℕ) (P : Finpartition (Finset.univ : Finset (Fin l))) :
    partContrib r l P =
      (-1 : MvPolynomial (Fin l) ℚ) ^ (P.parts.card - 1) *
        (∏ j ∈ Finset.range (P.parts.card - 1),
          (MvPolynomial.C (((j + 1) * r + 1 : ℚ)) - ∑ i : Fin l, MvPolynomial.X i)) *
        (∏ Q ∈ P.parts, ∏ i ∈ Finset.range (Q.card - 1),
          (MvPolynomial.C ((r + i + 1 : ℚ)) - ∑ m ∈ Q, MvPolynomial.X m)) :=
  rfl

/-- Sum of `partContrib r l P` over all set partitions `P` of `Fin l`. -/
@[expose] noncomputable def partContribSum (r l : ℕ) : MvPolynomial (Fin l) ℚ :=
  ∑ P : Finpartition (Finset.univ : Finset (Fin l)), partContrib r l P

/-- Definitional unfolding lemma for `partContribSum`. -/
theorem partContribSum_def (r l : ℕ) :
    partContribSum r l =
      ∑ P : Finpartition (Finset.univ : Finset (Fin l)), partContrib r l P :=
  rfl

/-! ### Step 1: Base case `l = 2` -/

private lemma finpartition_fin2_eq_indiscrete_or_bot
    (P : Finpartition (Finset.univ : Finset (Fin 2))) :
    P = Finpartition.indiscrete (by decide : (Finset.univ : Finset (Fin 2)) ≠ ∅) ∨ P = ⊥ := by
  have hpos : 1 ≤ P.parts.card :=
    Finset.one_le_card.mpr (P.parts_nonempty (by decide))
  have hle : P.parts.card ≤ 2 := by
    simpa using P.card_parts_le_card
  rcases Nat.eq_or_lt_of_le hpos with h1 | hgt1
  · left
    obtain ⟨Q, hQ⟩ := Finset.card_eq_one.mp h1.symm
    have hQu : Q = Finset.univ := by
      have := P.sup_parts
      rw [hQ, Finset.sup_singleton] at this
      exact this
    ext S
    simp [Finpartition.indiscrete, hQ, hQu]
  · right
    have h2 : P.parts.card = 2 := by omega
    have hsingle : ∀ x : Fin 2, ({x} : Finset (Fin 2)) ∈ P.parts := by
      intro x
      have hxmem : P.part x ∈ P.parts := P.part_mem.mpr (Finset.mem_univ x)
      have hxne : (P.part x).Nonempty := P.nonempty_of_mem_parts hxmem
      have hxle : (P.part x).card ≤ 2 := by
        simpa using Finset.card_le_univ (P.part x)
      have hxne2 : (P.part x).card ≠ 2 := by
        intro hcard2
        have hxu : P.part x = Finset.univ :=
          Finset.eq_univ_of_card (P.part x) (by simpa using hcard2)
        have huniv : (Finset.univ : Finset (Fin 2)) ∈ P.parts := by
          convert hxmem
          exact hxu.symm
        have hsub : P.parts ⊆ {Finset.univ} := by
          intro T hT
          rw [Finset.mem_singleton]
          by_contra hne
          have hdisj : Disjoint T Finset.univ := P.disjoint hT huniv hne
          rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_univ] at hdisj
          exact P.ne_empty hT hdisj
        have hcard1 := Finset.card_le_card hsub
        simp [h2] at hcard1
      have hx1 : (P.part x).card = 1 := by
        have : 1 ≤ (P.part x).card := Finset.one_le_card.mpr hxne
        omega
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hx1
      have hxy : x = y := by
        have := P.mem_part_self.mpr (Finset.mem_univ x)
        rw [hy, Finset.mem_singleton] at this
        exact this
      rw [hy, ← hxy] at hxmem
      exact hxmem
    have hsub : (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts ⊆ P.parts := by
      intro S hS
      rw [Finpartition.mem_bot_iff] at hS
      obtain ⟨x, -, rfl⟩ := hS
      exact hsingle x
    have heq : (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts = P.parts :=
      Finset.eq_of_subset_of_card_le hsub (by simp [h2])
    exact Finpartition.ext heq.symm

/-- For `l = 2`, the two partitions `{0, 1}` and `{{0}, {1}}` cancel identically. -/
theorem partContribSum_two (r : ℕ) : partContribSum r 2 = 0 := by
  let P₁ : Finpartition (Finset.univ : Finset (Fin 2)) :=
    Finpartition.indiscrete (by decide : (Finset.univ : Finset (Fin 2)) ≠ ∅)
  let P₂ : Finpartition (Finset.univ : Finset (Fin 2)) := ⊥
  have hne : P₁ ≠ P₂ := by
    intro h
    have hc := congrArg (fun P ↦ P.parts.card) h
    simp [P₁, P₂] at hc
  have huniv : (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 2)))) = {P₁, P₂} := by
    ext P
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact finpartition_fin2_eq_indiscrete_or_bot P
  have h1 : partContrib r 2 P₁ =
      MvPolynomial.C ((r + 1 : ℚ)) - (MvPolynomial.X 0 + MvPolynomial.X 1) := by
    simp [partContrib, P₁, Fin.sum_univ_two]
  have h2 : partContrib r 2 P₂ =
      -(MvPolynomial.C ((r + 1 : ℚ)) - (MvPolynomial.X 0 + MvPolynomial.X 1)) := by
    simp [partContrib, P₂, Finpartition.parts_bot, Fin.sum_univ_two]
  unfold partContribSum
  rw [huniv, Finset.sum_pair hne, h1, h2]
  ring

/-! ### Step 2: Total-degree bound -/

private lemma totalDegree_C_sub_sum_le {l : ℕ} (c : ℚ) (s : Finset (Fin l)) :
    (MvPolynomial.C c - ∑ i ∈ s, MvPolynomial.X i).totalDegree ≤ 1 := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_neg]
  simp only [Nat.zero_le, sup_of_le_right]
  refine (MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_)
  exact (MvPolynomial.totalDegree_X i).le

/-- Each partition summand `partContrib r l P` has total degree at most `l - 1` for `1 ≤ l`. -/
theorem totalDegree_partContrib_le {r l : ℕ} (hl : 1 ≤ l)
    (P : Finpartition (Finset.univ : Finset (Fin l))) :
    (partContrib r l P).totalDegree ≤ l - 1 := by
  unfold partContrib
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
  have hdeg1 : ((-1 : MvPolynomial (Fin l) ℚ) ^ (P.parts.card - 1)).totalDegree ≤ 0 := by
    have hm1 : (-1 : MvPolynomial (Fin l) ℚ) = MvPolynomial.C (-1) := by simp
    rw [hm1]
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    simp
  have hdeg2 : (∏ j ∈ Finset.range (P.parts.card - 1),
      (MvPolynomial.C (((j + 1) * r + 1 : ℚ)) - ∑ i : Fin l, MvPolynomial.X i)).totalDegree ≤
      P.parts.card - 1 := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ ↦ totalDegree_C_sub_sum_le _ _).trans ?_
    simp
  have hdeg3 : (∏ Q ∈ P.parts, ∏ i ∈ Finset.range (Q.card - 1),
      (MvPolynomial.C ((r + i + 1 : ℚ)) - ∑ m ∈ Q, MvPolynomial.X m)).totalDegree ≤
      ∑ Q ∈ P.parts, (Q.card - 1) := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine Finset.sum_le_sum fun Q _ ↦ ?_
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ totalDegree_C_sub_sum_le _ _).trans ?_
    simp
  have hparts_pos : 1 ≤ P.parts.card := by
    refine Finset.one_le_card.mpr (P.parts_nonempty ?_)
    intro h
    have hc := congrArg Finset.card h
    simp at hc
    omega
  have hsum_parts : ∑ Q ∈ P.parts, Q.card = l := by
    simpa using P.sum_card_parts
  have hsum_sub : ∑ Q ∈ P.parts, (Q.card - 1) + P.parts.card = l := by
    have hcard : P.parts.card = ∑ _Q ∈ P.parts, 1 := by simp
    rw [hcard, ← Finset.sum_add_distrib]
    have h1 : ∀ Q ∈ P.parts, (Q.card - 1) + 1 = Q.card := fun Q hQ ↦ by
      have : 1 ≤ Q.card := Finset.one_le_card.mpr (P.nonempty_of_mem_parts hQ)
      omega
    rw [Finset.sum_congr rfl h1, hsum_parts]
  have htot : (P.parts.card - 1) + ∑ Q ∈ P.parts, (Q.card - 1) = l - 1 := by omega
  omega

/-- For `1 ≤ l`, the partition-sum polynomial `partContribSum r l` has total degree
at most `l - 1`. -/
theorem totalDegree_partContribSum_le (r : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    (partContribSum r l).totalDegree ≤ l - 1 :=
  MvPolynomial.totalDegree_finsetSum_le fun P _ ↦ totalDegree_partContrib_le hl P

/-! ### Step 3: Zero-hyperplane vanishing lemma -/

/-- Ring endomorphism of `MvPolynomial (Fin l) ℚ` evaluating `X m ↦ 0` and leaving all other
variables `X i` (`i ≠ m`) unchanged. -/
noncomputable def evalZeroAt {l : ℕ} (m : Fin l) :
    MvPolynomial (Fin l) ℚ →+* MvPolynomial (Fin l) ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i ↦ if i = m then 0 else MvPolynomial.X i)

private lemma evalZeroAt_monomial_of_eq_zero {l : ℕ} (m : Fin l) (s : Fin l →₀ ℕ) (c : ℚ)
    (hsm : s m = 0) :
    evalZeroAt m (MvPolynomial.monomial s c) = MvPolynomial.monomial s c := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hC : evalZeroAt m (MvPolynomial.C c) = MvPolynomial.C c := by simp [evalZeroAt]
  rw [hC]
  refine congr_arg (MvPolynomial.C c * ·) ?_
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have him : i ≠ m := by
    intro h
    subst h
    exact Finsupp.mem_support_iff.mp hi hsm
  simp [evalZeroAt, him]

private lemma evalZeroAt_monomial_of_ne_zero {l : ℕ} (m : Fin l) (s : Fin l →₀ ℕ) (c : ℚ)
    (hsm : s m ≠ 0) :
    evalZeroAt m (MvPolynomial.monomial s c) = 0 := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hm : m ∈ s.support := Finsupp.mem_support_iff.mpr hsm
  have hprod : (∏ i ∈ s.support, evalZeroAt m (MvPolynomial.X i ^ s i)) = 0 :=
    Finset.prod_eq_zero hm (by simp [evalZeroAt, hsm])
  rw [hprod, mul_zero]

/-- Any `l`-variable polynomial of total degree strictly less than `l` that vanishes on every
coordinate hyperplane `X m = 0` (`m : Fin l`) must be identically zero. -/
theorem mvPolynomial_eq_zero_of_totalDegree_lt_of_eval_zero {l : ℕ}
    (P : MvPolynomial (Fin l) ℚ) (hdeg : P.totalDegree < l)
    (heval : ∀ m : Fin l, evalZeroAt m P = 0) :
    P = 0 := by
  by_contra hP
  have hne_supp : P.support ≠ ∅ := by simpa using hP
  obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hne_supp
  have hscard : s.support.card < l := by
    have h1 : s.support.card ≤ s.sum fun _ e ↦ e := by
      rw [Finsupp.sum]
      have : s.support.card = ∑ _i ∈ s.support, 1 := by simp
      rw [this]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    have h2 : (s.sum fun _ e ↦ e) ≤ P.totalDegree := by
      rw [MvPolynomial.totalDegree_eq]
      have hcard : Multiset.card (Finsupp.toMultiset s) = s.sum fun _ e ↦ e := by
        simp [Finsupp.card_toMultiset, Finsupp.sum]
      rw [← hcard]
      exact Finset.le_sup (f := fun m : Fin l →₀ ℕ ↦ Multiset.card (Finsupp.toMultiset m)) hs
    omega
  have hne_univ : s.support ≠ Finset.univ := by
    intro h
    have := congrArg Finset.card h
    simp at this
    omega
  obtain ⟨m, hm⟩ : ∃ m : Fin l, m ∉ s.support := by
    by_contra hall
    push Not at hall
    apply hne_univ
    ext x
    simp [hall x]
  have hsm : s m = 0 := Finsupp.notMem_support_iff.mp hm
  have hcoeff : (evalZeroAt m P).coeff s = 0 := by
    rw [heval m]
    simp
  rw [P.as_sum, map_sum] at hcoeff
  simp only [MvPolynomial.coeff_sum] at hcoeff
  have hterm : ∀ t ∈ P.support,
      (evalZeroAt m (MvPolynomial.monomial t (P.coeff t))).coeff s =
        if t = s then P.coeff s else 0 := by
    intro t _
    by_cases htm : t m = 0
    · rw [evalZeroAt_monomial_of_eq_zero m t _ htm, MvPolynomial.coeff_monomial]
      split_ifs with hts
      · subst hts; rfl
      · rfl
    · rw [evalZeroAt_monomial_of_ne_zero m t _ htm]
      simp only [AddMonoidAlgebra.coeff_zero]
      by_cases hts : t = s
      · subst hts; exact absurd hsm htm
      · simp [hts]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' P.support s (fun _ ↦ P.coeff s),
    ite_eq_left_iff.mpr (fun h ↦ absurd hs h)] at hcoeff
  exact MvPolynomial.mem_support_iff.mp hs hcoeff

/-! ### Step 4: Permutation symmetry -/

private def permPartition {l : ℕ} (σ : Equiv.Perm (Fin l))
    (P : Finpartition (Finset.univ : Finset (Fin l))) :
    Finpartition (Finset.univ : Finset (Fin l)) :=
  Finpartition.ofExistsUnique
    (P.parts.image (fun Q ↦ Q.map σ.toEmbedding))
    (fun _ _ ↦ Finset.subset_univ _)
    (fun x _ ↦ by
      obtain ⟨Q, hQ, hxQ⟩ := P.exists_mem (Finset.mem_univ (σ.symm x))
      refine ⟨Q.map σ.toEmbedding, ⟨Finset.mem_image_of_mem _ hQ, ?_⟩, ?_⟩
      · exact Finset.mem_map.mpr ⟨σ.symm x, hxQ, by simp⟩
      · rintro _ ⟨hR_mem, hxR⟩
        rw [Finset.mem_image] at hR_mem
        obtain ⟨R, hR, rfl⟩ := hR_mem
        obtain ⟨y, hyR, hyx⟩ := Finset.mem_map.mp hxR
        have hy : y = σ.symm x := σ.injective (by simpa using hyx)
        subst hy
        rw [P.eq_of_mem_parts hR hQ hyR hxQ])
    (by
      simp only [Finset.mem_image, Finset.map_eq_empty]
      rintro ⟨Q, hQ, rfl⟩
      exact P.empty_notMem_parts hQ)

private lemma permPartition_parts_card {l : ℕ} (σ : Equiv.Perm (Fin l))
    (P : Finpartition (Finset.univ : Finset (Fin l))) :
    (permPartition σ P).parts.card = P.parts.card := by
  apply Finset.card_image_of_injective
  exact Finset.map_injective σ.toEmbedding

private lemma permPartition_symm_apply {l : ℕ} (σ : Equiv.Perm (Fin l))
    (P : Finpartition (Finset.univ : Finset (Fin l))) :
    permPartition σ.symm (permPartition σ P) = P := by
  ext Q
  simp only [permPartition, Finpartition.ofExistsUnique_parts, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨R, hR, rfl⟩, rfl⟩
    have hmap : (R.map σ.toEmbedding).map σ.symm.toEmbedding = R := by
      ext x
      simp
    rwa [hmap]
  · intro hQ
    refine ⟨Q.map σ.toEmbedding, ⟨Q, hQ, rfl⟩, ?_⟩
    ext x
    simp

private def permPartitionEquiv {l : ℕ} (σ : Equiv.Perm (Fin l)) :
    Finpartition (Finset.univ : Finset (Fin l)) ≃
      Finpartition (Finset.univ : Finset (Fin l)) where
  toFun := permPartition σ
  invFun := permPartition σ.symm
  left_inv := permPartition_symm_apply σ
  right_inv := permPartition_symm_apply σ.symm

private lemma partContrib_rename {r l : ℕ} (σ : Equiv.Perm (Fin l))
    (P : Finpartition (Finset.univ : Finset (Fin l))) :
    MvPolynomial.rename σ (partContrib r l P) = partContrib r l (permPartition σ P) := by
  unfold partContrib
  simp only [map_mul, map_pow, map_neg, map_one, map_prod, map_sub, MvPolynomial.rename_C,
    map_sum, MvPolynomial.rename_X, permPartition_parts_card]
  have hsum_univ : (∑ i : Fin l, (MvPolynomial.X (σ i) : MvPolynomial (Fin l) ℚ)) =
      ∑ i : Fin l, MvPolynomial.X i :=
    Equiv.sum_comp σ (fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin l) ℚ))
  rw [hsum_univ]
  congr 1
  have hinj : Function.Injective (fun Q : Finset (Fin l) ↦ Q.map σ.toEmbedding) :=
    Finset.map_injective σ.toEmbedding
  change (∏ Q ∈ P.parts, ∏ i ∈ Finset.range (Q.card - 1),
      (MvPolynomial.C ((r + i + 1 : ℚ)) - ∑ m ∈ Q, MvPolynomial.X (σ m))) =
    ∏ Q' ∈ P.parts.image (fun Q ↦ Q.map σ.toEmbedding), ∏ i ∈ Finset.range (Q'.card - 1),
      (MvPolynomial.C ((r + i + 1 : ℚ)) - ∑ m ∈ Q', MvPolynomial.X m)
  rw [Finset.prod_image (fun _ _ _ _ h ↦ hinj h)]
  refine Finset.prod_congr rfl fun Q _ ↦ ?_
  rw [Finset.card_map]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 1
  exact (Finset.sum_map Q σ.toEmbedding (fun m ↦ (MvPolynomial.X m : MvPolynomial (Fin l) ℚ))).symm

/-- The partition-sum polynomial `partContribSum r l` is symmetric under all permutations
`σ : Equiv.Perm (Fin l)`. -/
theorem partContribSum_rename (r l : ℕ) (σ : Equiv.Perm (Fin l)) :
    MvPolynomial.rename σ (partContribSum r l) = partContribSum r l := by
  unfold partContribSum
  rw [map_sum]
  simp_rw [partContrib_rename]
  exact Fintype.sum_equiv (permPartitionEquiv σ) _ _ fun _ ↦ rfl

private lemma evalZeroAt_swap_last {l : ℕ} (m : Fin (l + 1))
    (P : MvPolynomial (Fin (l + 1)) ℚ) :
    evalZeroAt m (MvPolynomial.rename (Equiv.swap m (Fin.last l)) P) =
      MvPolynomial.rename (Equiv.swap m (Fin.last l)) (evalZeroAt (Fin.last l) P) := by
  let σ := Equiv.swap m (Fin.last l)
  change ((evalZeroAt m).comp (MvPolynomial.rename σ).toRingHom) P =
    ((MvPolynomial.rename σ).toRingHom.comp (evalZeroAt (Fin.last l))) P
  congr 1
  refine MvPolynomial.ringHom_ext (fun a ↦ by simp [evalZeroAt]) (fun i ↦ ?_)
  simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_apply,
    MvPolynomial.rename_X, evalZeroAt, MvPolynomial.eval₂Hom_X']
  by_cases hi : i = Fin.last l
  · subst hi
    simp [σ]
  · have hne : σ i ≠ m := by
      intro h
      apply hi
      have := congrArg σ h
      simpa [σ] using this
    simp [hi, hne]

/-! ### Step 5: Last-element deletion recursion and main theorem -/

/-- Ring homomorphism `MvPolynomial (Fin (l + 1)) ℚ →+* MvPolynomial (Fin l) ℚ` setting
`X (Fin.last l) ↦ 0` and `X (Fin.castSucc i) ↦ X i`. -/
noncomputable def evalLastZero {l : ℕ} :
    MvPolynomial (Fin (l + 1)) ℚ →+* MvPolynomial (Fin l) ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases 0 (fun i ↦ MvPolynomial.X i))

private lemma rename_castSucc_evalLastZero {l : ℕ} (P : MvPolynomial (Fin (l + 1)) ℚ) :
    MvPolynomial.rename Fin.castSucc (evalLastZero P) = evalZeroAt (Fin.last l) P := by
  change ((MvPolynomial.rename Fin.castSucc).toRingHom.comp evalLastZero) P =
    evalZeroAt (Fin.last l) P
  congr 1
  refine MvPolynomial.ringHom_ext (fun a ↦ by simp [evalLastZero, evalZeroAt]) (fun i ↦ ?_)
  refine Fin.lastCases ?_ ?_ i
  · simp [evalLastZero, evalZeroAt]
  · intro j
    simp [evalLastZero, evalZeroAt, Fin.castSucc_ne_last]

private def restrictLast {l : ℕ} (S : Finset (Fin (l + 1))) : Finset (Fin l) :=
  Finset.univ.filter (fun i : Fin l ↦ Fin.castSucc i ∈ S)

@[simp]
private lemma mem_restrictLast {l : ℕ} {S : Finset (Fin (l + 1))} {i : Fin l} :
    i ∈ restrictLast S ↔ Fin.castSucc i ∈ S := by
  simp [restrictLast]

private lemma map_castSucc_restrictLast {l : ℕ} (S : Finset (Fin (l + 1))) :
    (restrictLast S).map Fin.castSuccEmb = S.erase (Fin.last l) := by
  ext x
  refine Fin.lastCases ?_ ?_ x
  · simp
  · intro i
    simp [Fin.castSucc_ne_last]

private lemma restrictLast_map_castSucc {l : ℕ} (Q : Finset (Fin l)) :
    restrictLast (Q.map Fin.castSuccEmb) = Q := by
  ext i
  simp

private lemma restrictLast_insert_last {l : ℕ} (S : Finset (Fin (l + 1))) :
    restrictLast (insert (Fin.last l) S) = restrictLast S := by
  ext i
  simp [Fin.castSucc_ne_last]

/-- Last-element deletion map sending a set partition of `Fin (l + 1)` to a set partition of
`Fin l` by removing `Fin.last l` from its block (and dropping `{Fin.last l}` if singleton). -/
def deleteLast {l : ℕ} (P' : Finpartition (Finset.univ : Finset (Fin (l + 1)))) :
    Finpartition (Finset.univ : Finset (Fin l)) :=
  Finpartition.ofErase
    (P'.parts.image restrictLast)
    (by
      refine Set.PairwiseDisjoint.supIndep ?_
      intro A hA B hB hAB
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hA hB
      obtain ⟨S₁, hS₁, rfl⟩ := hA
      obtain ⟨S₂, hS₂, rfl⟩ := hB
      have hne : S₁ ≠ S₂ := fun h ↦ hAB (h ▸ rfl)
      rw [Function.onFun, id_eq, Finset.disjoint_left]
      intro i hi₁ hi₂
      exact Finset.disjoint_left.mp (P'.disjoint hS₁ hS₂ hne)
        (mem_restrictLast.mp hi₁) (mem_restrictLast.mp hi₂))
    (by
      rw [Finset.sup_image, Function.id_comp]
      ext i
      simp only [Finset.mem_sup, mem_restrictLast, Finset.mem_univ, iff_true]
      obtain ⟨S, hS, hiS⟩ := P'.exists_mem (Finset.mem_univ (Fin.castSucc i))
      exact ⟨S, hS, hiS⟩)

/-- Extend a set partition `P` of `Fin l` to `Fin (l + 1)` by adding `{Fin.last l}` as a new
singleton block. -/
def insertSingletonLast {l : ℕ} (P : Finpartition (Finset.univ : Finset (Fin l))) :
    Finpartition (Finset.univ : Finset (Fin (l + 1))) :=
  Finpartition.ofExistsUnique
    (insert {Fin.last l} (P.parts.image (fun Q ↦ Q.map Fin.castSuccEmb)))
    (fun _ _ ↦ Finset.subset_univ _)
    (fun x _ ↦ by
      refine Fin.lastCases ?_ ?_ x
      · refine ⟨{Fin.last l}, ⟨Finset.mem_insert_self _ _, Finset.mem_singleton_self _⟩, ?_⟩
        rintro T ⟨hT, hlast⟩
        rcases Finset.mem_insert.mp hT with rfl | hTimg
        · rfl
        · obtain ⟨Q, -, rfl⟩ := Finset.mem_image.mp hTimg
          simp at hlast
      · intro i
        obtain ⟨Q, hQ, hiQ⟩ := P.exists_mem (Finset.mem_univ i)
        refine ⟨Q.map Fin.castSuccEmb, ⟨Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ hQ), Finset.mem_map.mpr ⟨i, hiQ, rfl⟩⟩, ?_⟩
        rintro T ⟨hT, hiT⟩
        rcases Finset.mem_insert.mp hT with rfl | hTimg
        · simp [Fin.castSucc_ne_last] at hiT
        · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hTimg
          rw [Finset.mem_map] at hiT
          obtain ⟨j, hjR, hj⟩ := hiT
          have hij : i = j := Fin.castSucc_injective l hj.symm
          subst hij
          rw [P.eq_of_mem_parts hR hQ hjR hiQ])
    (by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.map_eq_empty]
      rintro (h | ⟨Q, hQ, rfl⟩)
      · exact Finset.singleton_ne_empty _ h.symm
      · exact P.empty_notMem_parts hQ)

/-- Extend a set partition `P` of `Fin l` to `Fin (l + 1)` by inserting `Fin.last l` into the
block `Q` (when `Q ∈ P.parts`; otherwise falls back to `insertSingletonLast P`). -/
def insertIntoPartLast {l : ℕ} (P : Finpartition (Finset.univ : Finset (Fin l)))
    (Q : Finset (Fin l)) :
    Finpartition (Finset.univ : Finset (Fin (l + 1))) :=
  if hQ : Q ∈ P.parts then
    Finpartition.ofExistsUnique
      (insert (insert (Fin.last l) (Q.map Fin.castSuccEmb))
        ((P.parts.erase Q).image (fun R ↦ R.map Fin.castSuccEmb)))
      (fun _ _ ↦ Finset.subset_univ _)
      (fun x _ ↦ by
        refine Fin.lastCases ?_ ?_ x
        · refine ⟨insert (Fin.last l) (Q.map Fin.castSuccEmb),
            ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩, ?_⟩
          rintro T ⟨hT, hlast⟩
          rcases Finset.mem_insert.mp hT with rfl | hTimg
          · rfl
          · obtain ⟨R, -, rfl⟩ := Finset.mem_image.mp hTimg
            simp at hlast
        · intro i
          obtain ⟨R, hR, hiR⟩ := P.exists_mem (Finset.mem_univ i)
          by_cases hRQ : R = Q
          · subst hRQ
            refine ⟨insert (Fin.last l) (R.map Fin.castSuccEmb),
              ⟨Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hiR, rfl⟩)⟩, ?_⟩
            rintro T ⟨hT, hiT⟩
            rcases Finset.mem_insert.mp hT with rfl | hTimg
            · rfl
            · obtain ⟨R', hR', rfl⟩ := Finset.mem_image.mp hTimg
              rw [Finset.mem_map] at hiT
              obtain ⟨j, hjR', hj⟩ := hiT
              have hij : i = j := Fin.castSucc_injective l hj.symm
              subst hij
              have hne : R' ≠ R := (Finset.mem_erase.mp hR').1
              exact absurd (P.eq_of_mem_parts (Finset.mem_erase.mp hR').2 hR hjR' hiR) hne
          · refine ⟨R.map Fin.castSuccEmb,
              ⟨Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hRQ, hR⟩)),
                Finset.mem_map.mpr ⟨i, hiR, rfl⟩⟩, ?_⟩
            rintro T ⟨hT, hiT⟩
            rcases Finset.mem_insert.mp hT with rfl | hTimg
            · simp only [Finset.mem_insert, Fin.castSucc_ne_last, false_or, Finset.mem_map] at hiT
              obtain ⟨j, hjQ, hj⟩ := hiT
              have hij : i = j := Fin.castSucc_injective l hj.symm
              subst hij
              exact absurd (P.eq_of_mem_parts hR hQ hiR hjQ) hRQ
            · obtain ⟨R', hR', rfl⟩ := Finset.mem_image.mp hTimg
              rw [Finset.mem_map] at hiT
              obtain ⟨j, hjR', hj⟩ := hiT
              have hij : i = j := Fin.castSucc_injective l hj.symm
              subst hij
              rw [P.eq_of_mem_parts (Finset.mem_erase.mp hR').2 hR hjR' hiR])
      (by
        simp only [Finset.mem_insert, Finset.mem_image, Finset.map_eq_empty]
        rintro (h | ⟨R, hR, rfl⟩)
        · exact Finset.insert_ne_empty _ _ h.symm
        · exact P.empty_notMem_parts (Finset.mem_erase.mp hR).2)
  else
    insertSingletonLast P

private lemma insertSingletonLast_parts {l : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin l))) :
    (insertSingletonLast P).parts =
      insert {Fin.last l} (P.parts.image (fun Q ↦ Q.map Fin.castSuccEmb)) := rfl

private lemma insertIntoPartLast_parts {l : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin l))) {Q : Finset (Fin l)} (hQ : Q ∈ P.parts) :
    (insertIntoPartLast P Q).parts =
      insert (insert (Fin.last l) (Q.map Fin.castSuccEmb))
        ((P.parts.erase Q).image (fun R ↦ R.map Fin.castSuccEmb)) := by
  simp [insertIntoPartLast, hQ]

private lemma deleteLast_insertSingletonLast {l : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin l))) :
    deleteLast (insertSingletonLast P) = P := by
  ext R
  simp only [deleteLast, Finpartition.ofErase_parts, insertSingletonLast_parts,
    Finset.mem_erase, ne_eq, Finset.mem_image, Finset.mem_insert]
  constructor
  · rintro ⟨hRne, S, rfl | ⟨Q, hQ, rfl⟩, rfl⟩
    · simp [restrictLast] at hRne
    · rwa [restrictLast_map_castSucc]
  · intro hR
    refine ⟨P.ne_empty hR, R.map Fin.castSuccEmb, Or.inr ⟨R, hR, rfl⟩, restrictLast_map_castSucc R⟩

private lemma deleteLast_insertIntoPartLast {l : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin l))) {Q : Finset (Fin l)} (hQ : Q ∈ P.parts) :
    deleteLast (insertIntoPartLast P Q) = P := by
  ext R
  simp only [deleteLast, Finpartition.ofErase_parts, insertIntoPartLast_parts P hQ,
    Finset.mem_erase, ne_eq, Finset.mem_image, Finset.mem_insert]
  constructor
  · rintro ⟨_, S, rfl | ⟨R', hR', rfl⟩, rfl⟩
    · rw [restrictLast_insert_last, restrictLast_map_castSucc]
      exact hQ
    · rw [restrictLast_map_castSucc]
      exact hR'.2
  · intro hR
    by_cases hRQ : R = Q
    · subst hRQ
      refine ⟨P.ne_empty hR, insert (Fin.last l) (R.map Fin.castSuccEmb), Or.inl rfl, ?_⟩
      rw [restrictLast_insert_last, restrictLast_map_castSucc]
    · refine ⟨P.ne_empty hR, R.map Fin.castSuccEmb,
        Or.inr ⟨R, ⟨hRQ, hR⟩, rfl⟩, restrictLast_map_castSucc R⟩

private lemma fiber_deleteLast_eq {l : ℕ} (P : Finpartition (Finset.univ : Finset (Fin l))) :
    Finset.univ.filter (fun P' : Finpartition (Finset.univ : Finset (Fin (l + 1))) ↦
      deleteLast P' = P) =
      insert (insertSingletonLast P) (P.parts.image (insertIntoPartLast P)) := by
  ext P'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro rfl
    let S := P'.part (Fin.last l)
    have hS : S ∈ P'.parts := P'.part_mem.mpr (Finset.mem_univ _)
    have hlast : Fin.last l ∈ S := P'.mem_part_self.mpr (Finset.mem_univ _)
    by_cases hSsing : S = {Fin.last l}
    · left
      refine Finpartition.ext ?_
      ext T
      simp only [insertSingletonLast_parts, Finset.mem_insert, Finset.mem_image]
      refine ⟨fun hT ↦ ?_, fun hT ↦ ?_⟩
      · by_cases hTS : T = S
        · exact Or.inl (hTS.trans hSsing)
        · right
          have hTlast : Fin.last l ∉ T := fun h ↦
            hTS (P'.eq_of_mem_parts hT hS h hlast)
          have hTerase : T.erase (Fin.last l) = T := Finset.erase_eq_of_notMem hTlast
          have hTne : restrictLast T ≠ ∅ := by
            intro he
            have := congrArg (fun A : Finset (Fin l) ↦ A.map Fin.castSuccEmb) he
            rw [map_castSucc_restrictLast, hTerase] at this
            exact P'.ne_empty hT this
          refine ⟨restrictLast T, ?_, ?_⟩
          · simp only [deleteLast, Finpartition.ofErase_parts, Finset.mem_erase, ne_eq,
              Finset.mem_image]
            exact ⟨hTne, T, hT, rfl⟩
          · rw [map_castSucc_restrictLast, hTerase]
      · rcases hT with rfl | ⟨Q, hQ, rfl⟩
        · exact hSsing ▸ hS
        · simp only [deleteLast, Finpartition.ofErase_parts, Finset.mem_erase, ne_eq,
            Finset.mem_image] at hQ
          obtain ⟨hQne, T, hT, rfl⟩ := hQ
          have hTS : T ≠ S := by
            rintro rfl
            apply hQne
            rw [hSsing]
            ext i
            simp [restrictLast, Fin.castSucc_ne_last]
          have hTlast : Fin.last l ∉ T := fun h ↦
            hTS (P'.eq_of_mem_parts hT hS h hlast)
          rw [map_castSucc_restrictLast, Finset.erase_eq_of_notMem hTlast]
          exact hT
    · right
      have hQne : restrictLast S ≠ ∅ := by
        intro he
        apply hSsing
        have hserase : S.erase (Fin.last l) = ∅ := by
          have := congrArg (fun A : Finset (Fin l) ↦ A.map Fin.castSuccEmb) he
          simpa [map_castSucc_restrictLast] using this
        ext x
        simp only [Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hlast⟩
        by_contra hne
        have hmem : x ∈ S.erase (Fin.last l) := Finset.mem_erase.mpr ⟨hne, hx⟩
        rw [hserase] at hmem
        exact Finset.notMem_empty x hmem
      have hQ : restrictLast S ∈ (deleteLast P').parts := by
        simp only [deleteLast, Finpartition.ofErase_parts, Finset.mem_erase, ne_eq,
          Finset.mem_image]
        exact ⟨hQne, S, hS, rfl⟩
      refine ⟨restrictLast S, hQ, ?_⟩
      have hS_eq : insert (Fin.last l) ((restrictLast S).map Fin.castSuccEmb) = S := by
        rw [map_castSucc_restrictLast, Finset.insert_erase hlast]
      refine Finpartition.ext ?_
      ext T
      simp only [insertIntoPartLast_parts (deleteLast P') hQ, hS_eq, Finset.mem_insert,
        Finset.mem_image]
      refine ⟨fun hT ↦ ?_, fun hT ↦ ?_⟩
      · rcases hT with rfl | ⟨R, hR, rfl⟩
        · exact hS
        · obtain ⟨hRQ, hRmem⟩ := Finset.mem_erase.mp hR
          simp only [deleteLast, Finpartition.ofErase_parts, Finset.mem_erase, ne_eq,
            Finset.mem_image] at hRmem
          obtain ⟨-, T, hT, rfl⟩ := hRmem
          have hTS : T ≠ S := fun h ↦ hRQ (h ▸ rfl)
          have hTlast : Fin.last l ∉ T := fun h ↦
            hTS (P'.eq_of_mem_parts hT hS h hlast)
          rw [map_castSucc_restrictLast, Finset.erase_eq_of_notMem hTlast]
          exact hT
      · by_cases hTS : T = S
        · exact Or.inl hTS
        · right
          have hTlast : Fin.last l ∉ T := fun h ↦
            hTS (P'.eq_of_mem_parts hT hS h hlast)
          have hTerase : T.erase (Fin.last l) = T := Finset.erase_eq_of_notMem hTlast
          have hTne : restrictLast T ≠ ∅ := by
            intro he
            have := congrArg (fun A : Finset (Fin l) ↦ A.map Fin.castSuccEmb) he
            rw [map_castSucc_restrictLast, hTerase] at this
            exact P'.ne_empty hT this
          have hTneQ : restrictLast T ≠ restrictLast S := by
            intro heq
            have h1 := congrArg (fun A : Finset (Fin l) ↦ A.map Fin.castSuccEmb) heq
            rw [map_castSucc_restrictLast, map_castSucc_restrictLast, hTerase] at h1
            obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr (P'.ne_empty hT)
            have hyS : y ∈ S := Finset.mem_of_mem_erase (h1 ▸ hy)
            exact hTS (P'.eq_of_mem_parts hT hS hy hyS)
          refine ⟨restrictLast T, Finset.mem_erase.mpr ⟨hTneQ, ?_⟩, ?_⟩
          · simp only [deleteLast, Finpartition.ofErase_parts, Finset.mem_erase, ne_eq,
              Finset.mem_image]
            exact ⟨hTne, T, hT, rfl⟩
          · rw [map_castSucc_restrictLast, hTerase]
  · rintro (rfl | ⟨Q, hQ, rfl⟩)
    · exact deleteLast_insertSingletonLast P
    · exact deleteLast_insertIntoPartLast P hQ

private lemma insertSingletonLast_parts_card {l : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin l))) :
    (insertSingletonLast P).parts.card = P.parts.card + 1 := by
  rw [insertSingletonLast_parts, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ (Finset.map_injective _)]
  simp only [Finset.mem_image]
  rintro ⟨Q, -, hQ⟩
  have : Fin.last l ∈ Q.map Fin.castSuccEmb := hQ ▸ Finset.mem_singleton_self _
  simp at this

private lemma insertIntoPartLast_parts_card {l : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin l))) {Q : Finset (Fin l)} (hQ : Q ∈ P.parts) :
    (insertIntoPartLast P Q).parts.card = P.parts.card := by
  rw [insertIntoPartLast_parts P hQ, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ (Finset.map_injective _), Finset.card_erase_of_mem hQ]
  · have : 1 ≤ P.parts.card := Finset.one_le_card.mpr ⟨Q, hQ⟩
    omega
  · simp only [Finset.mem_image]
    rintro ⟨R, -, hR⟩
    have : Fin.last l ∈ R.map Fin.castSuccEmb := hR ▸ Finset.mem_insert_self _ _
    simp at this

private lemma insertSingletonLast_ne_insertIntoPartLast {l : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin l))) {Q : Finset (Fin l)} (hQ : Q ∈ P.parts) :
    insertSingletonLast P ≠ insertIntoPartLast P Q := by
  intro h
  have hc := congrArg (fun R ↦ R.parts.card) h
  rw [insertSingletonLast_parts_card, insertIntoPartLast_parts_card P hQ] at hc
  omega

private lemma insertIntoPartLast_injOn {l : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin l))) :
    Set.InjOn (insertIntoPartLast P) (P.parts : Set (Finset (Fin l))) := by
  intro Q₁ hQ₁ Q₂ hQ₂ hEq
  have hmem : insert (Fin.last l) (Q₁.map Fin.castSuccEmb) ∈ (insertIntoPartLast P Q₂).parts := by
    rw [← hEq, insertIntoPartLast_parts P hQ₁]
    exact Finset.mem_insert_self _ _
  rw [insertIntoPartLast_parts P hQ₂, Finset.mem_insert, Finset.mem_image] at hmem
  rcases hmem with h1 | ⟨R, -, hR⟩
  · have h2 := congrArg restrictLast h1
    simpa [restrictLast_insert_last, restrictLast_map_castSucc] using h2
  · have : Fin.last l ∈ R.map Fin.castSuccEmb := by
      rw [hR]
      exact Finset.mem_insert_self _ _
    simp at this

private lemma evalLastZero_C {l : ℕ} (a : ℚ) :
    evalLastZero (l := l) (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [evalLastZero]

private lemma evalLastZero_sum_univ {l : ℕ} :
    evalLastZero (∑ i : Fin (l + 1), (MvPolynomial.X i : MvPolynomial (Fin (l + 1)) ℚ)) =
      ∑ i : Fin l, MvPolynomial.X i := by
  rw [map_sum, Fin.sum_univ_castSucc]
  simp [evalLastZero]

private lemma evalLastZero_sum_map_castSucc {l : ℕ} (Q : Finset (Fin l)) :
    evalLastZero (∑ m ∈ Q.map Fin.castSuccEmb, (MvPolynomial.X m : MvPolynomial (Fin (l + 1)) ℚ)) =
      ∑ m ∈ Q, MvPolynomial.X m := by
  rw [Finset.sum_map, map_sum]
  simp [evalLastZero]

private lemma evalLastZero_sum_insert_last {l : ℕ} (Q : Finset (Fin l)) :
    evalLastZero (∑ m ∈ insert (Fin.last l) (Q.map Fin.castSuccEmb),
      (MvPolynomial.X m : MvPolynomial (Fin (l + 1)) ℚ)) =
      ∑ m ∈ Q, MvPolynomial.X m := by
  rw [Finset.sum_insert (by simp), map_add, evalLastZero_sum_map_castSucc]
  simp [evalLastZero]

private lemma evalLastZero_partContrib_insertSingletonLast {r l : ℕ} (hl : 1 ≤ l)
    (P : Finpartition (Finset.univ : Finset (Fin l))) :
    evalLastZero (partContrib r (l + 1) (insertSingletonLast P)) =
      -(MvPolynomial.C ((P.parts.card * r + 1 : ℚ)) - ∑ i : Fin l, MvPolynomial.X i) *
        partContrib r l P := by
  have hh : 1 ≤ P.parts.card := by
    refine Finset.one_le_card.mpr (P.parts_nonempty ?_)
    intro h
    have hc := congrArg Finset.card h
    simp at hc
    omega
  unfold partContrib
  simp only [insertSingletonLast_parts_card, Nat.add_sub_cancel, map_mul, map_pow, map_neg, map_one,
    map_prod, map_sub, evalLastZero_C, evalLastZero_sum_univ]
  have hpow : (-1 : MvPolynomial (Fin l) ℚ) ^ P.parts.card =
      -((-1 : MvPolynomial (Fin l) ℚ) ^ (P.parts.card - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hh, pow_succ]
    ring
  have hprod1 : (∏ j ∈ Finset.range P.parts.card,
      (MvPolynomial.C (((j + 1) * r + 1 : ℚ)) - ∑ i : Fin l, MvPolynomial.X i)) =
      (∏ j ∈ Finset.range (P.parts.card - 1),
        (MvPolynomial.C (((j + 1) * r + 1 : ℚ)) - ∑ i : Fin l, MvPolynomial.X i)) *
      (MvPolynomial.C ((P.parts.card * r + 1 : ℚ)) - ∑ i : Fin l, MvPolynomial.X i) := by
    conv_lhs => rw [← Nat.sub_add_cancel hh, Finset.prod_range_succ]
    have hcast : (((P.parts.card - 1 : ℕ) + 1 : ℚ) * r + 1) = (P.parts.card * r + 1 : ℚ) := by
      have : ((P.parts.card - 1 : ℕ) : ℚ) + 1 = (P.parts.card : ℚ) := by
        exact_mod_cast Nat.sub_add_cancel hh
      rw [this]
    rw [hcast]
  have hprod2 : (∏ Q' ∈ (insertSingletonLast P).parts, ∏ i ∈ Finset.range (Q'.card - 1),
      (MvPolynomial.C ((r + i + 1 : ℚ)) -
        evalLastZero (∑ m ∈ Q', (MvPolynomial.X m : MvPolynomial (Fin (l + 1)) ℚ)))) =
      ∏ Q ∈ P.parts, ∏ i ∈ Finset.range (Q.card - 1),
        (MvPolynomial.C ((r + i + 1 : ℚ)) - ∑ m ∈ Q, MvPolynomial.X m) := by
    rw [insertSingletonLast_parts, Finset.prod_insert (by
      simp only [Finset.mem_image]
      rintro ⟨Q, -, hQ⟩
      have : Fin.last l ∈ Q.map Fin.castSuccEmb := hQ ▸ Finset.mem_singleton_self _
      simp at this)]
    simp only [Finset.card_singleton, Nat.sub_self, Finset.range_zero, Finset.prod_empty, one_mul]
    rw [Finset.prod_image (fun _ _ _ _ h ↦ Finset.map_injective _ h)]
    refine Finset.prod_congr rfl fun Q _ ↦ ?_
    rw [Finset.card_map]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [evalLastZero_sum_map_castSucc]
  rw [hpow, hprod1, hprod2]
  ring

private lemma evalLastZero_partContrib_insertIntoPartLast {r l : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin l))) {Q : Finset (Fin l)} (hQ : Q ∈ P.parts) :
    evalLastZero (partContrib r (l + 1) (insertIntoPartLast P Q)) =
      (MvPolynomial.C ((r + Q.card : ℚ)) - ∑ m ∈ Q, MvPolynomial.X m) *
        partContrib r l P := by
  have hQpos : 1 ≤ Q.card := Finset.one_le_card.mpr (P.nonempty_of_mem_parts hQ)
  unfold partContrib
  simp only [insertIntoPartLast_parts_card P hQ, map_mul, map_pow, map_neg, map_one,
    map_prod, map_sub, evalLastZero_C, evalLastZero_sum_univ]
  have hprod2 : (∏ R' ∈ (insertIntoPartLast P Q).parts, ∏ i ∈ Finset.range (R'.card - 1),
      (MvPolynomial.C ((r + i + 1 : ℚ)) -
        evalLastZero (∑ m ∈ R', (MvPolynomial.X m : MvPolynomial (Fin (l + 1)) ℚ)))) =
      (MvPolynomial.C ((r + Q.card : ℚ)) - ∑ m ∈ Q, MvPolynomial.X m) *
        ∏ R ∈ P.parts, ∏ i ∈ Finset.range (R.card - 1),
          (MvPolynomial.C ((r + i + 1 : ℚ)) - ∑ m ∈ R, MvPolynomial.X m) := by
    rw [insertIntoPartLast_parts P hQ, Finset.prod_insert (by
      simp only [Finset.mem_image]
      rintro ⟨R, -, hR⟩
      have : Fin.last l ∈ R.map Fin.castSuccEmb := hR ▸ Finset.mem_insert_self _ _
      simp at this)]
    have hcard_ins : (insert (Fin.last l) (Q.map Fin.castSuccEmb)).card - 1 = Q.card := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, Nat.add_sub_cancel]
    rw [hcard_ins]
    have hfirst : (∏ i ∈ Finset.range Q.card,
        (MvPolynomial.C ((r + i + 1 : ℚ)) -
          evalLastZero (∑ m ∈ insert (Fin.last l) (Q.map Fin.castSuccEmb),
            (MvPolynomial.X m : MvPolynomial (Fin (l + 1)) ℚ)))) =
        (∏ i ∈ Finset.range (Q.card - 1),
          (MvPolynomial.C ((r + i + 1 : ℚ)) - ∑ m ∈ Q, MvPolynomial.X m)) *
        (MvPolynomial.C ((r + Q.card : ℚ)) - ∑ m ∈ Q, MvPolynomial.X m) := by
      conv_lhs => rw [← Nat.sub_add_cancel hQpos, Finset.prod_range_succ]
      simp_rw [evalLastZero_sum_insert_last]
      have hcast : ((r : ℚ) + ((Q.card - 1 : ℕ) : ℚ) + 1) = (r + Q.card : ℚ) := by
        have : ((Q.card - 1 : ℕ) : ℚ) + 1 = (Q.card : ℚ) := by
          exact_mod_cast Nat.sub_add_cancel hQpos
        linarith
      rw [hcast]
    have hrest : (∏ R' ∈ (P.parts.erase Q).image (fun R ↦ R.map Fin.castSuccEmb),
        ∏ i ∈ Finset.range (R'.card - 1),
          (MvPolynomial.C ((r + i + 1 : ℚ)) -
            evalLastZero (∑ m ∈ R', (MvPolynomial.X m : MvPolynomial (Fin (l + 1)) ℚ)))) =
        ∏ R ∈ P.parts.erase Q, ∏ i ∈ Finset.range (R.card - 1),
          (MvPolynomial.C ((r + i + 1 : ℚ)) - ∑ m ∈ R, MvPolynomial.X m) := by
      rw [Finset.prod_image (fun _ _ _ _ h ↦ Finset.map_injective _ h)]
      refine Finset.prod_congr rfl fun R _ ↦ ?_
      rw [Finset.card_map]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [evalLastZero_sum_map_castSucc]
    rw [hfirst, hrest]
    have herase := Finset.mul_prod_erase P.parts
      (fun R ↦ ∏ i ∈ Finset.range (R.card - 1),
        (MvPolynomial.C ((r + i + 1 : ℚ)) - ∑ m ∈ R, MvPolynomial.X m)) hQ
    rw [← herase]
    ring
  rw [hprod2]
  ring

private lemma sum_fiber_evalLastZero {r l : ℕ} (hl : 1 ≤ l)
    (P : Finpartition (Finset.univ : Finset (Fin l))) :
    (∑ P' ∈ Finset.univ.filter (fun P' : Finpartition (Finset.univ : Finset (Fin (l + 1))) ↦
        deleteLast P' = P), evalLastZero (partContrib r (l + 1) P')) =
      ((l - 1 : ℕ) : MvPolynomial (Fin l) ℚ) * partContrib r l P := by
  rw [fiber_deleteLast_eq P, Finset.sum_insert (by
    simp only [Finset.mem_image]
    rintro ⟨Q, hQ, hEq⟩
    exact insertSingletonLast_ne_insertIntoPartLast P hQ hEq.symm)]
  rw [Finset.sum_image (insertIntoPartLast_injOn P)]
  rw [evalLastZero_partContrib_insertSingletonLast hl P]
  have hsum_ins : (∑ Q ∈ P.parts, evalLastZero (partContrib r (l + 1) (insertIntoPartLast P Q))) =
      (∑ Q ∈ P.parts, (MvPolynomial.C ((r + Q.card : ℚ)) - ∑ m ∈ Q, MvPolynomial.X m)) *
        partContrib r l P := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun Q hQ ↦ evalLastZero_partContrib_insertIntoPartLast P hQ
  rw [hsum_ins, ← add_mul]
  congr 1
  rw [Finset.sum_sub_distrib, ← map_sum]
  have hsum_card : ∑ Q ∈ P.parts, ((r : ℚ) + (Q.card : ℚ)) =
      (P.parts.card : ℚ) * (r : ℚ) + (l : ℚ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsc : ∑ Q ∈ P.parts, (Q.card : ℚ) = (l : ℚ) := by
      exact_mod_cast (by simpa using P.sum_card_parts : ∑ Q ∈ P.parts, Q.card = l)
    rw [hsc]
  have hsum_vars : (∑ Q ∈ P.parts, ∑ m ∈ Q, (MvPolynomial.X m : MvPolynomial (Fin l) ℚ)) =
      ∑ i : Fin l, MvPolynomial.X i := by
    have hbi : ∑ m ∈ P.parts.biUnion id, (MvPolynomial.X m : MvPolynomial (Fin l) ℚ) =
        ∑ Q ∈ P.parts, ∑ m ∈ Q, MvPolynomial.X m :=
      Finset.sum_biUnion P.disjoint
    rw [P.biUnion_parts] at hbi
    exact hbi.symm
  rw [hsum_card, hsum_vars]
  have hl_cast : (((l - 1 : ℕ) : ℚ)) = (l : ℚ) - 1 := Nat.cast_sub hl
  have hC : ((l - 1 : ℕ) : MvPolynomial (Fin l) ℚ) = MvPolynomial.C (((l - 1 : ℕ) : ℚ)) := by
    simp
  rw [hC, hl_cast, map_sub, map_add, map_add, map_one]
  ring

/-- Partition deletion recursion: evaluating `partContribSum r (l + 1)` at `X (Fin.last l) = 0`
yields `(l - 1) * partContribSum r l`. -/
theorem partContribSum_eval_last_zero (r : ℕ) {l : ℕ} (hl : 2 ≤ l) :
    evalLastZero (partContribSum r (l + 1)) =
      ((l - 1 : ℕ) : MvPolynomial (Fin l) ℚ) * partContribSum r l := by
  unfold partContribSum
  rw [map_sum]
  have hfib : (∑ P' : Finpartition (Finset.univ : Finset (Fin (l + 1))),
      evalLastZero (partContrib r (l + 1) P')) =
      ∑ P : Finpartition (Finset.univ : Finset (Fin l)),
        ∑ P' ∈ Finset.univ.filter (fun P' : Finpartition (Finset.univ : Finset (Fin (l + 1))) ↦
          deleteLast P' = P), evalLastZero (partContrib r (l + 1) P') := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  rw [hfib]
  simp_rw [sum_fiber_evalLastZero (by omega : 1 ≤ l)]
  rw [← Finset.mul_sum]

/-- Main vanishing theorem (Section 4 of Gross–Kelly–Tessler): for all `r : ℕ` and `l ≥ 2`,
the open `r`-spin partition-sum polynomial `partContribSum r l` is identically zero. -/
theorem partContribSum_eq_zero (r l : ℕ) (hl : 2 ≤ l) :
    partContribSum r l = 0 := by
  induction l, hl using Nat.le_induction with
  | base =>
    exact partContribSum_two r
  | succ l hl ih =>
    have hlast : evalLastZero (partContribSum r (l + 1)) = 0 := by
      rw [partContribSum_eval_last_zero r hl, ih, mul_zero]
    have hzero_last : evalZeroAt (Fin.last l) (partContribSum r (l + 1)) = 0 := by
      rw [← rename_castSucc_evalLastZero, hlast, map_zero]
    have heval : ∀ m : Fin (l + 1), evalZeroAt m (partContribSum r (l + 1)) = 0 := by
      intro m
      rw [← partContribSum_rename r (l + 1) (Equiv.swap m (Fin.last l)),
        evalZeroAt_swap_last, hzero_last, map_zero]
    have hdeg : (partContribSum r (l + 1)).totalDegree < l + 1 := by
      have h1 := totalDegree_partContribSum_le r (by omega : 1 ≤ l + 1)
      omega
    exact mvPolynomial_eq_zero_of_totalDegree_lt_of_eval_zero _ hdeg heval

end Papers.arxiv_2203_02423
