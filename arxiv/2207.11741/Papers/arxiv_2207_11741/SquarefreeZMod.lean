module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Arunkumar, Peter J. Cameron, T.
   Kavaskar, T. Tamizh Chelvam, "Induced subgraphs of zero-divisor graphs", arXiv:2207.11741
   (v1), https://arxiv.org/abs/2207.11741v1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Squarefree
public import Papers.arxiv_2207_11741.IntersectionBoolean

import Mathlib.Algebra.Field.ULift
import Mathlib.Data.Nat.Nth
import Mathlib.Data.ZMod.QuotientRing

/-!
# Zero-Divisor Graphs of Squarefree Residue Rings, Distinct Finite Fields, and Reduced Rings

This module formalizes Section 2.2 of Arunkumar, Cameron, Kavaskar, and Tamizh Chelvam
(*Induced subgraphs of zero-divisor graphs*, `arXiv:2207.11741v1`), establishing universality of
the zero-divisor graphs of integer residue rings $\mathbb{Z}_n$ (including squarefree moduli),
products of pairwise non-isomorphic finite fields, and finite reduced commutative rings:

1. **Power-set Boolean zero-divisor graphs inside $\Gamma(\mathbb{Z}_n)$**: for any finite index
   type `X` and injective prime family `p : X → ℕ`, sending each nonempty proper subset `A ⊆ X` to
   $n_{A^c} = \prod_{i \in A^c} p_i \pmod{\prod_{i \in X} p_i}$ defines an explicit induced-subgraph
   embedding `Papers.arxiv_2207_11741.embeddingZeroDivisorGraphAsBoolRingProdPrimes` from
   `SimpleGraph.zeroDivisorGraph (AsBoolRing (Set X))` into
   `SimpleGraph.zeroDivisorGraph (ZMod (∏ i : X, p i))`. Specializing to `n.primeFactors` yields
   induced embeddings of `SimpleGraph.zeroDivisorGraph (AsBoolRing (Set (Fin m)))` and
   `SimpleGraph.zeroDivisorGraph (AsBoolRing (Set (Set.Icc 1 m)))` into
   `SimpleGraph.zeroDivisorGraph (ZMod n)` whenever `Squarefree n` and `n.primeFactors.card = m`.
2. **Chinese Remainder decomposition and products of distinct finite fields**:
   `Papers.arxiv_2207_11741.zmodProdPrimesRingEquiv` identifies `ZMod (∏ i : X, p i)` with
   `∀ i : X, ZMod (p i)` for pairwise distinct primes `p i`. Combining this with Boolean
   zero-divisor universality yields induced embeddings of every finite graph into the zero-divisor
   graph of a finite product of pairwise non-isomorphic prime fields `ZMod (p i)`
   (`Papers.arxiv_2207_11741.exists_prod_distinct_zmod_prime_zeroDivisorGraph_embedding`), into a
   finite product of pairwise non-isomorphic finite fields
   (`Papers.arxiv_2207_11741.exists_prod_distinct_finiteField_zeroDivisorGraph_embedding`,
   `Papers.arxiv_2207_11741.isUniversalGraphClass_distinctFiniteFieldProdZeroDivisorGraphs`), and
   into the zero-divisor graph of a finite reduced commutative ring
   (`Papers.arxiv_2207_11741.exists_finite_reduced_commRing_zeroDivisorGraph_embedding`,
   `Papers.arxiv_2207_11741.isUniversalGraphClass_reducedZeroDivisorGraphs`).
3. **Universality of squarefree $\mathbb{Z}_n$ and concrete `C₄` witness in `ZMod 210`**: every
   finite graph embeds as an induced subgraph into `SimpleGraph.zeroDivisorGraph (ZMod n)` for some
   squarefree integer `n`
   (`Papers.arxiv_2207_11741.exists_squarefree_zmod_zeroDivisorGraph_embedding`,
   `Papers.arxiv_2207_11741.isUniversalGraphClass_squarefreeZModZeroDivisorGraphs`,
   `Papers.arxiv_2207_11741.isUniversalGraphClass_zmodZeroDivisorGraphs`), witnessed concretely
   by embedding the non-threshold `4`-cycle `SimpleGraph.cycleGraph 4` into
   `SimpleGraph.zeroDivisorGraph (ZMod 210)` (`210 = 2 · 3 · 5 · 7`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2207_11741`:

* `mem_nonZeroZeroDivisors_asBoolRing_set_iff`
* `embeddingZeroDivisorGraphAsBoolRingProdPrimes`,
  `embeddingZeroDivisorGraphAsBoolRingPrimeFactors`,
  `nonempty_embedding_zeroDivisorGraph_asBoolRing_zmod`,
  `nonempty_embedding_zeroDivisorGraph_asBoolRing_fin_zmod`,
  `nonempty_embedding_zeroDivisorGraph_asBoolRing_icc_zmod`
* `zmodProdPrimesRingEquiv`,
  `exists_prod_distinct_zmod_prime_zeroDivisorGraph_embedding`,
  `exists_prod_distinct_finiteField_zeroDivisorGraph_embedding_univ`,
  `exists_prod_distinct_finiteField_zeroDivisorGraph_embedding`,
  `distinctFiniteFieldProdZeroDivisorGraphClass`,
  `isUniversalGraphClass_distinctFiniteFieldProdZeroDivisorGraphs`
* `exists_finite_reduced_commRing_zeroDivisorGraph_embedding_univ`,
  `exists_finite_reduced_commRing_zeroDivisorGraph_embedding`,
  `reducedZeroDivisorGraphClass`,
  `isUniversalGraphClass_reducedZeroDivisorGraphs`
* `exists_squarefree_zmod_zeroDivisorGraph_embedding`,
  `exists_zmod_zeroDivisorGraph_embedding`,
  `squarefreeZModZeroDivisorGraphClass`,
  `zmodZeroDivisorGraphClass`,
  `isUniversalGraphClass_squarefreeZModZeroDivisorGraphs`,
  `isUniversalGraphClass_zmodZeroDivisorGraphs`,
  `cycleGraphFourZMod210Embedding`

## Source correspondence

`main.tex` (`arXiv:2207.11741v1`, Section 2.2, lines 165–203):
* Section 2.2 Lemma (lines 166–186, unlabelled):
  `mem_nonZeroZeroDivisors_asBoolRing_set_iff`,
  `embeddingZeroDivisorGraphAsBoolRingProdPrimes`,
  `coe_embeddingZeroDivisorGraphAsBoolRingProdPrimes_apply`,
  `coe_embeddingZeroDivisorGraphAsBoolRingProdPrimes_apply_ite`,
  `val_coe_embeddingZeroDivisorGraphAsBoolRingProdPrimes_apply`,
  `embeddingZeroDivisorGraphAsBoolRingPrimeFactors`,
  `coe_embeddingZeroDivisorGraphAsBoolRingPrimeFactors_apply`,
  `nonempty_embedding_zeroDivisorGraph_asBoolRing_zmod`,
  `nonempty_embedding_zeroDivisorGraph_asBoolRing_fin_zmod`,
  `nonempty_embedding_zeroDivisorGraph_asBoolRing_icc_zmod`
* Section 2.2 Theorem (lines 188–198, unlabelled) and Section 2.2 reduced-ring universality
  (line 165): `zmodProdPrimesRingEquiv`, `zmodProdPrimesRingEquiv_apply`,
  `zmodProdPrimesRingEquiv_natCast`,
  `exists_prod_distinct_zmod_prime_zeroDivisorGraph_embedding`,
  `exists_prod_distinct_finiteField_zeroDivisorGraph_embedding_univ`,
  `exists_prod_distinct_finiteField_zeroDivisorGraph_embedding`,
  `distinctFiniteFieldProdZeroDivisorGraphClass`,
  `isUniversalGraphClass_distinctFiniteFieldProdZeroDivisorGraphs`,
  `exists_finite_reduced_commRing_zeroDivisorGraph_embedding_univ`,
  `exists_finite_reduced_commRing_zeroDivisorGraph_embedding`,
  `reducedZeroDivisorGraphClass`,
  `distinctFiniteFieldProd_subset_reducedZeroDivisorGraphClass`,
  `boolean_subset_reducedZeroDivisorGraphClass`,
  `isUniversalGraphClass_reducedZeroDivisorGraphs`
* Section 2.2 Corollary (lines 200–202, unlabelled) and concrete intended-domain witness:
  `exists_squarefree_zmod_zeroDivisorGraph_embedding`,
  `exists_zmod_zeroDivisorGraph_embedding`,
  `squarefreeZModZeroDivisorGraphClass`,
  `zmodZeroDivisorGraphClass`,
  `squarefreeZMod_subset_zmodZeroDivisorGraphClass`,
  `squarefreeZMod_subset_reducedZeroDivisorGraphClass`,
  `isUniversalGraphClass_squarefreeZModZeroDivisorGraphs`,
  `isUniversalGraphClass_zmodZeroDivisorGraphs`,
  `cycleGraphFourZMod210Embedding`,
  `exists_squarefree_zmod_embedding_cycleGraph_four`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_11741

open SimpleGraph

universe u

/-! ### 1. Power-Set Boolean Zero Divisors and Prime-Product Arithmetic -/

/-- An element `S : AsBoolRing (Set X)` is a nonzero zero divisor in the power-set Boolean ring on
`X` if and only if `ofBoolRing S` is a nonempty proper subset of `X`. -/
theorem mem_nonZeroZeroDivisors_asBoolRing_set_iff {X : Type*} {S : AsBoolRing (Set X)} :
    S ∈ Ring.nonZeroZeroDivisors (AsBoolRing (Set X)) ↔
      (ofBoolRing S).Nonempty ∧ ofBoolRing S ≠ Set.univ := by
  rw [Ring.mem_nonZeroZeroDivisors_iff]
  refine ⟨fun ⟨hS0, T, hT0, hmul⟩ ↦ ?_, fun ⟨hS_ne, hS_univ⟩ ↦ ?_⟩
  · have hS_ne : (ofBoolRing S).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h ↦ hS0 (ofBoolRing.injective h)
    have hT_ne : (ofBoolRing T).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h ↦ hT0 (ofBoolRing.injective h)
    obtain ⟨x, hxT⟩ := hT_ne
    have hinter : ofBoolRing S ∩ ofBoolRing T = ∅ := by
      have h := congrArg ofBoolRing hmul
      rwa [ofBoolRing_mul] at h
    refine ⟨hS_ne, fun huniv ↦ ?_⟩
    have hx : x ∈ (∅ : Set X) := hinter ▸ ⟨huniv ▸ Set.mem_univ x, hxT⟩
    exact hx
  · have hSc_ne : (ofBoolRing S)ᶜ.Nonempty := Set.nonempty_compl.mpr hS_univ
    refine ⟨fun h0 ↦ hS_ne.ne_empty (congrArg ofBoolRing h0),
      toBoolRing (ofBoolRing S)ᶜ, fun h0 ↦ hSc_ne.ne_empty (congrArg ofBoolRing h0), ?_⟩
    apply ofBoolRing.injective
    rw [ofBoolRing_mul, ofBoolRing_toBoolRing, Set.inter_compl_self]
    rfl

section PrimeProductHelpers

private lemma mem_of_prime_dvd_prod {X : Type*} {p : X → ℕ} (hp_inj : Function.Injective p)
    (hp_prime : ∀ i, (p i).Prime) {s : Finset X} {i : X} (hdvd : p i ∣ ∏ j ∈ s, p j) :
    i ∈ s := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hdvd (hp_prime i).not_dvd_one
  | insert a t hat ih =>
    rw [Finset.prod_insert hat] at hdvd
    rcases (hp_prime i).dvd_mul.mp hdvd with hpa | hpt
    · have heq : p i = p a :=
        ((hp_prime a).eq_one_or_self_of_dvd (p i) hpa).resolve_left (hp_prime i).ne_one
      exact Finset.mem_insert.mpr (Or.inl (hp_inj heq))
    · exact Finset.mem_insert_of_mem (ih hpt)

private lemma prod_primes_dvd_prod_primes_iff {X : Type*} {p : X → ℕ}
    (hp_inj : Function.Injective p) (hp_prime : ∀ i, (p i).Prime) {s t : Finset X} :
    (∏ i ∈ s, p i) ∣ (∏ i ∈ t, p i) ↔ s ⊆ t :=
  ⟨fun hdvd _ his ↦ mem_of_prime_dvd_prod hp_inj hp_prime
    (dvd_trans (Finset.dvd_prod_of_mem p his) hdvd),
    Finset.prod_dvd_prod_of_subset s t p⟩

private lemma prod_primes_univ_dvd_mul_iff {X : Type*} [Fintype X] {p : X → ℕ}
    (hp_inj : Function.Injective p) (hp_prime : ∀ i, (p i).Prime) (s t : Finset X) :
    (∏ i : X, p i) ∣ (∏ i ∈ s, p i) * (∏ i ∈ t, p i) ↔
      ∀ i : X, i ∈ s ∨ i ∈ t := by
  classical
  refine ⟨fun hdvd i ↦ ?_, fun hall ↦ ?_⟩
  · have hpi : p i ∣ (∏ j ∈ s, p j) * (∏ j ∈ t, p j) :=
      dvd_trans (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) hdvd
    rcases (hp_prime i).dvd_mul.mp hpi with hs | ht
    · exact Or.inl (mem_of_prime_dvd_prod hp_inj hp_prime hs)
    · exact Or.inr (mem_of_prime_dvd_prod hp_inj hp_prime ht)
  · have hunion : s ∪ t = Finset.univ :=
      Finset.eq_univ_of_forall fun i ↦ Finset.mem_union.mpr (hall i)
    rw [← Finset.prod_union_inter, hunion]
    exact dvd_mul_right _ _

private lemma one_lt_prod_primes_of_nonempty {X : Type*} {p : X → ℕ}
    (hp_prime : ∀ i, (p i).Prime) {s : Finset X} (hs : s.Nonempty) :
    1 < ∏ i ∈ s, p i := by
  classical
  obtain ⟨i₀, hi₀⟩ := hs
  rw [← Finset.mul_prod_erase s p hi₀]
  have hge : 1 ≤ ∏ i ∈ s.erase i₀, p i :=
    Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hp_prime j).ne_zero)
  have hp2 : 2 ≤ p i₀ := (hp_prime i₀).two_le
  nlinarith

private lemma prod_primes_lt_univ_of_ne_univ {X : Type*} [Fintype X] {p : X → ℕ}
    (hp_prime : ∀ i, (p i).Prime) {s : Finset X} (hs : s ≠ Finset.univ) :
    ∏ i ∈ s, p i < ∏ i : X, p i := by
  classical
  have hdiff : (Finset.univ \ s).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hs
    exact le_antisymm (Finset.subset_univ s) (Finset.sdiff_eq_empty_iff_subset.mp hemp)
  have hgt : 1 < ∏ i ∈ Finset.univ \ s, p i := one_lt_prod_primes_of_nonempty hp_prime hdiff
  have hpos : 0 < ∏ i ∈ s, p i := Finset.prod_pos fun i _ ↦ (hp_prime i).pos
  have hmul : (∏ i ∈ Finset.univ \ s, p i) * (∏ i ∈ s, p i) = ∏ i : X, p i :=
    Finset.prod_sdiff (Finset.subset_univ s)
  nlinarith

private lemma squarefree_prod_primes {X : Type*} [Fintype X] {p : X → ℕ}
    (hp_inj : Function.Injective p) (hp_prime : ∀ i, (p i).Prime) :
    Squarefree (∏ i : X, p i) := by
  let s : Finset ℕ := Finset.univ.image p
  have hprod : ∏ q ∈ s, q = ∏ i : X, p i := Finset.prod_image fun _ _ _ _ h ↦ hp_inj h
  have hs_prime : ∀ q ∈ s, q.Prime := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact hp_prime i
  have hpf : (∏ q ∈ s, q).primeFactors = s := Nat.primeFactors_prod hs_prime
  have hsq : Squarefree (∏ q ∈ (∏ q ∈ s, q).primeFactors, q) :=
    Nat.squarefree_prod_primeFactors (∏ q ∈ s, q)
  rwa [hpf, hprod] at hsq

private lemma complFinset_ne_univ {X : Type*} [Fintype X]
    (A : Ring.nonZeroZeroDivisors (AsBoolRing (Set X)))
    [Fintype ((ofBoolRing A.1)ᶜ : Set X)] :
    ((ofBoolRing A.1)ᶜ : Set X).toFinset ≠ Finset.univ := by
  obtain ⟨⟨x, hx⟩, _⟩ := mem_nonZeroZeroDivisors_asBoolRing_set_iff.mp A.2
  intro hall
  have hmem : x ∈ ((ofBoolRing A.1)ᶜ : Set X).toFinset := by
    rw [hall]
    exact Finset.mem_univ x
  exact (Set.mem_compl_iff _ _).mp (Set.mem_toFinset.mp hmem) hx

private lemma compl_prod_mem_nonZeroZeroDivisors {X : Type*} [Fintype X] {p : X → ℕ}
    (hp_prime : ∀ i, (p i).Prime) (A : Ring.nonZeroZeroDivisors (AsBoolRing (Set X))) :
    ((∏ i ∈ @Finset.filter X (· ∉ ofBoolRing A.1) (Classical.decPred _) Finset.univ, p i :
        ℕ) : ZMod (∏ i : X, p i)) ∈
      Ring.nonZeroZeroDivisors (ZMod (∏ i : X, p i)) := by
  have : NeZero (∏ i : X, p i) := ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hp_prime i).ne_zero⟩
  obtain ⟨⟨x₀, hx₀⟩, hA_univ⟩ := mem_nonZeroZeroDivisors_asBoolRing_set_iff.mp A.2
  let cA : Finset X := @Finset.filter X (· ∉ ofBoolRing A.1) (Classical.decPred _) Finset.univ
  have hcA_ne : cA.Nonempty := by
    obtain ⟨x₁, hx₁⟩ := Set.nonempty_compl.mpr hA_univ
    exact ⟨x₁, (@Finset.mem_filter X _ (Classical.decPred _) Finset.univ x₁).mpr
      ⟨Finset.mem_univ x₁, hx₁⟩⟩
  have hcA_proper : cA ≠ Finset.univ := fun hall ↦ by
    have hmem : x₀ ∈ cA := hall ▸ Finset.mem_univ x₀
    exact ((@Finset.mem_filter X _ (Classical.decPred _) Finset.univ x₀).mp hmem).2 hx₀
  exact ZMod.natCast_mem_nonZeroZeroDivisors
    (Finset.prod_dvd_prod_of_subset cA Finset.univ p (Finset.subset_univ cA))
    (one_lt_prod_primes_of_nonempty hp_prime hcA_ne)
    (prod_primes_lt_univ_of_ne_univ hp_prime hcA_proper)

private lemma compl_prod_natCast_injective {X : Type*} [Fintype X] {p : X → ℕ}
    (hp_inj : Function.Injective p) (hp_prime : ∀ i, (p i).Prime) :
    Function.Injective (fun A : Ring.nonZeroZeroDivisors (AsBoolRing (Set X)) ↦
      ((∏ i ∈ @Finset.filter X (· ∉ ofBoolRing A.1) (Classical.decPred _) Finset.univ,
          p i : ℕ) : ZMod (∏ i : X, p i))) := by
  intro A B hAB
  dsimp only at hAB
  have : NeZero (∏ i : X, p i) := ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hp_prime i).ne_zero⟩
  let cA : Finset X := @Finset.filter X (· ∉ ofBoolRing A.1) (Classical.decPred _) Finset.univ
  let cB : Finset X := @Finset.filter X (· ∉ ofBoolRing B.1) (Classical.decPred _) Finset.univ
  obtain ⟨⟨xA, hxA⟩, _⟩ := mem_nonZeroZeroDivisors_asBoolRing_set_iff.mp A.2
  obtain ⟨⟨xB, hxB⟩, _⟩ := mem_nonZeroZeroDivisors_asBoolRing_set_iff.mp B.2
  have hcA_proper : cA ≠ Finset.univ := fun hall ↦
    ((@Finset.mem_filter X _ (Classical.decPred _) Finset.univ xA).mp
      (hall ▸ Finset.mem_univ xA : xA ∈ cA)).2 hxA
  have hcB_proper : cB ≠ Finset.univ := fun hall ↦
    ((@Finset.mem_filter X _ (Classical.decPred _) Finset.univ xB).mp
      (hall ▸ Finset.mem_univ xB : xB ∈ cB)).2 hxB
  have hval := congrArg ZMod.val hAB
  change ((∏ i ∈ cA, p i : ℕ) : ZMod (∏ i : X, p i)).val =
    ((∏ i ∈ cB, p i : ℕ) : ZMod (∏ i : X, p i)).val at hval
  rw [ZMod.val_natCast_of_lt (prod_primes_lt_univ_of_ne_univ hp_prime hcA_proper),
    ZMod.val_natCast_of_lt (prod_primes_lt_univ_of_ne_univ hp_prime hcB_proper)] at hval
  have hfin_eq : cA = cB := le_antisymm
    ((prod_primes_dvd_prod_primes_iff hp_inj hp_prime).mp (dvd_of_eq hval))
    ((prod_primes_dvd_prod_primes_iff hp_inj hp_prime).mp (dvd_of_eq hval.symm))
  apply Subtype.ext
  apply ofBoolRing.injective
  ext x
  have hmem := Finset.ext_iff.mp hfin_eq x
  simpa only [cA, cB, Finset.mem_filter, Finset.mem_univ, true_and, not_iff_not] using hmem

end PrimeProductHelpers

/-! ### 2. Induced Embedding of Power-Set Boolean Zero-Divisor Graphs into `Γ(ℤ_n)` -/

section BooleanIntoZMod

/-- Explicit induced-subgraph embedding from the zero-divisor graph of the power-set Boolean ring
`AsBoolRing (Set X)` into `SimpleGraph.zeroDivisorGraph (ZMod (∏ i : X, p i))` for an injective
family of primes `p : X → ℕ`, sending each nonempty proper subset `A ⊆ X` to
`((∏ i ∈ Aᶜ, p i : ℕ) : ZMod (∏ i : X, p i))`. -/
noncomputable def embeddingZeroDivisorGraphAsBoolRingProdPrimes {X : Type*} [Fintype X]
    {p : X → ℕ} (hp_inj : Function.Injective p) (hp_prime : ∀ i, (p i).Prime) :
    zeroDivisorGraph (AsBoolRing (Set X)) ↪g zeroDivisorGraph (ZMod (∏ i : X, p i)) where
  toFun A :=
    ⟨((∏ i ∈ @Finset.filter X (· ∉ ofBoolRing A.1) (Classical.decPred _) Finset.univ, p i :
        ℕ) : ZMod (∏ i : X, p i)),
      by exact compl_prod_mem_nonZeroZeroDivisors hp_prime A⟩
  inj' A B hAB := by exact compl_prod_natCast_injective hp_inj hp_prime (congrArg Subtype.val hAB)
  map_rel_iff' {A B} := by
    let c : Ring.nonZeroZeroDivisors (AsBoolRing (Set X)) → Finset X := fun C ↦
      @Finset.filter X (· ∉ ofBoolRing C.1) (Classical.decPred _) Finset.univ
    change (zeroDivisorGraph (ZMod (∏ i : X, p i))).Adj ⟨((∏ i ∈ c A, p i : ℕ) : ZMod _), _⟩
      ⟨((∏ i ∈ c B, p i : ℕ) : ZMod _), _⟩ ↔ (zeroDivisorGraph (AsBoolRing (Set X))).Adj A B
    rw [zeroDivisorGraph_adj_iff_val_ne, zeroDivisorGraph_adj,
      (compl_prod_natCast_injective hp_inj hp_prime).ne_iff, ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff, prod_primes_univ_dvd_mul_iff hp_inj hp_prime]
    refine and_congr_right fun _ ↦ ?_
    have hmul_zero : A.1 * B.1 = 0 ↔ ∀ i : X, i ∉ ofBoolRing A.1 ∨ i ∉ ofBoolRing B.1 := by
      refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
      · have hinter : ofBoolRing A.1 ∩ ofBoolRing B.1 = ∅ := by
          have hc := congrArg ofBoolRing h
          rwa [ofBoolRing_mul] at hc
        by_cases hiA : i ∈ ofBoolRing A.1
        · exact Or.inr fun hiB ↦ by
            have him : i ∈ (∅ : Set X) := hinter ▸ ⟨hiA, hiB⟩
            exact him
        · exact Or.inl hiA
      · apply ofBoolRing.injective
        rw [ofBoolRing_mul]
        change ofBoolRing A.1 ∩ ofBoolRing B.1 = ∅
        ext i
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hiA, hiB⟩
        exact (h i).elim (fun hna ↦ hna hiA) (fun hnb ↦ hnb hiB)
    rw [hmul_zero]
    simp only [c, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp] theorem coe_embeddingZeroDivisorGraphAsBoolRingProdPrimes_apply {X : Type*} [Fintype X]
    {p : X → ℕ} (hp_inj : Function.Injective p) (hp_prime : ∀ i, (p i).Prime)
    (A : Ring.nonZeroZeroDivisors (AsBoolRing (Set X)))
    [Fintype ((ofBoolRing A.1)ᶜ : Set X)] :
    ((embeddingZeroDivisorGraphAsBoolRingProdPrimes hp_inj hp_prime A :
        Ring.nonZeroZeroDivisors (ZMod (∏ i : X, p i))) : ZMod (∏ i : X, p i)) =
      ((∏ i ∈ ((ofBoolRing A.1)ᶜ : Set X).toFinset, p i : ℕ) : ZMod (∏ i : X, p i)) := by
  dsimp only [embeddingZeroDivisorGraphAsBoolRingProdPrimes]
  apply congrArg (Nat.cast : ℕ → ZMod (∏ i : X, p i))
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset, Set.mem_compl_iff]

/-- Piecewise-product evaluation of
`Papers.arxiv_2207_11741.embeddingZeroDivisorGraphAsBoolRingProdPrimes`. -/
theorem coe_embeddingZeroDivisorGraphAsBoolRingProdPrimes_apply_ite {X : Type*} [Fintype X]
    {p : X → ℕ} (hp_inj : Function.Injective p) (hp_prime : ∀ i, (p i).Prime)
    (A : Ring.nonZeroZeroDivisors (AsBoolRing (Set X)))
    [DecidablePred (· ∈ ofBoolRing A.1)] :
    ((embeddingZeroDivisorGraphAsBoolRingProdPrimes hp_inj hp_prime A :
        Ring.nonZeroZeroDivisors (ZMod (∏ i : X, p i))) : ZMod (∏ i : X, p i)) =
      ((∏ i : X, (if i ∈ ofBoolRing A.1 then 1 else p i) : ℕ) : ZMod (∏ i : X, p i)) := by
  rw [coe_embeddingZeroDivisorGraphAsBoolRingProdPrimes_apply]
  congr 1
  have hfilter : ((ofBoolRing A.1)ᶜ : Set X).toFinset =
      Finset.univ.filter (fun i : X ↦ i ∉ ofBoolRing A.1) := by
    ext i
    simp [Set.mem_toFinset]
  rw [hfilter, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ ofBoolRing A.1 <;> simp [hi]

/-- Representative `ZMod.val` of
`Papers.arxiv_2207_11741.embeddingZeroDivisorGraphAsBoolRingProdPrimes A`, equal to the exact
natural product `∏ i ∈ (ofBoolRing A.1)ᶜ, p i` since `A` is nonempty. -/
theorem val_coe_embeddingZeroDivisorGraphAsBoolRingProdPrimes_apply {X : Type*} [Fintype X]
    {p : X → ℕ} (hp_inj : Function.Injective p) (hp_prime : ∀ i, (p i).Prime)
    (A : Ring.nonZeroZeroDivisors (AsBoolRing (Set X)))
    [Fintype ((ofBoolRing A.1)ᶜ : Set X)] :
    ((embeddingZeroDivisorGraphAsBoolRingProdPrimes hp_inj hp_prime A :
        Ring.nonZeroZeroDivisors (ZMod (∏ i : X, p i))) : ZMod (∏ i : X, p i)).val =
      ∏ i ∈ ((ofBoolRing A.1)ᶜ : Set X).toFinset, p i := by
  have : NeZero (∏ i : X, p i) := ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hp_prime i).ne_zero⟩
  rw [coe_embeddingZeroDivisorGraphAsBoolRingProdPrimes_apply,
    ZMod.val_natCast_of_lt
      (prod_primes_lt_univ_of_ne_univ hp_prime (complFinset_ne_univ A))]

/-- Explicit induced-subgraph embedding from the zero-divisor graph of the power-set Boolean ring
on `n.primeFactors` into `SimpleGraph.zeroDivisorGraph (ZMod n)` for any squarefree integer `n`. -/
noncomputable def embeddingZeroDivisorGraphAsBoolRingPrimeFactors {n : ℕ} (hn : Squarefree n) :
    zeroDivisorGraph (AsBoolRing (Set n.primeFactors)) ↪g zeroDivisorGraph (ZMod n) :=
  have hprod : (∏ p : n.primeFactors, (p : ℕ)) = n :=
    (Finset.prod_coe_sort n.primeFactors id).trans (Nat.prod_primeFactors_of_squarefree hn)
  (ZMod.ringEquivCongr hprod).zeroDivisorGraphIso.toEmbedding.comp
    (embeddingZeroDivisorGraphAsBoolRingProdPrimes Subtype.val_injective
      fun p ↦ Nat.prime_of_mem_primeFactors p.2)

@[simp] theorem coe_embeddingZeroDivisorGraphAsBoolRingPrimeFactors_apply {n : ℕ}
    (hn : Squarefree n) (A : Ring.nonZeroZeroDivisors (AsBoolRing (Set n.primeFactors)))
    [Fintype ((ofBoolRing A.1)ᶜ : Set n.primeFactors)] :
    ((embeddingZeroDivisorGraphAsBoolRingPrimeFactors hn A :
        Ring.nonZeroZeroDivisors (ZMod n)) : ZMod n) =
      ((∏ p ∈ ((ofBoolRing A.1)ᶜ : Set n.primeFactors).toFinset, (p : ℕ) : ℕ) : ZMod n) := by
  change ZMod.ringEquivCongr _ ((embeddingZeroDivisorGraphAsBoolRingProdPrimes _ _ A).1) = _
  rw [coe_embeddingZeroDivisorGraphAsBoolRingProdPrimes_apply, map_natCast]
  rfl

private noncomputable def asBoolRingSetRingEquivOfEquiv {X Y : Type*} (e : X ≃ Y) :
    AsBoolRing (Set X) ≃+* AsBoolRing (Set Y) :=
  (asBoolRingSetPiZModTwo X).trans
    ((RingEquiv.piCongrLeft' (fun _ ↦ ZMod 2) e).trans
      (asBoolRingSetPiZModTwo Y).symm)

/-- For any finite type `X` and squarefree integer `n` with `n.primeFactors.card = Nat.card X`,
the zero-divisor graph of `AsBoolRing (Set X)` embeds as an induced subgraph into
`SimpleGraph.zeroDivisorGraph (ZMod n)`. -/
theorem nonempty_embedding_zeroDivisorGraph_asBoolRing_zmod {X : Type*} [Finite X] {n : ℕ}
    (hn : Squarefree n) (hcard : n.primeFactors.card = Nat.card X) :
    Nonempty (zeroDivisorGraph (AsBoolRing (Set X)) ↪g zeroDivisorGraph (ZMod n)) := by
  have hcard_pf : Nat.card n.primeFactors = Nat.card X := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, hcard]
  let e : X ≃ n.primeFactors :=
    (Finite.equivFin X).trans ((finCongr hcard_pf.symm).trans (Finite.equivFin n.primeFactors).symm)
  exact ⟨(embeddingZeroDivisorGraphAsBoolRingPrimeFactors hn).comp
    (asBoolRingSetRingEquivOfEquiv e).zeroDivisorGraphIso.toEmbedding⟩

/-- For any `m : ℕ` and squarefree integer `n` with `m` prime divisors (`n.primeFactors.card = m`),
the zero-divisor graph of the power-set Boolean ring `AsBoolRing (Set (Fin m))` embeds as an
induced subgraph into `SimpleGraph.zeroDivisorGraph (ZMod n)`. -/
theorem nonempty_embedding_zeroDivisorGraph_asBoolRing_fin_zmod {m n : ℕ} (hn : Squarefree n)
    (hm : n.primeFactors.card = m) :
    Nonempty (zeroDivisorGraph (AsBoolRing (Set (Fin m))) ↪g zeroDivisorGraph (ZMod n)) :=
  nonempty_embedding_zeroDivisorGraph_asBoolRing_zmod hn (hm.trans (Nat.card_fin m).symm)

/-- For any `m : ℕ` and squarefree integer `n` with `m` prime divisors (`n.primeFactors.card = m`),
the zero-divisor graph of the power-set Boolean ring on `{1, 2, ..., m}` (`Set.Icc 1 m`) embeds as
an induced subgraph into `SimpleGraph.zeroDivisorGraph (ZMod n)`. -/
theorem nonempty_embedding_zeroDivisorGraph_asBoolRing_icc_zmod {m n : ℕ} (hn : Squarefree n)
    (hm : n.primeFactors.card = m) :
    Nonempty (zeroDivisorGraph (AsBoolRing (Set (Set.Icc 1 m))) ↪g zeroDivisorGraph (ZMod n)) := by
  let eIcc : Set.Icc 1 m ≃ Fin m :=
    { toFun x := ⟨x.1 - 1, by have := x.2.1; have := x.2.2; omega⟩
      invFun i := ⟨i.val + 1, ⟨by omega, by omega⟩⟩
      left_inv x := Subtype.ext (by have := x.2.1; dsimp only; omega)
      right_inv i := Fin.ext (by dsimp only; omega) }
  have : Finite (Set.Icc 1 m) := Finite.of_equiv (Fin m) eIcc.symm
  refine nonempty_embedding_zeroDivisorGraph_asBoolRing_zmod hn ?_
  rw [Nat.card_congr eIcc, Nat.card_fin, hm]

end BooleanIntoZMod

/-! ### 3. Chinese Remainder Equivalence, Products of Distinct Finite Fields, and Reduced Rings -/

private lemma bijective_pi_castHom_of_injective_prime {X : Type*} [Fintype X] {p : X → ℕ}
    (hp_inj : Function.Injective p) (hp_prime : ∀ i, (p i).Prime) :
    Function.Bijective (RingHom.pi fun i : X ↦
      ZMod.castHom (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) (ZMod (p i))) := by
  have hcop : Pairwise (Function.onFun Nat.Coprime p) := fun _ _ hij ↦
    (Nat.coprime_primes (hp_prime _) (hp_prime _)).mpr (hp_inj.ne hij)
  have heq : (RingHom.pi fun i : X ↦
      ZMod.castHom (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) (ZMod (p i)) :
        ZMod (∏ i : X, p i) → ∀ i : X, ZMod (p i)) = ZMod.prodEquivPi p hcop := by
    ext x i
    exact (ZMod.prodEquivPi_apply p hcop x i).symm
  rw [heq]
  exact (ZMod.prodEquivPi p hcop).bijective

/-- Chinese Remainder ring isomorphism identifying `ZMod (∏ i : X, p i)` with the product ring
`∀ i : X, ZMod (p i)` for an injective family of primes `p : X → ℕ`. -/
noncomputable def zmodProdPrimesRingEquiv {X : Type*} [Fintype X] {p : X → ℕ}
    (hp_inj : Function.Injective p) (hp_prime : ∀ i, (p i).Prime) :
    ZMod (∏ i : X, p i) ≃+* ∀ i : X, ZMod (p i) :=
  RingEquiv.ofBijective
    (RingHom.pi fun i : X ↦
      ZMod.castHom (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) (ZMod (p i)))
    (by exact bijective_pi_castHom_of_injective_prime hp_inj hp_prime)

@[simp] theorem zmodProdPrimesRingEquiv_apply {X : Type*} [Fintype X] {p : X → ℕ}
    (hp_inj : Function.Injective p) (hp_prime : ∀ i, (p i).Prime)
    (x : ZMod (∏ i : X, p i)) (i : X) :
    zmodProdPrimesRingEquiv hp_inj hp_prime x i =
      ZMod.castHom (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) (ZMod (p i)) x := rfl

/-- Action of `Papers.arxiv_2207_11741.zmodProdPrimesRingEquiv` on a natural-number cast. -/
theorem zmodProdPrimesRingEquiv_natCast {X : Type*} [Fintype X] {p : X → ℕ}
    (hp_inj : Function.Injective p) (hp_prime : ∀ i, (p i).Prime) (k : ℕ) (i : X) :
    zmodProdPrimesRingEquiv hp_inj hp_prime (k : ZMod (∏ j : X, p j)) i =
      (k : ZMod (p i)) := by
  rw [zmodProdPrimesRingEquiv_apply, map_natCast]

section DistinctFiniteFieldsAndReduced

private lemma isEmpty_ringEquiv_zmod_of_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : IsEmpty (ZMod p ≃+* ZMod q) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  refine ⟨fun e ↦ hpq ?_⟩
  simpa [ZMod.card] using Fintype.card_congr e.toEquiv

/-- Every finite graph `G` embeds as an induced subgraph into the zero-divisor graph of a finite
product `∀ i : Fin m, ZMod (p i)` of pairwise non-isomorphic prime fields. -/
theorem exists_prod_distinct_zmod_prime_zeroDivisorGraph_embedding {V : Type u} [Finite V]
    (G : SimpleGraph V) :
    ∃ (m : ℕ) (p : Fin m → ℕ),
      Function.Injective p ∧ (∀ i, (p i).Prime) ∧
        (∀ ⦃i j⦄, i ≠ j → IsEmpty (ZMod (p i) ≃+* ZMod (p j))) ∧
        Nonempty (G ↪g zeroDivisorGraph (∀ i : Fin m, ZMod (p i))) := by
  obtain ⟨m, _, ⟨f₁⟩⟩ := exists_pos_pi_zmod_two_zeroDivisorGraph_embedding G
  let p : Fin m → ℕ := fun i ↦ Nat.nth Nat.Prime i.val
  have hp_inj : Function.Injective p :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.comp Fin.val_injective
  have hp_prime : ∀ i, (p i).Prime :=
    fun i ↦ Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.val
  let fBool : G ↪g zeroDivisorGraph (AsBoolRing (Set (Fin m))) :=
    (asBoolRingSetPiZModTwo (Fin m)).symm.zeroDivisorGraphIso.toEmbedding.comp f₁
  let fZMod : zeroDivisorGraph (AsBoolRing (Set (Fin m))) ↪g
      zeroDivisorGraph (ZMod (∏ i : Fin m, p i)) :=
    embeddingZeroDivisorGraphAsBoolRingProdPrimes hp_inj hp_prime
  let fCRT : zeroDivisorGraph (ZMod (∏ i : Fin m, p i)) ↪g
      zeroDivisorGraph (∀ i : Fin m, ZMod (p i)) :=
    (zmodProdPrimesRingEquiv hp_inj hp_prime).zeroDivisorGraphIso.toEmbedding
  exact ⟨m, p, hp_inj, hp_prime,
    fun i j hij ↦ isEmpty_ringEquiv_zmod_of_prime_ne (hp_prime i) (hp_prime j) (hp_inj.ne hij),
    ⟨fCRT.comp (fZMod.comp fBool)⟩⟩

/-- Universe-polymorphic product-of-distinct-finite-fields universality: every finite graph
`G : SimpleGraph V` (`V : Type u`) embeds as an induced subgraph into the zero-divisor graph of a
finite product `∀ i : Fin m, K i` of pairwise non-isomorphic finite fields in universe `u`. -/
theorem exists_prod_distinct_finiteField_zeroDivisorGraph_embedding_univ {V : Type u} [Finite V]
    (G : SimpleGraph V) :
    ∃ (m : ℕ) (K : Fin m → Type u) (_ : ∀ i, Field (K i)) (_ : ∀ i, Finite (K i)),
      (∀ ⦃i j⦄, i ≠ j → IsEmpty (K i ≃+* K j)) ∧
        Nonempty (G ↪g zeroDivisorGraph (∀ i : Fin m, K i)) := by
  obtain ⟨m, p, _, hp_prime, hnoniso, ⟨f⟩⟩ :=
    exists_prod_distinct_zmod_prime_zeroDivisorGraph_embedding G
  let instField : ∀ i : Fin m, Field (ULift.{u} (ZMod (p i))) := fun i ↦ by
    let _ : Fact (p i).Prime := ⟨hp_prime i⟩
    infer_instance
  let instFin : ∀ i : Fin m, Finite (ULift.{u} (ZMod (p i))) := fun i ↦ by
    have : NeZero (p i) := ⟨(hp_prime i).ne_zero⟩
    infer_instance
  let eLift : (∀ i : Fin m, ZMod (p i)) ≃+* ∀ i : Fin m, ULift.{u} (ZMod (p i)) :=
    RingEquiv.piCongrRight fun _ ↦ ULift.ringEquiv.symm
  refine ⟨m, fun i ↦ ULift.{u} (ZMod (p i)), instField, instFin, fun i j hij ↦ ?_,
    ⟨eLift.zeroDivisorGraphIso.toEmbedding.comp f⟩⟩
  exact ⟨fun e ↦ (hnoniso hij).false (ULift.ringEquiv.symm.trans (e.trans ULift.ringEquiv))⟩

/-- Every finite graph `G` embeds as an induced subgraph into the zero-divisor graph of a finite
product of pairwise non-isomorphic finite fields in `Type`. -/
theorem exists_prod_distinct_finiteField_zeroDivisorGraph_embedding {V : Type u} [Finite V]
    (G : SimpleGraph V) :
    ∃ (m : ℕ) (K : Fin m → Type) (_ : ∀ i, Field (K i)) (_ : ∀ i, Finite (K i)),
      (∀ ⦃i j⦄, i ≠ j → IsEmpty (K i ≃+* K j)) ∧
        Nonempty (G ↪g zeroDivisorGraph (∀ i : Fin m, K i)) := by
  obtain ⟨m, p, _, hp_prime, hnoniso, ⟨f⟩⟩ :=
    exists_prod_distinct_zmod_prime_zeroDivisorGraph_embedding G
  let instField : ∀ i : Fin m, Field (ZMod (p i)) := fun i ↦ by
    let _ : Fact (p i).Prime := ⟨hp_prime i⟩
    infer_instance
  let instFin : ∀ i : Fin m, Finite (ZMod (p i)) := fun i ↦ by
    have : NeZero (p i) := ⟨(hp_prime i).ne_zero⟩
    infer_instance
  exact ⟨m, fun i ↦ ZMod (p i), instField, instFin, hnoniso, ⟨f⟩⟩

/-- The class of zero-divisor graphs of finite products of pairwise non-isomorphic finite fields
in universe `u`. -/
def distinctFiniteFieldProdZeroDivisorGraphClass : Set (Σ W : Type u, SimpleGraph W) :=
  {H | ∃ (m : ℕ) (K : Fin m → Type u) (_ : ∀ i, Field (K i)) (_ : ∀ i, Finite (K i)),
    (∀ ⦃i j⦄, i ≠ j → IsEmpty (K i ≃+* K j)) ∧
      H = ⟨Ring.nonZeroZeroDivisors (∀ i : Fin m, K i), zeroDivisorGraph (∀ i : Fin m, K i)⟩}

/-- Definitional equality for
`Papers.arxiv_2207_11741.distinctFiniteFieldProdZeroDivisorGraphClass`. -/
theorem distinctFiniteFieldProdZeroDivisorGraphClass_def :
    distinctFiniteFieldProdZeroDivisorGraphClass.{u} =
      {H | ∃ (m : ℕ) (K : Fin m → Type u) (_ : ∀ i, Field (K i)) (_ : ∀ i, Finite (K i)),
        (∀ ⦃i j⦄, i ≠ j → IsEmpty (K i ≃+* K j)) ∧
          H = ⟨Ring.nonZeroZeroDivisors (∀ i : Fin m, K i),
            zeroDivisorGraph (∀ i : Fin m, K i)⟩} := rfl

@[simp, grind =] theorem mem_distinctFiniteFieldProdZeroDivisorGraphClass_iff
    {H : Σ W : Type u, SimpleGraph W} :
    H ∈ distinctFiniteFieldProdZeroDivisorGraphClass.{u} ↔
      ∃ (m : ℕ) (K : Fin m → Type u) (_ : ∀ i, Field (K i)) (_ : ∀ i, Finite (K i)),
        (∀ ⦃i j⦄, i ≠ j → IsEmpty (K i ≃+* K j)) ∧
          H = ⟨Ring.nonZeroZeroDivisors (∀ i : Fin m, K i),
            zeroDivisorGraph (∀ i : Fin m, K i)⟩ := Iff.rfl

/-- The class `Papers.arxiv_2207_11741.distinctFiniteFieldProdZeroDivisorGraphClass` of
zero-divisor graphs of finite products of pairwise non-isomorphic finite fields is universal. -/
theorem isUniversalGraphClass_distinctFiniteFieldProdZeroDivisorGraphs :
    IsUniversalGraphClass distinctFiniteFieldProdZeroDivisorGraphClass.{u} := by
  rw [isUniversalGraphClass_iff]
  intro V _ G
  obtain ⟨m, K, instField, instFin, hnoniso, ⟨f⟩⟩ :=
    exists_prod_distinct_finiteField_zeroDivisorGraph_embedding_univ G
  exact ⟨⟨Ring.nonZeroZeroDivisors (∀ i : Fin m, K i), zeroDivisorGraph (∀ i : Fin m, K i)⟩,
    ⟨m, K, instField, instFin, hnoniso, rfl⟩, ⟨f⟩⟩

/-- Universe-polymorphic universality of finite reduced commutative rings: every finite graph
`G : SimpleGraph V` (`V : Type u`) embeds as an induced subgraph into the zero-divisor graph of a
finite reduced commutative ring `R : Type u`. -/
theorem exists_finite_reduced_commRing_zeroDivisorGraph_embedding_univ {V : Type u} [Finite V]
    (G : SimpleGraph V) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Finite R) (_ : IsReduced R),
      Nonempty (G ↪g zeroDivisorGraph R) := by
  obtain ⟨m, K, instField, instFin, _, ⟨f⟩⟩ :=
    exists_prod_distinct_finiteField_zeroDivisorGraph_embedding_univ G
  exact ⟨∀ i : Fin m, K i, inferInstance, inferInstance, inferInstance, ⟨f⟩⟩

/-- Every finite graph `G` embeds as an induced subgraph into the zero-divisor graph of a finite
reduced commutative ring `R : Type`. -/
theorem exists_finite_reduced_commRing_zeroDivisorGraph_embedding {V : Type u} [Finite V]
    (G : SimpleGraph V) :
    ∃ (R : Type) (_ : CommRing R) (_ : Finite R) (_ : IsReduced R),
      Nonempty (G ↪g zeroDivisorGraph R) := by
  obtain ⟨m, K, instField, instFin, _, ⟨f⟩⟩ :=
    exists_prod_distinct_finiteField_zeroDivisorGraph_embedding G
  exact ⟨∀ i : Fin m, K i, inferInstance, inferInstance, inferInstance, ⟨f⟩⟩

/-- The class of zero-divisor graphs of finite reduced commutative rings in universe `u`. -/
def reducedZeroDivisorGraphClass : Set (Σ W : Type u, SimpleGraph W) :=
  {H | ∃ (R : Type u) (_ : CommRing R) (_ : Finite R) (_ : IsReduced R),
    H = ⟨Ring.nonZeroZeroDivisors R, zeroDivisorGraph R⟩}

/-- Definitional equality for `Papers.arxiv_2207_11741.reducedZeroDivisorGraphClass`. -/
theorem reducedZeroDivisorGraphClass_def :
    reducedZeroDivisorGraphClass.{u} =
      {H | ∃ (R : Type u) (_ : CommRing R) (_ : Finite R) (_ : IsReduced R),
        H = ⟨Ring.nonZeroZeroDivisors R, zeroDivisorGraph R⟩} := rfl

@[simp, grind =] theorem mem_reducedZeroDivisorGraphClass_iff
    {H : Σ W : Type u, SimpleGraph W} :
    H ∈ reducedZeroDivisorGraphClass.{u} ↔
      ∃ (R : Type u) (_ : CommRing R) (_ : Finite R) (_ : IsReduced R),
        H = ⟨Ring.nonZeroZeroDivisors R, zeroDivisorGraph R⟩ := Iff.rfl

/-- Every zero-divisor graph of a finite product of pairwise non-isomorphic finite fields belongs
to `Papers.arxiv_2207_11741.reducedZeroDivisorGraphClass`. -/
theorem distinctFiniteFieldProd_subset_reducedZeroDivisorGraphClass :
    distinctFiniteFieldProdZeroDivisorGraphClass.{u} ⊆ reducedZeroDivisorGraphClass.{u} := by
  intro H hH
  rw [mem_distinctFiniteFieldProdZeroDivisorGraphClass_iff] at hH
  obtain ⟨m, K, instField, instFin, _, rfl⟩ := hH
  exact ⟨∀ i : Fin m, K i, inferInstance, inferInstance, inferInstance, rfl⟩

private lemma isReduced_of_booleanRing (R : Type u) [BooleanRing R] : IsReduced R := by
  refine ⟨fun x ⟨n, hn⟩ ↦ ?_⟩
  induction n with
  | zero =>
    rw [pow_zero] at hn
    calc x = x * 1 := (mul_one x).symm
      _ = x * 0 := by rw [hn]
      _ = 0 := mul_zero x
  | succ k ih =>
    cases k with
    | zero => simpa using hn
    | succ m =>
      apply ih
      rwa [pow_succ, pow_succ, mul_assoc, BooleanRing.mul_self, ← pow_succ] at hn

/-- Every zero-divisor graph of a finite Boolean ring belongs to
`Papers.arxiv_2207_11741.reducedZeroDivisorGraphClass`. -/
theorem boolean_subset_reducedZeroDivisorGraphClass :
    booleanZeroDivisorGraphClass.{u} ⊆ reducedZeroDivisorGraphClass.{u} := by
  intro H hH
  rw [mem_booleanZeroDivisorGraphClass_iff] at hH
  obtain ⟨R, _, _, rfl⟩ := hH
  exact ⟨R, inferInstance, inferInstance, isReduced_of_booleanRing R, rfl⟩

/-- The class `Papers.arxiv_2207_11741.reducedZeroDivisorGraphClass` of zero-divisor graphs of
finite reduced commutative rings is universal. -/
theorem isUniversalGraphClass_reducedZeroDivisorGraphs :
    IsUniversalGraphClass reducedZeroDivisorGraphClass.{u} := by
  rw [isUniversalGraphClass_iff]
  intro V _ G
  obtain ⟨H, hH, hf⟩ := isUniversalGraphClass_distinctFiniteFieldProdZeroDivisorGraphs V G
  exact ⟨H, distinctFiniteFieldProd_subset_reducedZeroDivisorGraphClass hH, hf⟩

end DistinctFiniteFieldsAndReduced

/-! ### 4. Universality of Integer Residue Rings `ZMod n` and Squarefree Moduli -/

section SquarefreeZModUniversality

/-- Every finite graph `G` embeds as an induced subgraph into
`SimpleGraph.zeroDivisorGraph (ZMod n)` for some squarefree integer `n : ℕ`. -/
theorem exists_squarefree_zmod_zeroDivisorGraph_embedding {V : Type u} [Finite V]
    (G : SimpleGraph V) :
    ∃ n : ℕ, Squarefree n ∧ Nonempty (G ↪g zeroDivisorGraph (ZMod n)) := by
  obtain ⟨m, _, ⟨f₁⟩⟩ := exists_pos_pi_zmod_two_zeroDivisorGraph_embedding G
  let p : Fin m → ℕ := fun i ↦ Nat.nth Nat.Prime i.val
  have hp_inj : Function.Injective p :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.comp Fin.val_injective
  have hp_prime : ∀ i, (p i).Prime :=
    fun i ↦ Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.val
  let fBool : G ↪g zeroDivisorGraph (AsBoolRing (Set (Fin m))) :=
    (asBoolRingSetPiZModTwo (Fin m)).symm.zeroDivisorGraphIso.toEmbedding.comp f₁
  exact ⟨∏ i : Fin m, p i, squarefree_prod_primes hp_inj hp_prime,
    ⟨(embeddingZeroDivisorGraphAsBoolRingProdPrimes hp_inj hp_prime).comp fBool⟩⟩

/-- Every finite graph `G` embeds as an induced subgraph into
`SimpleGraph.zeroDivisorGraph (ZMod n)` for some nonzero modulus `n : ℕ` (`[NeZero n]`). -/
theorem exists_zmod_zeroDivisorGraph_embedding {V : Type u} [Finite V] (G : SimpleGraph V) :
    ∃ (n : ℕ) (_ : NeZero n), Nonempty (G ↪g zeroDivisorGraph (ZMod n)) := by
  obtain ⟨n, hn, hf⟩ := exists_squarefree_zmod_zeroDivisorGraph_embedding G
  exact ⟨n, ⟨hn.ne_zero⟩, hf⟩

/-- The class of zero-divisor graphs of squarefree integer residue rings `ZMod n`. -/
def squarefreeZModZeroDivisorGraphClass : Set (Σ W : Type, SimpleGraph W) :=
  {H | ∃ n : ℕ, Squarefree n ∧
    H = ⟨Ring.nonZeroZeroDivisors (ZMod n), zeroDivisorGraph (ZMod n)⟩}

/-- Definitional equality for `Papers.arxiv_2207_11741.squarefreeZModZeroDivisorGraphClass`. -/
theorem squarefreeZModZeroDivisorGraphClass_def :
    squarefreeZModZeroDivisorGraphClass =
      {H | ∃ n : ℕ, Squarefree n ∧
        H = ⟨Ring.nonZeroZeroDivisors (ZMod n), zeroDivisorGraph (ZMod n)⟩} := rfl

@[simp, grind =] theorem mem_squarefreeZModZeroDivisorGraphClass_iff
    {H : Σ W : Type, SimpleGraph W} :
    H ∈ squarefreeZModZeroDivisorGraphClass ↔
      ∃ n : ℕ, Squarefree n ∧
        H = ⟨Ring.nonZeroZeroDivisors (ZMod n), zeroDivisorGraph (ZMod n)⟩ := Iff.rfl

/-- The class of zero-divisor graphs of finite integer residue rings `ZMod n` (`[NeZero n]`). -/
def zmodZeroDivisorGraphClass : Set (Σ W : Type, SimpleGraph W) :=
  {H | ∃ (n : ℕ) (_ : NeZero n),
    H = ⟨Ring.nonZeroZeroDivisors (ZMod n), zeroDivisorGraph (ZMod n)⟩}

/-- Definitional equality for `Papers.arxiv_2207_11741.zmodZeroDivisorGraphClass`. -/
theorem zmodZeroDivisorGraphClass_def :
    zmodZeroDivisorGraphClass =
      {H | ∃ (n : ℕ) (_ : NeZero n),
        H = ⟨Ring.nonZeroZeroDivisors (ZMod n), zeroDivisorGraph (ZMod n)⟩} := rfl

@[simp, grind =] theorem mem_zmodZeroDivisorGraphClass_iff {H : Σ W : Type, SimpleGraph W} :
    H ∈ zmodZeroDivisorGraphClass ↔
      ∃ (n : ℕ) (_ : NeZero n),
        H = ⟨Ring.nonZeroZeroDivisors (ZMod n), zeroDivisorGraph (ZMod n)⟩ := Iff.rfl

/-- Every squarefree `ZMod n` zero-divisor graph belongs to
`Papers.arxiv_2207_11741.zmodZeroDivisorGraphClass` (since every squarefree integer is nonzero).
-/
theorem squarefreeZMod_subset_zmodZeroDivisorGraphClass :
    squarefreeZModZeroDivisorGraphClass ⊆ zmodZeroDivisorGraphClass := by
  rintro _ ⟨n, hn, rfl⟩
  exact ⟨n, ⟨hn.ne_zero⟩, rfl⟩

/-- Every squarefree `ZMod n` zero-divisor graph belongs to
`Papers.arxiv_2207_11741.reducedZeroDivisorGraphClass` in `Type`. -/
theorem squarefreeZMod_subset_reducedZeroDivisorGraphClass :
    squarefreeZModZeroDivisorGraphClass ⊆ reducedZeroDivisorGraphClass.{0} := by
  rintro _ ⟨n, hn, rfl⟩
  have : NeZero n := ⟨hn.ne_zero⟩
  have : Fact (Squarefree n) := ⟨hn⟩
  exact ⟨ZMod n, inferInstance, inferInstance, inferInstance, rfl⟩

/-- The class `Papers.arxiv_2207_11741.squarefreeZModZeroDivisorGraphClass` of zero-divisor
graphs of squarefree integer residue rings `ZMod n` is universal. -/
theorem isUniversalGraphClass_squarefreeZModZeroDivisorGraphs :
    IsUniversalGraphClass squarefreeZModZeroDivisorGraphClass := by
  rw [isUniversalGraphClass_iff]
  intro V _ G
  obtain ⟨n, hn, ⟨f⟩⟩ := exists_squarefree_zmod_zeroDivisorGraph_embedding G
  exact ⟨⟨Ring.nonZeroZeroDivisors (ZMod n), zeroDivisorGraph (ZMod n)⟩, ⟨n, hn, rfl⟩, ⟨f⟩⟩

/-- The class `Papers.arxiv_2207_11741.zmodZeroDivisorGraphClass` of zero-divisor graphs of finite
integer residue rings `ZMod n` (`[NeZero n]`) is universal. -/
theorem isUniversalGraphClass_zmodZeroDivisorGraphs :
    IsUniversalGraphClass zmodZeroDivisorGraphClass := by
  rw [isUniversalGraphClass_iff]
  intro V _ G
  obtain ⟨H, hH, hf⟩ := isUniversalGraphClass_squarefreeZModZeroDivisorGraphs V G
  exact ⟨H, squarefreeZMod_subset_zmodZeroDivisorGraphClass hH, hf⟩

end SquarefreeZModUniversality

/-! ### 5. Concrete Non-Vacuity Witness: `cycleGraph 4` in `ZMod 210` -/

section NonVacuity

private lemma cycleFourZMod210_mem_nonZeroZeroDivisors (i : Fin 4) :
    (match i with
      | 0 => (105 : ZMod 210)
      | 1 => 42
      | 2 => 35
      | 3 => 6) ∈ Ring.nonZeroZeroDivisors (ZMod 210) := by
  fin_cases i
  · exact ZMod.natCast_mem_nonZeroZeroDivisors (d := 105) ⟨2, by decide⟩ (by decide) (by decide)
  · exact ZMod.natCast_mem_nonZeroZeroDivisors (d := 42) ⟨5, by decide⟩ (by decide) (by decide)
  · exact ZMod.natCast_mem_nonZeroZeroDivisors (d := 35) ⟨6, by decide⟩ (by decide) (by decide)
  · exact ZMod.natCast_mem_nonZeroZeroDivisors (d := 6) ⟨35, by decide⟩ (by decide) (by decide)

/-- Explicit induced-subgraph embedding of the non-threshold `4`-cycle `SimpleGraph.cycleGraph 4`
into `SimpleGraph.zeroDivisorGraph (ZMod 210)` (`210 = 2 · 3 · 5 · 7`), mapping `0, 1, 2, 3` to
`105, 42, 35, 6` modulo `210`. -/
def cycleGraphFourZMod210Embedding :
    cycleGraph 4 ↪g zeroDivisorGraph (ZMod 210) where
  toFun i := ⟨match i with
      | 0 => (105 : ZMod 210)
      | 1 => 42
      | 2 => 35
      | 3 => 6, by exact cycleFourZMod210_mem_nonZeroZeroDivisors i⟩
  inj' i j hij := by
    have hval := congrArg (fun z : Ring.nonZeroZeroDivisors (ZMod 210) ↦ z.1.val) hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | (exfalso; revert hval; decide)
  map_rel_iff' {i j} := by
    rw [zeroDivisorGraph_adj_iff_val_ne]
    fin_cases i <;> fin_cases j <;> decide

@[simp] theorem coe_cycleGraphFourZMod210Embedding_zero :
    (cycleGraphFourZMod210Embedding 0 : ZMod 210) = 105 := rfl

@[simp] theorem coe_cycleGraphFourZMod210Embedding_one :
    (cycleGraphFourZMod210Embedding 1 : ZMod 210) = 42 := rfl

@[simp] theorem coe_cycleGraphFourZMod210Embedding_two :
    (cycleGraphFourZMod210Embedding 2 : ZMod 210) = 35 := rfl

@[simp] theorem coe_cycleGraphFourZMod210Embedding_three :
    (cycleGraphFourZMod210Embedding 3 : ZMod 210) = 6 := rfl

/-- Intended-domain non-vacuity witness: `210 = 2 · 3 · 5 · 7` is squarefree with `4` prime
factors, `ZMod 210` is a finite reduced commutative ring, and the non-threshold `4`-cycle
`SimpleGraph.cycleGraph 4` embeds as an induced subgraph into
`SimpleGraph.zeroDivisorGraph (ZMod 210)`. -/
theorem exists_squarefree_zmod_embedding_cycleGraph_four :
    Squarefree 210 ∧ IsReduced (ZMod 210) ∧ (210 : ℕ).primeFactors.card = 4 ∧
      Nonempty (cycleGraph 4 ↪g zeroDivisorGraph (ZMod 210)) := by
  have hp_inj : Function.Injective (![2, 3, 5, 7] : Fin 4 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)
  have hp_prime : ∀ i : Fin 4, (![2, 3, 5, 7] i).Prime := by
    intro i
    fin_cases i <;> decide
  have hprod : (∏ i : Fin 4, (![2, 3, 5, 7] : Fin 4 → ℕ) i) = 210 := by decide
  have hsq : Squarefree 210 := hprod ▸ squarefree_prod_primes hp_inj hp_prime
  have : Fact (Squarefree 210) := ⟨hsq⟩
  have hpf : (210 : ℕ).primeFactors = ({2, 3, 5, 7} : Finset ℕ) := by
    have heq : ∏ q ∈ ({2, 3, 5, 7} : Finset ℕ), q = 210 := by decide
    rw [← heq]
    refine Nat.primeFactors_prod fun q hq ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide
  exact ⟨hsq, inferInstance, by rw [hpf]; decide, ⟨cycleGraphFourZMod210Embedding⟩⟩

end NonVacuity

end Papers.arxiv_2207_11741
