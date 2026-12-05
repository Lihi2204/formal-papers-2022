/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai-Silviu Lazorec,
   "A graph related to the sum of element orders of a finite group", arXiv:2203.00071 (v1),
   https://arxiv.org/abs/2203.00071. Original paper copyright (c) 2021-2022 Mihai-Silviu Lazorec,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2203_00071.Defs

/-!
# Non-Planarity, Clique Number, Universal Vertices, and Domination in $\psi_G$

This module formalizes the concluding topological and extremal results of Section 2 of
Mihai-Silviu Lazorec, *"A graph related to the sum of element orders of a finite group"*
(`arXiv:2203.00071v1`, lines 690–733):

1. **Proposition 2.9 (`not_isTopologicallyPlanar_psiDivisibilityGraph`) and exact $C_{pqrs}$
   counts**: for every finite cyclic group $G$ with $|\pi(G)| \ge 4$, the $\psi$-divisibility
   graph $\psi_G$ is not topologically planar (proved via an explicit $K_{3,3}$ subgraph copy on
   $\{C_p, C_q, C_{pq}\}$ and $\{C_{pqr}, C_{pqs}, C_{pqrs}\}$), together with the isomorphism of
   $\psi_{C_{pqrs}}$ to the strict-subset comparability graph on nonempty subsets of `Fin 4` and
   its exact vertex count ($15$), vertex degrees ($7$, $5$, and $14$), and edge count
   ($50 > 39 = 3|V(\psi_{C_{pqrs}})| - 6$).
2. **Clique number lower bound (`card_primeFactors_le_cliqueNum_psiDivisibilityGraph`)**: for
   every finite cyclic group $G$, $|\pi(G)| \le \omega(\psi_G)$ via the partial-product chain
   $C_{p_1} \subset C_{p_1 p_2} \subset \dots \subset C_{p_1 \cdots p_k}$.
3. **Theorem 2.10 (`isPsiDivisible_iff_exists_isUniversal`) and domination number characterization
   (`isPsiDivisible_iff_dominationNumber_eq_one`)**: a nontrivial finite group $G$ is
   $\psi$-divisible if and only if $\psi_G$ admits a universal vertex, equivalently a singleton
   dominating set ($\gamma(\psi_G) = 1$).
4. **Corollary 2.11 (`tfae_isPsiDivisible_commGroup`,
   `exists_isUniversal_psiDivisibilityGraph_commGroup_iff`)**: for a nontrivial finite commutative
   group $G$, $\psi$-divisibility, cyclicity of squarefree order, and existence of a universal
   vertex in $\psi_G$ are equivalent, accompanied by concrete positive and negative checks on
   $C_6$ and $C_4$.

## Main declarations

- `Papers.arxiv_2203_00071.nonemptyFinsetStrictSubsetGraph`,
  `Papers.arxiv_2203_00071.divisorGraphFourPrimesIso`,
  `Papers.arxiv_2203_00071.psiDivisibilityGraphFourPrimesIso`: strict-subset comparability graph
  on nonempty subsets and canonical graph isomorphism from $\psi_{C_{pqrs}}$.
- `Papers.arxiv_2203_00071.card_psiVertex_four_primes`,
  `Papers.arxiv_2203_00071.degree_psiDivisibilityGraph_four_primes`,
  `Papers.arxiv_2203_00071.card_edgeSet_psiDivisibilityGraph_four_primes`,
  `Papers.arxiv_2203_00071.three_mul_card_sub_six_lt_card_edgeSet_four_primes`: exact order,
  vertex degrees, size, and Euler inequality for $\psi_{C_{pqrs}}$.
- `Papers.arxiv_2203_00071.not_isTopologicallyPlanar_psiDivisibilityGraph`,
  `Papers.arxiv_2203_00071.not_isTopologicallyPlanar_zmod_210`: topological non-planarity of
  $\psi_G$ for finite cyclic groups with $|\pi(G)| \ge 4$ and concrete witness on
  `Multiplicative (ZMod 210)`.
- `Papers.arxiv_2203_00071.card_primeFactors_le_cliqueNum_psiDivisibilityGraph`: lower bound
  $|\pi(G)| \le \omega(\psi_G)$ for finite cyclic groups.
- `Papers.arxiv_2203_00071.isPsiDivisible_iff_exists_isUniversal`,
  `Papers.arxiv_2203_00071.isPsiDivisible_iff_exists_singleton_dominatingSet`,
  `Papers.arxiv_2203_00071.isPsiDivisible_iff_dominationNumber_eq_one`: universal-vertex and
  domination-one characterizations of $\psi$-divisible nontrivial finite groups.
- `Papers.arxiv_2203_00071.tfae_isPsiDivisible_commGroup`,
  `Papers.arxiv_2203_00071.exists_isUniversal_psiDivisibilityGraph_commGroup_iff`,
  `Papers.arxiv_2203_00071.isPsiDivisible_and_exists_isUniversal_zmod_six`,
  `Papers.arxiv_2203_00071.not_isPsiDivisible_and_not_exists_isUniversal_zmod_four`: abelian
  three-way equivalence and intended-domain positive/negative checks.

## Source correspondence

- `main.tex` (`arXiv:2203.00071v1`, Section 2):
  - Proposition 2.9 and proof counts for $\psi_{C_{pqrs}}$, lines 692–700:
    `Papers.arxiv_2203_00071.nonemptyFinsetStrictSubsetGraph`,
    `Papers.arxiv_2203_00071.divisorGraphFourPrimesIso`,
    `Papers.arxiv_2203_00071.psiDivisibilityGraphFourPrimesIso`,
    `Papers.arxiv_2203_00071.card_psiVertex_four_primes`,
    `Papers.arxiv_2203_00071.degree_psiDivisibilityGraph_four_primes`,
    `Papers.arxiv_2203_00071.card_edgeSet_psiDivisibilityGraph_four_primes`,
    `Papers.arxiv_2203_00071.three_mul_card_sub_six_lt_card_edgeSet_four_primes`,
    `Papers.arxiv_2203_00071.not_isTopologicallyPlanar_psiDivisibilityGraph`,
    `Papers.arxiv_2203_00071.not_isTopologicallyPlanar_zmod_210`.
  - Clique number lower bound $\omega(\psi_G) \ge |\pi(G)|$, line 706:
    `Papers.arxiv_2203_00071.card_primeFactors_le_cliqueNum_psiDivisibilityGraph`.
  - Theorem 2.10, lines 714–723:
    `Papers.arxiv_2203_00071.isPsiDivisible_iff_exists_isUniversal`.
  - Domination number characterization $\gamma(\psi_G) = 1$, line 725:
    `Papers.arxiv_2203_00071.isPsiDivisible_iff_exists_singleton_dominatingSet`,
    `Papers.arxiv_2203_00071.isPsiDivisible_iff_dominationNumber_eq_one`.
  - Corollary 2.11, lines 727–732:
    `Papers.arxiv_2203_00071.tfae_isPsiDivisible_commGroup`,
    `Papers.arxiv_2203_00071.exists_isUniversal_psiDivisibilityGraph_commGroup_iff`,
    `Papers.arxiv_2203_00071.isPsiDivisible_and_exists_isUniversal_zmod_six`,
    `Papers.arxiv_2203_00071.not_isPsiDivisible_and_not_exists_isUniversal_zmod_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_00071

/-! ### 1. Distinct-Prime Subset Products and Strict-Subset Comparability Graph -/

section DistinctPrimeProducts

/-- The strict-subset comparability graph on nonempty finite subsets of `α`, in which two nonempty
subsets `T₁` and `T₂` are adjacent if and only if `T₁ ⊂ T₂` or `T₂ ⊂ T₁`. -/
def nonemptyFinsetStrictSubsetGraph (α : Type*) :
    SimpleGraph {T : Finset α // T.Nonempty} where
  Adj T₁ T₂ := T₁.1 ⊂ T₂.1 ∨ T₂.1 ⊂ T₁.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ h1.ne rfl) (fun h2 ↦ h2.ne rfl)⟩

/-- Definitional formula for `nonemptyFinsetStrictSubsetGraph`. -/
lemma nonemptyFinsetStrictSubsetGraph_def (α : Type*) :
    nonemptyFinsetStrictSubsetGraph α =
      { Adj := fun T₁ T₂ ↦ T₁.1 ⊂ T₂.1 ∨ T₂.1 ⊂ T₁.1
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ h1.ne rfl) (fun h2 ↦ h2.ne rfl)⟩ } := rfl

/-- Unfolding characterization of adjacency in `nonemptyFinsetStrictSubsetGraph`. -/
@[simp, grind =]
theorem nonemptyFinsetStrictSubsetGraph_adj {α : Type*}
    (T₁ T₂ : {T : Finset α // T.Nonempty}) :
    (nonemptyFinsetStrictSubsetGraph α).Adj T₁ T₂ ↔ T₁.1 ⊂ T₂.1 ∨ T₂.1 ⊂ T₁.1 := Iff.rfl

/-- Decidable adjacency for `nonemptyFinsetStrictSubsetGraph α` when `α` has decidable equality. -/
instance instDecidableRelNonemptyFinsetStrictSubsetGraphAdj (α : Type*) [DecidableEq α] :
    DecidableRel (nonemptyFinsetStrictSubsetGraph α).Adj :=
  fun T₁ T₂ ↦ inferInstanceAs (Decidable (T₁.1 ⊂ T₂.1 ∨ T₂.1 ⊂ T₁.1))

private lemma coprime_prime_prod_of_notMem {k : ℕ} (f : Fin k → ℕ)
    (hf_prime : ∀ i, (f i).Prime) (hf_inj : Function.Injective f)
    {i : Fin k} {S : Finset (Fin k)} (hi : i ∉ S) :
    (f i).Coprime (∏ j ∈ S, f j) :=
  Nat.Coprime.prod_right fun j hj ↦
    (Nat.coprime_primes (hf_prime i) (hf_prime j)).mpr (hf_inj.ne fun h ↦ hi (h ▸ hj))

private lemma prime_dvd_prod_iff_mem {k : ℕ} (f : Fin k → ℕ)
    (hf_prime : ∀ i, (f i).Prime) (hf_inj : Function.Injective f)
    {i : Fin k} {S : Finset (Fin k)} :
    f i ∣ ∏ j ∈ S, f j ↔ i ∈ S :=
  ⟨fun hd ↦ by
    by_contra hi
    have hc := coprime_prime_prod_of_notMem f hf_prime hf_inj hi
    exact (hf_prime i).not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd),
    fun hi ↦ Finset.dvd_prod_of_mem f hi⟩

private lemma filter_dvd_prod_eq {k : ℕ} (f : Fin k → ℕ)
    (hf_prime : ∀ i, (f i).Prime) (hf_inj : Function.Injective f) (S : Finset (Fin k)) :
    (Finset.univ.filter fun i ↦ f i ∣ ∏ j ∈ S, f j) = S := by
  ext i
  simp [prime_dvd_prod_iff_mem f hf_prime hf_inj]

private lemma prod_dvd_prod_iff_subset {k : ℕ} (f : Fin k → ℕ)
    (hf_prime : ∀ i, (f i).Prime) (hf_inj : Function.Injective f)
    {S T : Finset (Fin k)} :
    (∏ i ∈ S, f i) ∣ (∏ j ∈ T, f j) ↔ S ⊆ T :=
  ⟨fun hd _ hi ↦ (prime_dvd_prod_iff_mem f hf_prime hf_inj).mp
      (dvd_trans (Finset.dvd_prod_of_mem f hi) hd),
    Finset.prod_dvd_prod_of_subset S T f⟩

private lemma prod_inj_of_prime {k : ℕ} (f : Fin k → ℕ)
    (hf_prime : ∀ i, (f i).Prime) (hf_inj : Function.Injective f)
    {S T : Finset (Fin k)} (h : ∏ i ∈ S, f i = ∏ j ∈ T, f j) :
    S = T := by
  rw [← filter_dvd_prod_eq f hf_prime hf_inj S, ← filter_dvd_prod_eq f hf_prime hf_inj T, h]

private lemma one_lt_prod_iff_nonempty {k : ℕ} (f : Fin k → ℕ)
    (hf_prime : ∀ i, (f i).Prime) {S : Finset (Fin k)} :
    1 < ∏ i ∈ S, f i ↔ S.Nonempty := by
  refine ⟨fun h ↦ Finset.nonempty_iff_ne_empty.mpr fun he ↦ by simp [he] at h, fun ⟨i, hi⟩ ↦ ?_⟩
  rw [← Finset.mul_prod_erase S f hi]
  have hpos : 0 < ∏ j ∈ S.erase i, f j := Finset.prod_pos fun j _ ↦ (hf_prime j).pos
  exact lt_of_lt_of_le (hf_prime i).one_lt (Nat.le_mul_of_pos_right _ hpos)

private lemma prod_lt_prod_of_ssubset {k : ℕ} (f : Fin k → ℕ)
    (hf_prime : ∀ i, (f i).Prime) (hf_inj : Function.Injective f)
    {S T : Finset (Fin k)} (hST : S ⊂ T) :
    ∏ i ∈ S, f i < ∏ j ∈ T, f j := by
  have hdvd : (∏ i ∈ S, f i) ∣ (∏ j ∈ T, f j) := Finset.prod_dvd_prod_of_subset S T f hST.subset
  have hpos : 0 < ∏ j ∈ T, f j := Finset.prod_pos fun j _ ↦ (hf_prime j).pos
  exact lt_of_le_of_ne (Nat.le_of_dvd hpos hdvd) fun heq ↦
    hST.ne (prod_inj_of_prime f hf_prime hf_inj heq)

private lemma cyclicOrderSum_prod_dvd_of_subset {k : ℕ} (f : Fin k → ℕ)
    (hf_prime : ∀ i, (f i).Prime) (hf_inj : Function.Injective f)
    {S T : Finset (Fin k)} (hST : S ⊆ T) :
    Nat.cyclicElementOrderSum (∏ i ∈ S, f i) ∣ Nat.cyclicElementOrderSum (∏ j ∈ T, f j) := by
  have hunion : S ∪ (T \ S) = T := Finset.union_sdiff_of_subset hST
  have hdisj : Disjoint S (T \ S) := disjoint_sdiff_self_right
  have hcop : (∏ i ∈ S, f i).Coprime (∏ j ∈ T \ S, f j) :=
    Nat.Coprime.prod_left fun i hi ↦
      coprime_prime_prod_of_notMem f hf_prime hf_inj (Finset.disjoint_left.mp hdisj hi)
  have hprod : ∏ j ∈ T, f j = (∏ i ∈ S, f i) * (∏ j ∈ T \ S, f j) := by
    conv_lhs => rw [← hunion]
    exact Finset.prod_union hdisj
  rw [hprod, hcop.cyclicElementOrderSum_mul]
  exact dvd_mul_right _ _

private lemma prod_dvd_of_forall_dvd {k : ℕ} (f : Fin k → ℕ)
    (hf_prime : ∀ i, (f i).Prime) (hf_inj : Function.Injective f)
    {n : ℕ} (S : Finset (Fin k)) (hdvd : ∀ i ∈ S, f i ∣ n) :
    (∏ i ∈ S, f i) ∣ n := by
  induction S using Finset.induction_on with
  | empty => exact one_dvd n
  | insert a S' ha ih =>
    rw [Finset.prod_insert ha]
    exact (coprime_prime_prod_of_notMem f hf_prime hf_inj ha).mul_dvd_of_dvd_of_dvd
      (hdvd a (Finset.mem_insert_self a S'))
      (ih fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))

private lemma eq_prod_filter_of_dvd {k : ℕ} (f : Fin k → ℕ)
    (hf_prime : ∀ i, (f i).Prime) (hf_inj : Function.Injective f)
    (U : Finset (Fin k)) :
    ∀ {m : ℕ}, m ∣ ∏ i ∈ U, f i → m = ∏ i ∈ U.filter (fun i ↦ f i ∣ m), f i := by
  induction U using Finset.induction_on with
  | empty =>
    intro m hm
    rw [Finset.prod_empty] at hm
    simp [Nat.eq_one_of_dvd_one hm]
  | insert a U' ha ih =>
    intro m hm
    rw [Finset.prod_insert ha] at hm
    by_cases hfa : f a ∣ m
    · obtain ⟨m', rfl⟩ := hfa
      have hm' : m' ∣ ∏ i ∈ U', f i := (Nat.mul_dvd_mul_iff_left (hf_prime a).pos).mp hm
      have hfilt : (insert a U').filter (fun i ↦ f i ∣ f a * m') =
          insert a (U'.filter (fun i ↦ f i ∣ m')) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert]
        refine ⟨?_, ?_⟩
        · rintro ⟨ rfl | hj, hdj⟩
          · exact Or.inl rfl
          · have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
            have hcop : (f j).Coprime (f a) :=
              (Nat.coprime_primes (hf_prime j) (hf_prime a)).mpr (hf_inj.ne hja)
            exact Or.inr ⟨hj, hcop.dvd_of_dvd_mul_left hdj⟩
        · rintro (rfl | ⟨hj, hdj⟩)
          · exact ⟨Or.inl rfl, dvd_mul_right _ _⟩
          · exact ⟨Or.inr hj, dvd_mul_of_dvd_right hdj _⟩
      have ha_filt : a ∉ U'.filter (fun i ↦ f i ∣ m') := fun h ↦ ha (Finset.mem_filter.mp h).1
      rw [hfilt, Finset.prod_insert ha_filt, ← ih hm']
    · have hcop : m.Coprime (f a) := ((hf_prime a).coprime_iff_not_dvd.mpr hfa).symm
      have hm' : m ∣ ∏ i ∈ U', f i := hcop.dvd_of_dvd_mul_left hm
      have hfilt : (insert a U').filter (fun i ↦ f i ∣ m) = U'.filter (fun i ↦ f i ∣ m) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨h, hdj⟩ ↦ ⟨h.resolve_left fun hja ↦ hfa (hja ▸ hdj), hdj⟩,
          fun ⟨hj, hdj⟩ ↦ ⟨Or.inr hj, hdj⟩⟩
      rw [hfilt, ← ih hm']

end DistinctPrimeProducts

/-! ### 2. Exact Structure of $\psi_{C_{pqrs}}$ and Non-Planarity when $|\pi(G)| \ge 4$ -/

section NonPlanarity

private lemma four_primes_fn_prime {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) :
    ∀ i : Fin 4, (![p, q, r, s] i).Prime := by
  intro i
  fin_cases i <;> assumption

private lemma four_primes_fn_injective {p q r s : ℕ}
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    Function.Injective ![p, q, r, s] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private lemma prod_univ_four_primes (p q r s : ℕ) :
    (∏ i : Fin 4, ![p, q, r, s] i) = p * q * r * s := by
  rw [Fin.prod_univ_four]
  rfl

/-- For four pairwise distinct primes $p, q, r, s$, the divisor $\psi$-divisibility graph of
$pqrs$ is canonically isomorphic to the strict-subset comparability graph on nonempty subsets of
`Fin 4`, sending each nontrivial divisor $d \mid pqrs$ to the set of indices in `Fin 4` whose
corresponding prime divides $d$. -/
def divisorGraphFourPrimesIso {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    cyclicDivisorPsiGraph (p * q * r * s) ≃g nonemptyFinsetStrictSubsetGraph (Fin 4) where
  toFun d :=
    ⟨Finset.univ.filter fun i ↦ ![p, q, r, s] i ∣ d.1, by
      have hf_pr := four_primes_fn_prime hp hq hr hs
      have hf_inj := four_primes_fn_injective hpq hpr hps hqr hqs hrs
      have hd_prod : d.1 ∣ ∏ i : Fin 4, ![p, q, r, s] i := by
        rw [prod_univ_four_primes]
        exact d.2.1
      have heq := eq_prod_filter_of_dvd ![p, q, r, s] hf_pr hf_inj Finset.univ hd_prod
      have hgt1 : 1 < ∏ i ∈ Finset.univ.filter (fun i ↦ ![p, q, r, s] i ∣ d.1),
          ![p, q, r, s] i := heq ▸ d.2.2
      exact (one_lt_prod_iff_nonempty ![p, q, r, s] hf_pr).mp hgt1⟩
  invFun T :=
    ⟨∏ i ∈ T.1, ![p, q, r, s] i, by
      rw [← prod_univ_four_primes]
      exact Finset.prod_dvd_prod_of_subset T.1 Finset.univ _ (Finset.subset_univ T.1), by
      exact (one_lt_prod_iff_nonempty ![p, q, r, s] (four_primes_fn_prime hp hq hr hs)).mpr T.2⟩
  left_inv d := by
    have hf_pr := four_primes_fn_prime hp hq hr hs
    have hf_inj := four_primes_fn_injective hpq hpr hps hqr hqs hrs
    have hd_prod : d.1 ∣ ∏ i : Fin 4, ![p, q, r, s] i := by
      rw [prod_univ_four_primes]
      exact d.2.1
    ext1
    exact (eq_prod_filter_of_dvd ![p, q, r, s] hf_pr hf_inj Finset.univ hd_prod).symm
  right_inv T := by
    have hf_pr := four_primes_fn_prime hp hq hr hs
    have hf_inj := four_primes_fn_injective hpq hpr hps hqr hqs hrs
    ext1
    exact filter_dvd_prod_eq ![p, q, r, s] hf_pr hf_inj T.1
  map_rel_iff' {d₁ d₂} := by
    have hf_pr := four_primes_fn_prime hp hq hr hs
    have hf_inj := four_primes_fn_injective hpq hpr hps hqr hqs hrs
    let T₁ := Finset.univ.filter fun i : Fin 4 ↦ ![p, q, r, s] i ∣ d₁.1
    let T₂ := Finset.univ.filter fun i : Fin 4 ↦ ![p, q, r, s] i ∣ d₂.1
    have hd₁_eq : d₁.1 = ∏ i ∈ T₁, ![p, q, r, s] i :=
      eq_prod_filter_of_dvd ![p, q, r, s] hf_pr hf_inj Finset.univ
        (by rw [prod_univ_four_primes]; exact d₁.2.1)
    have hd₂_eq : d₂.1 = ∏ i ∈ T₂, ![p, q, r, s] i :=
      eq_prod_filter_of_dvd ![p, q, r, s] hf_pr hf_inj Finset.univ
        (by rw [prod_univ_four_primes]; exact d₂.2.1)
    change (T₁ ⊂ T₂ ∨ T₂ ⊂ T₁) ↔ (cyclicDivisorPsiGraph (p * q * r * s)).Adj d₁ d₂
    rw [cyclicDivisorPsiGraph_adj]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with hsub | hsub
      · refine Or.inl ⟨?_, ?_, ?_⟩
        · rw [hd₁_eq, hd₂_eq]
          exact Finset.prod_dvd_prod_of_subset T₁ T₂ _ hsub.subset
        · rw [hd₁_eq, hd₂_eq]
          exact prod_lt_prod_of_ssubset ![p, q, r, s] hf_pr hf_inj hsub
        · rw [hd₁_eq, hd₂_eq]
          exact cyclicOrderSum_prod_dvd_of_subset ![p, q, r, s] hf_pr hf_inj hsub.subset
      · refine Or.inr ⟨?_, ?_, ?_⟩
        · rw [hd₂_eq, hd₁_eq]
          exact Finset.prod_dvd_prod_of_subset T₂ T₁ _ hsub.subset
        · rw [hd₁_eq, hd₂_eq]
          exact prod_lt_prod_of_ssubset ![p, q, r, s] hf_pr hf_inj hsub
        · rw [hd₁_eq, hd₂_eq]
          exact cyclicOrderSum_prod_dvd_of_subset ![p, q, r, s] hf_pr hf_inj hsub.subset
    · rcases h with ⟨hdvd, hlt, _⟩ | ⟨hdvd, hlt, _⟩
      · rw [hd₁_eq, hd₂_eq] at hdvd hlt
        have hsub : T₁ ⊆ T₂ := (prod_dvd_prod_iff_subset ![p, q, r, s] hf_pr hf_inj).mp hdvd
        exact Or.inl (ssubset_of_subset_of_ne hsub fun heq ↦ hlt.ne (by rw [heq]))
      · rw [hd₁_eq, hd₂_eq] at hdvd hlt
        have hsub : T₂ ⊆ T₁ := (prod_dvd_prod_iff_subset ![p, q, r, s] hf_pr hf_inj).mp hdvd
        exact Or.inr (ssubset_of_subset_of_ne hsub fun heq ↦ hlt.ne (by rw [heq]))

/-- Inverse evaluation of `divisorGraphFourPrimesIso` as the subset prime product. -/
@[simp]
lemma divisorGraphFourPrimesIso_symm_apply_coe {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (T : {T : Finset (Fin 4) // T.Nonempty}) :
    ((divisorGraphFourPrimesIso hp hq hr hs hpq hpr hps hqr hqs hrs).symm T : ℕ) =
      ∏ i ∈ T.1, ![p, q, r, s] i := rfl

/-- For a finite cyclic group $G$ of order $pqrs$ where $p, q, r, s$ are pairwise distinct primes,
$\psi_G$ is isomorphic to the strict-subset comparability graph on nonempty subsets of `Fin 4`. -/
noncomputable def psiDivisibilityGraphFourPrimesIso {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hG : Nat.card G = p * q * r * s) :
    psiDivisibilityGraph G ≃g nonemptyFinsetStrictSubsetGraph (Fin 4) :=
  (cyclicPsiDivisibilityGraphIso hG).trans
    (divisorGraphFourPrimesIso hp hq hr hs hpq hpr hps hqr hqs hrs)

private lemma card_nonemptyFinset_fin4 :
    Fintype.card {T : Finset (Fin 4) // T.Nonempty} = 15 := by decide

private lemma degree_nonemptyFinsetStrictSubsetGraph_fin4
    (T : {T : Finset (Fin 4) // T.Nonempty}) :
    (T.1.card = 1 → (nonemptyFinsetStrictSubsetGraph (Fin 4)).degree T = 7) ∧
      (T.1.card = 2 → (nonemptyFinsetStrictSubsetGraph (Fin 4)).degree T = 5) ∧
      (T.1.card = 3 → (nonemptyFinsetStrictSubsetGraph (Fin 4)).degree T = 7) ∧
      (T.1.card = 4 → (nonemptyFinsetStrictSubsetGraph (Fin 4)).degree T = 14) := by
  revert T
  decide

private lemma sum_degrees_nonemptyFinsetStrictSubsetGraph_fin4 :
    ∑ T : {T : Finset (Fin 4) // T.Nonempty},
      (nonemptyFinsetStrictSubsetGraph (Fin 4)).degree T = 100 := by decide

private lemma card_edgeSet_nonemptyFinsetStrictSubsetGraph_fin4 :
    Nat.card (nonemptyFinsetStrictSubsetGraph (Fin 4)).edgeSet = 50 := by
  have hhand := (nonemptyFinsetStrictSubsetGraph (Fin 4)).sum_degrees_eq_twice_card_edges
  rw [sum_degrees_nonemptyFinsetStrictSubsetGraph_fin4] at hhand
  have heq : Fintype.card (nonemptyFinsetStrictSubsetGraph (Fin 4)).edgeSet =
      (nonemptyFinsetStrictSubsetGraph (Fin 4)).edgeFinset.card :=
    Fintype.card_ofFinset _ fun _ ↦ SimpleGraph.mem_edgeFinset
  rw [Nat.card_eq_fintype_card, heq]
  omega

/-- If $G$ is a finite cyclic group of order $pqrs$ for four pairwise distinct primes $p, q, r, s$,
then $\psi_G$ has exactly $15$ vertices. -/
theorem card_psiVertex_four_primes {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hG : Nat.card G = p * q * r * s) :
    Nat.card (PsiVertex G) = 15 := by
  let iso := psiDivisibilityGraphFourPrimesIso hp hq hr hs hpq hpr hps hqr hqs hrs hG
  rw [Nat.card_congr iso.toEquiv, Nat.card_eq_fintype_card, card_nonemptyFinset_fin4]

/-- Exact vertex degrees in $\psi_G$ for a finite cyclic group $G$ of order $pqrs$ ($p, q, r, s$
pairwise distinct primes): subgroups of order $p, q, r, s, pqr, prs, pqs, qrs$ have degree $7$,
subgroups of order $pq, pr, ps, qr, qs, rs$ have degree $5$, and $G$ itself (order $pqrs$) has
degree $14$. -/
theorem degree_psiDivisibilityGraph_four_primes {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hG : Nat.card G = p * q * r * s) (v : PsiVertex G)
    [Fintype ((psiDivisibilityGraph G).neighborSet v)] :
    (Nat.card v.1 ∈ ({p, q, r, s, p * q * r, p * r * s, p * q * s, q * r * s} : Set ℕ) →
        (psiDivisibilityGraph G).degree v = 7) ∧
      (Nat.card v.1 ∈ ({p * q, p * r, p * s, q * r, q * s, r * s} : Set ℕ) →
        (psiDivisibilityGraph G).degree v = 5) ∧
      (Nat.card v.1 = p * q * r * s → (psiDivisibilityGraph G).degree v = 14) := by
  let iso := psiDivisibilityGraphFourPrimesIso hp hq hr hs hpq hpr hps hqr hqs hrs hG
  let T : {T : Finset (Fin 4) // T.Nonempty} := iso v
  have hdeg : (psiDivisibilityGraph G).degree v =
      (nonemptyFinsetStrictSubsetGraph (Fin 4)).degree T := by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
    exact Fintype.card_congr (iso.mapNeighborSet v)
  have hf_pr := four_primes_fn_prime hp hq hr hs
  have hf_inj := four_primes_fn_injective hpq hpr hps hqr hqs hrs
  have hv_prod : Nat.card v.1 = ∏ i ∈ T.1, ![p, q, r, s] i := by
    have hsymm : (divisorGraphFourPrimesIso hp hq hr hs hpq hpr hps hqr hqs hrs).symm T =
        cyclicPsiDivisibilityGraphIso hG v :=
      (divisorGraphFourPrimesIso hp hq hr hs hpq hpr hps hqr hqs hrs).symm_apply_apply _
    exact (congrArg Subtype.val hsymm).symm
  have hcard_of_eq : ∀ (U : Finset (Fin 4)), ∏ i ∈ U, ![p, q, r, s] i = Nat.card v.1 →
      T.1.card = U.card := fun U hU ↦ by
    rw [prod_inj_of_prime ![p, q, r, s] hf_pr hf_inj (hv_prod.symm.trans hU.symm)]
  have hp_form : ∀ i : Fin 4, ∏ j ∈ ({i} : Finset (Fin 4)), ![p, q, r, s] j = ![p, q, r, s] i :=
    fun i ↦ Finset.prod_singleton _ _
  have hpair_form : ∀ {i j : Fin 4}, i ≠ j →
      ∏ k ∈ ({i, j} : Finset (Fin 4)), ![p, q, r, s] k = ![p, q, r, s] i * ![p, q, r, s] j :=
    fun hij ↦ by rw [Finset.prod_pair hij]
  have htriple_form : ∀ {i j k : Fin 4}, i ≠ j → i ≠ k → j ≠ k →
      ∏ l ∈ ({i, j, k} : Finset (Fin 4)), ![p, q, r, s] l =
        ![p, q, r, s] i * ![p, q, r, s] j * ![p, q, r, s] k := fun hij hik hjk ↦ by
    rw [Finset.prod_insert (by simp [hij, hik]), Finset.prod_pair hjk, mul_assoc]
  have hdegT := degree_nonemptyFinsetStrictSubsetGraph_fin4 T
  rw [hdeg]
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_, fun heq ↦ ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h | h | h | h | h | h
    · exact hdegT.1 ((hcard_of_eq {0} (by simpa using h.symm)).trans (by decide))
    · exact hdegT.1 ((hcard_of_eq {1} (by simpa using h.symm)).trans (by decide))
    · exact hdegT.1 ((hcard_of_eq {2} (by simpa using h.symm)).trans (by decide))
    · exact hdegT.1 ((hcard_of_eq {3} (by simpa using h.symm)).trans (by decide))
    · exact hdegT.2.2.1 ((hcard_of_eq {0, 1, 2}
        ((htriple_form (by decide) (by decide) (by decide)).trans h.symm)).trans (by decide))
    · exact hdegT.2.2.1 ((hcard_of_eq {0, 2, 3}
        ((htriple_form (by decide) (by decide) (by decide)).trans h.symm)).trans (by decide))
    · exact hdegT.2.2.1 ((hcard_of_eq {0, 1, 3}
        ((htriple_form (by decide) (by decide) (by decide)).trans h.symm)).trans (by decide))
    · exact hdegT.2.2.1 ((hcard_of_eq {1, 2, 3}
        ((htriple_form (by decide) (by decide) (by decide)).trans h.symm)).trans (by decide))
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h | h | h | h
    · exact hdegT.2.1 ((hcard_of_eq {0, 1}
        ((hpair_form (by decide)).trans h.symm)).trans (by decide))
    · exact hdegT.2.1 ((hcard_of_eq {0, 2}
        ((hpair_form (by decide)).trans h.symm)).trans (by decide))
    · exact hdegT.2.1 ((hcard_of_eq {0, 3}
        ((hpair_form (by decide)).trans h.symm)).trans (by decide))
    · exact hdegT.2.1 ((hcard_of_eq {1, 2}
        ((hpair_form (by decide)).trans h.symm)).trans (by decide))
    · exact hdegT.2.1 ((hcard_of_eq {1, 3}
        ((hpair_form (by decide)).trans h.symm)).trans (by decide))
    · exact hdegT.2.1 ((hcard_of_eq {2, 3}
        ((hpair_form (by decide)).trans h.symm)).trans (by decide))
  · exact hdegT.2.2.2 ((hcard_of_eq Finset.univ
      ((prod_univ_four_primes p q r s).trans heq.symm)).trans (by decide))

/-- If $G$ is a finite cyclic group of order $pqrs$ for four pairwise distinct primes $p, q, r, s$,
then $\psi_G$ has exactly $50$ edges. -/
theorem card_edgeSet_psiDivisibilityGraph_four_primes {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hG : Nat.card G = p * q * r * s) :
    Nat.card (psiDivisibilityGraph G).edgeSet = 50 := by
  let iso := psiDivisibilityGraphFourPrimesIso hp hq hr hs hpq hpr hps hqr hqs hrs hG
  rw [Nat.card_congr iso.mapEdgeSet, card_edgeSet_nonemptyFinsetStrictSubsetGraph_fin4]

/-- For a finite cyclic group $G$ of order $pqrs$ ($p, q, r, s$ pairwise distinct primes), the
edge count $|E(\psi_G)| = 50$ strictly exceeds the planar Euler bound $3|V(\psi_G)| - 6 = 39$. -/
theorem three_mul_card_sub_six_lt_card_edgeSet_four_primes {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hG : Nat.card G = p * q * r * s) :
    3 * Nat.card (PsiVertex G) - 6 < Nat.card (psiDivisibilityGraph G).edgeSet := by
  rw [card_psiVertex_four_primes hp hq hr hs hpq hpr hps hqr hqs hrs hG,
    card_edgeSet_psiDivisibilityGraph_four_primes hp hq hr hs hpq hpr hps hqr hqs hrs hG]
  decide

private def k33SubsetIndex : Fin 3 ⊕ Fin 3 → Finset (Fin 4)
  | Sum.inl 0 => {0}
  | Sum.inl 1 => {1}
  | Sum.inl 2 => {0, 1}
  | Sum.inr 0 => {0, 1, 2}
  | Sum.inr 1 => {0, 1, 3}
  | Sum.inr 2 => {0, 1, 2, 3}

private lemma k33SubsetIndex_nonempty (x : Fin 3 ⊕ Fin 3) : (k33SubsetIndex x).Nonempty := by
  revert x; decide

private lemma k33SubsetIndex_injective : Function.Injective k33SubsetIndex := by
  intro x y
  revert x y; decide

private lemma k33SubsetIndex_ssubset (i j : Fin 3) :
    k33SubsetIndex (Sum.inl i) ⊂ k33SubsetIndex (Sum.inr j) := by
  revert i j; decide

/-- For every finite cyclic group $G$ whose order has at least four distinct prime factors
($|\pi(G)| \ge 4$), the $\psi$-divisibility graph $\psi_G$ is not topologically planar. -/
theorem not_isTopologicallyPlanar_psiDivisibilityGraph (G : Type*) [Group G] [Finite G]
    [IsCyclic G] (hπ : 4 ≤ (Nat.card G).primeFactors.card) :
    ¬ (psiDivisibilityGraph G).IsTopologicallyPlanar := by
  intro hplan
  let n := Nat.card G
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.le_card_iff_exists_subset_card.mp hπ
  let embFin : Fin 4 ↪o ℕ := S.orderEmbOfFin hS_card
  let f : Fin 4 → ℕ := fun i ↦ embFin i
  have hf_mem : ∀ i, f i ∈ n.primeFactors := fun i ↦ hS_sub (S.orderEmbOfFin_mem hS_card i)
  have hf_pr : ∀ i, (f i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hf_mem i)
  have hf_dvd : ∀ i, f i ∣ n := fun i ↦ Nat.dvd_of_mem_primeFactors (hf_mem i)
  have hf_inj : Function.Injective f := embFin.injective
  let vMap : Fin 3 ⊕ Fin 3 → NontrivialDivisor n := fun x ↦
    ⟨∏ i ∈ k33SubsetIndex x, f i,
      prod_dvd_of_forall_dvd f hf_pr hf_inj _ fun i _ ↦ hf_dvd i,
      (one_lt_prod_iff_nonempty f hf_pr).mpr (k33SubsetIndex_nonempty x)⟩
  have hvMap_inj : Function.Injective vMap := fun x y hxy ↦
    k33SubsetIndex_injective
      (prod_inj_of_prime f hf_pr hf_inj (congrArg Subtype.val hxy))
  let copyK33 : SimpleGraph.Copy (completeBipartiteGraph (Fin 3) (Fin 3))
      (cyclicDivisorPsiGraph n) :=
    { toHom :=
        { toFun := vMap
          map_rel' := by
            rintro (i | i) (j | j) hadj
            · simp at hadj
            · have hss := k33SubsetIndex_ssubset i j
              exact Or.inl ⟨Finset.prod_dvd_prod_of_subset _ _ _ hss.subset,
                prod_lt_prod_of_ssubset f hf_pr hf_inj hss,
                cyclicOrderSum_prod_dvd_of_subset f hf_pr hf_inj hss.subset⟩
            · have hss := k33SubsetIndex_ssubset j i
              exact Or.inr ⟨Finset.prod_dvd_prod_of_subset _ _ _ hss.subset,
                prod_lt_prod_of_ssubset f hf_pr hf_inj hss,
                cyclicOrderSum_prod_dvd_of_subset f hf_pr hf_inj hss.subset⟩
            · simp at hadj }
      injective' := hvMap_inj }
  have hplan_div : (cyclicDivisorPsiGraph n).IsTopologicallyPlanar :=
    ((cyclicPsiDivisibilityGraphIso (rfl : Nat.card G = n)).isTopologicallyPlanar_iff).mp hplan
  exact SimpleGraph.not_isTopologicallyPlanar_completeBipartiteGraph_fin3
    (copyK33.isTopologicallyPlanar hplan_div)

/-- Concrete non-planarity witness: the $\psi$-divisibility graph of the cyclic group of order
$210 = 2 \cdot 3 \cdot 5 \cdot 7$ is not topologically planar. -/
theorem not_isTopologicallyPlanar_zmod_210 :
    ¬ (psiDivisibilityGraph (Multiplicative (ZMod 210))).IsTopologicallyPlanar := by
  apply not_isTopologicallyPlanar_psiDivisibilityGraph
  have hcard : Nat.card (Multiplicative (ZMod 210)) = 210 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  rw [hcard]
  have hsub : ({2, 3, 5, 7} : Finset ℕ) ⊆ (210 : ℕ).primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      exact Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
  calc 4 = ({2, 3, 5, 7} : Finset ℕ).card := by decide
    _ ≤ (210 : ℕ).primeFactors.card := Finset.card_le_card hsub

end NonPlanarity

/-! ### 3. Clique Number Lower Bound $\omega(\psi_G) \ge |\pi(G)|$ -/

section CliqueBound

/-- For every finite cyclic group $G$, the clique number $\omega(\psi_G)$ is at least the number
$|\pi(G)|$ of distinct prime factors of $|G|$, witnessed by the partial-product divisor chain
$p_1 < p_1 p_2 < \dots < p_1 \cdots p_k$. -/
theorem card_primeFactors_le_cliqueNum_psiDivisibilityGraph (G : Type*) [Group G] [Finite G]
    [IsCyclic G] :
    (Nat.card G).primeFactors.card ≤ (psiDivisibilityGraph G).cliqueNum := by
  let n := Nat.card G
  let k := n.primeFactors.card
  let embFin : Fin k ↪o ℕ := n.primeFactors.orderEmbOfFin rfl
  let f : Fin k → ℕ := fun i ↦ embFin i
  have hf_mem : ∀ i, f i ∈ n.primeFactors := fun i ↦ n.primeFactors.orderEmbOfFin_mem rfl i
  have hf_pr : ∀ i, (f i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hf_mem i)
  have hf_dvd : ∀ i, f i ∣ n := fun i ↦ Nat.dvd_of_mem_primeFactors (hf_mem i)
  have hf_inj : Function.Injective f := embFin.injective
  let iso := cyclicPsiDivisibilityGraphIso (rfl : Nat.card G = n)
  let chainDiv : Fin k → NontrivialDivisor n := fun j ↦
    ⟨∏ i ∈ Finset.Iic j, f i,
      prod_dvd_of_forall_dvd f hf_pr hf_inj _ fun i _ ↦ hf_dvd i,
      (one_lt_prod_iff_nonempty f hf_pr).mpr ⟨j, Finset.mem_Iic.mpr le_rfl⟩⟩
  have hchain_inj : Function.Injective chainDiv := fun j₁ j₂ h ↦ by
    have hset : Finset.Iic j₁ = Finset.Iic j₂ :=
      prod_inj_of_prime f hf_pr hf_inj (congrArg Subtype.val h)
    have h12 : j₁ ≤ j₂ := Finset.mem_Iic.mp (hset ▸ Finset.mem_Iic.mpr le_rfl)
    have h21 : j₂ ≤ j₁ := Finset.mem_Iic.mp (hset.symm ▸ Finset.mem_Iic.mpr le_rfl)
    exact le_antisymm h12 h21
  let embPsi : Fin k ↪ PsiVertex G :=
    ⟨fun j ↦ iso.symm (chainDiv j), iso.symm.injective.comp hchain_inj⟩
  let C : Finset (PsiVertex G) := Finset.univ.map embPsi
  have hC_clique : (psiDivisibilityGraph G).IsClique (C : Set (PsiVertex G)) := by
    intro u hu v hv huv
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
    have hj_ne : j₁ ≠ j₂ := fun h ↦ huv (congrArg embPsi h)
    change (psiDivisibilityGraph G).Adj (iso.symm (chainDiv j₁)) (iso.symm (chainDiv j₂))
    rw [iso.symm.map_adj_iff, cyclicDivisorPsiGraph_adj]
    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · have hss : Finset.Iic j₁ ⊂ Finset.Iic j₂ :=
        ssubset_of_subset_of_ne (Finset.Iic_subset_Iic.mpr hlt.le) fun heq ↦
          hlt.not_ge (Finset.mem_Iic.mp (heq.symm ▸ Finset.mem_Iic.mpr le_rfl))
      exact Or.inl ⟨Finset.prod_dvd_prod_of_subset _ _ _ hss.subset,
        prod_lt_prod_of_ssubset f hf_pr hf_inj hss,
        cyclicOrderSum_prod_dvd_of_subset f hf_pr hf_inj hss.subset⟩
    · have hss : Finset.Iic j₂ ⊂ Finset.Iic j₁ :=
        ssubset_of_subset_of_ne (Finset.Iic_subset_Iic.mpr hgt.le) fun heq ↦
          hgt.not_ge (Finset.mem_Iic.mp (heq.symm ▸ Finset.mem_Iic.mpr le_rfl))
      exact Or.inr ⟨Finset.prod_dvd_prod_of_subset _ _ _ hss.subset,
        prod_lt_prod_of_ssubset f hf_pr hf_inj hss,
        cyclicOrderSum_prod_dvd_of_subset f hf_pr hf_inj hss.subset⟩
  calc k = C.card := by simp [C]
    _ ≤ (psiDivisibilityGraph G).cliqueNum := hC_clique.card_le_cliqueNum

end CliqueBound

/-! ### 4. Universal Vertices and Domination Number of $\psi_G$ -/

section UniversalAndDomination

/-- No proper nontrivial divisor $1 < h < n$ ($h \mid n$) can be a universal vertex in
`cyclicDivisorPsiGraph n`. -/
private lemma not_isUniversal_cyclicDivisorPsiGraph_of_lt {n : ℕ} (u : NontrivialDivisor n)
    (hlt_n : u.1 < n) : ¬ (cyclicDivisorPsiGraph n).IsUniversal u := by
  intro huniv
  have huniv_adj : ∀ w : NontrivialDivisor n, u ≠ w → (cyclicDivisorPsiGraph n).Adj u w := by
    intro w hne
    have hmem : w ∈ ({u} : Set (NontrivialDivisor n))ᶜ := hne.symm
    rwa [← SimpleGraph.neighborSet_eq_compl_singleton.mpr huniv, SimpleGraph.mem_neighborSet]
      at hmem
  let h := u.1
  have hh_dvd : h ∣ n := u.2.1
  have hh_gt1 : 1 < h := u.2.2
  have hn_pos : 0 < n := lt_trans (zero_lt_one.trans hh_gt1) hlt_n
  let p := h.minFac
  have hp : p.Prime := Nat.minFac_prime hh_gt1.ne'
  have hp_dvd_h : p ∣ h := Nat.minFac_dvd h
  have hp_dvd_n : p ∣ n := dvd_trans hp_dvd_h hh_dvd
  let a := n.factorization p
  have ha_ge1 : 1 ≤ a := hp.factorization_pos_of_dvd hn_pos.ne' hp_dvd_n
  have hpa_dvd_n : p ^ a ∣ n := Nat.ordProj_dvd n p
  let m := n / p ^ a
  have hm_mul : p ^ a * m = n := Nat.mul_div_cancel' hpa_dvd_n
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_mul; omega
  have hp_not_dvd_m : ¬ p ∣ m := fun hpm ↦ by
    have hpow : p ^ (a + 1) ∣ n := by
      rw [pow_succ, ← hm_mul]
      exact Nat.mul_dvd_mul_left _ hpm
    have hle := (hp.pow_dvd_iff_le_factorization hn_pos.ne').mp hpow
    omega
  have hcop_pm : (p ^ a).Coprime m :=
    (Nat.coprime_pow_left_iff ha_ge1 p m).mpr (hp.coprime_iff_not_dvd.mpr hp_not_dvd_m)
  by_cases hm_gt1 : 1 < m
  · let dB : NontrivialDivisor n := ⟨m, ⟨p ^ a, by rw [← hm_mul, mul_comm]⟩, hm_gt1⟩
    have hh_not_dvd_m : ¬ h ∣ m := fun hhm ↦ hp_not_dvd_m (dvd_trans hp_dvd_h hhm)
    have hu_ne_B : u ≠ dB := fun heq ↦ hh_not_dvd_m (by
      have hv : h = m := congrArg Subtype.val heq
      rw [hv])
    have hm_dvd_h : m ∣ h := by
      rcases (cyclicDivisorPsiGraph_adj u dB).mp (huniv_adj dB hu_ne_B) with ⟨hd, _⟩ | ⟨hd, _⟩
      · exact absurd hd hh_not_dvd_m
      · exact hd
    let dA : NontrivialDivisor n :=
      ⟨p ^ a, hpa_dvd_n, one_lt_pow₀ hp.one_lt (by omega)⟩
    have hh_not_dvd_pa : ¬ h ∣ p ^ a := fun hhpa ↦ by
      have hm_pa : m ∣ p ^ a := dvd_trans hm_dvd_h hhpa
      have hm1 : m ∣ 1 := hcop_pm.gcd_eq_one ▸ Nat.dvd_gcd hm_pa dvd_rfl
      exact absurd (Nat.le_of_dvd zero_lt_one hm1) (by omega)
    have hu_ne_A : u ≠ dA := fun heq ↦ hh_not_dvd_pa (by
      have hv : h = p ^ a := congrArg Subtype.val heq
      rw [hv])
    have hpa_dvd_h : p ^ a ∣ h := by
      rcases (cyclicDivisorPsiGraph_adj u dA).mp (huniv_adj dA hu_ne_A) with ⟨hd, _⟩ | ⟨hd, _⟩
      · exact absurd hd hh_not_dvd_pa
      · exact hd
    have hn_dvd_h : n ∣ h := hm_mul ▸ hcop_pm.mul_dvd_of_dvd_of_dvd hpa_dvd_h hm_dvd_h
    exact absurd (Nat.le_of_dvd (zero_lt_one.trans hh_gt1) hn_dvd_h) (not_le_of_gt hlt_n)
  · have hm_eq1 : m = 1 := by omega
    have hn_eq : n = p ^ a := by rw [← hm_mul, hm_eq1, mul_one]
    obtain ⟨r, hr_le_a, hr_eq⟩ := (Nat.dvd_prime_pow hp).mp (hn_eq ▸ hh_dvd)
    have hr_ge1 : 1 ≤ r := by
      rcases eq_or_ne r 0 with rfl | hr0
      · rw [pow_zero] at hr_eq; omega
      · omega
    have hr_lt_a : r < a := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hr_eq ▸ hn_eq ▸ hlt_n)
    let dK : NontrivialDivisor n :=
      ⟨p ^ (r + 1), hn_eq ▸ Nat.pow_dvd_pow p hr_lt_a, one_lt_pow₀ hp.one_lt (by omega)⟩
    have hdvd_K : u.1 ∣ dK.1 := by
      change h ∣ p ^ (r + 1)
      rw [hr_eq]
      exact Nat.pow_dvd_pow p (Nat.le_succ r)
    have hlt_K : u.1 < dK.1 := by
      change h < p ^ (r + 1)
      rw [hr_eq]
      exact Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self r)
    have hpsi_K : Nat.cyclicElementOrderSum (p ^ r) ∣
        Nat.cyclicElementOrderSum (p ^ (r + 1)) := by
      have hadj := (cyclicDivisorPsiGraph_adj_of_dvd_lt hdvd_K hlt_K).mp
        (huniv_adj dK fun heq ↦ hlt_K.ne (congrArg Subtype.val heq))
      change Nat.cyclicElementOrderSum h ∣ Nat.cyclicElementOrderSum (p ^ (r + 1)) at hadj
      rwa [hr_eq] at hadj
    have hodd_dvd : 2 * r + 1 ∣ 2 * (r + 1) + 1 :=
      (hp.cyclicElementOrderSum_pow_dvd_iff r (r + 1)).mp hpsi_K
    have hd2 : 2 * r + 1 ∣ 2 := by
      have hsum : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
      exact (Nat.dvd_add_right dvd_rfl).mp (hsum ▸ hodd_dvd)
    have hle2 := Nat.le_of_dvd (by decide : 0 < 2) hd2
    omega

/-- A nontrivial finite group $G$ is $\psi$-divisible if and only if its $\psi$-divisibility graph
$\psi_G$ possesses a universal vertex. -/
theorem isPsiDivisible_iff_exists_isUniversal (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    Group.IsPsiDivisible G ↔ ∃ u : PsiVertex G, (psiDivisibilityGraph G).IsUniversal u := by
  refine ⟨fun hpsi ↦ ⟨topPsiVertex G, ?_⟩, fun ⟨u, hu⟩ ↦ ?_⟩
  · rw [← SimpleGraph.neighborSet_eq_compl_singleton]
    ext w
    simp only [SimpleGraph.mem_neighborSet, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨fun hadj hw ↦ (psiDivisibilityGraph G).loopless.irrefl (topPsiVertex G) (hw ▸ hadj),
      fun hw ↦ ?_⟩
    have hw_lt : w.1 < (⊤ : Subgroup G) :=
      lt_of_le_of_ne le_top fun htop ↦ hw (Subtype.ext htop)
    refine Or.inr ⟨hw_lt, ?_⟩
    rw [coe_topPsiVertex, Monoid.elementOrderSum_congr (Subgroup.topEquiv (G := G))]
    rw [Group.isPsiDivisible_iff] at hpsi
    exact hpsi w.1
  · by_cases hu_top : u.1 = ⊤
    · rw [Group.isPsiDivisible_iff]
      intro K
      rcases eq_or_ne K ⊥ with rfl | hK_bot
      · have hbot_sum : Monoid.elementOrderSum (⊥ : Subgroup G) = 1 := by
          rw [Monoid.elementOrderSum_eq_sum, Finset.univ_unique, Finset.sum_singleton]
          exact orderOf_eq_one_iff.mpr (Subsingleton.elim _ 1)
        rw [hbot_sum]
        exact one_dvd _
      · rcases eq_or_ne K ⊤ with rfl | hK_top
        · rw [Monoid.elementOrderSum_congr (Subgroup.topEquiv (G := G))]
        · let w : PsiVertex G := ⟨K, hK_bot⟩
          have hne : w ≠ u := fun heq ↦ hK_top ((congrArg Subtype.val heq).trans hu_top)
          have hmem : w ∈ (psiDivisibilityGraph G).neighborSet u := by
            rw [SimpleGraph.neighborSet_eq_compl_singleton.mpr hu]
            exact hne
          have hlt : w.1 < u.1 := hu_top ▸ lt_of_le_of_ne le_top hK_top
          have hdvd := (psiDivisibilityGraph_adj_of_lt hlt).mp hmem.symm
          rwa [hu_top, Monoid.elementOrderSum_congr (Subgroup.topEquiv (G := G))] at hdvd
    · exfalso
      obtain ⟨g, hg_not_mem⟩ : ∃ g : G, g ∉ u.1 := by
        by_contra! hall
        exact hu_top (by ext x; simp [hall x])
      let C : Subgroup G := Subgroup.zpowers g
      have hg_ne1 : g ≠ 1 := fun h1 ↦ hg_not_mem (h1 ▸ u.1.one_mem)
      have hC_ne_bot : C ≠ ⊥ := fun hbot ↦
        hg_ne1 (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers g))
      have hC_not_le : ¬ C ≤ u.1 := fun hle ↦ hg_not_mem (hle (Subgroup.mem_zpowers g))
      let vC : PsiVertex G := ⟨C, hC_ne_bot⟩
      have hvC_ne : vC ≠ u := fun heq ↦ hC_not_le (le_of_eq (congrArg Subtype.val heq))
      have hadj_C : (psiDivisibilityGraph G).Adj u vC := by
        have hmem : vC ∈ ({u} : Set (PsiVertex G))ᶜ := hvC_ne
        rwa [← SimpleGraph.neighborSet_eq_compl_singleton.mpr hu, SimpleGraph.mem_neighborSet]
          at hmem
      have hu_lt_C : u.1 < C := by
        rcases (psiDivisibilityGraph_adj u vC).mp hadj_C with ⟨hlt, _⟩ | ⟨hlt, _⟩
        · exact hlt
        · exact absurd hlt.le hC_not_le
      let H₀ : Subgroup C := u.1.subgroupOf C
      have hH₀_map : H₀.map C.subtype = u.1 := Subgroup.map_subgroupOf_eq_of_le hu_lt_C.le
      have hH₀_ne_bot : H₀ ≠ ⊥ := fun hbot ↦ u.2 (by rw [← hH₀_map, hbot, Subgroup.map_bot])
      let u₀ : PsiVertex C := ⟨H₀, hH₀_ne_bot⟩
      have hu₀_univ : (psiDivisibilityGraph C).IsUniversal u₀ := by
        rw [← SimpleGraph.neighborSet_eq_compl_singleton]
        ext w₀
        simp only [SimpleGraph.mem_neighborSet, Set.mem_compl_iff, Set.mem_singleton_iff]
        refine ⟨fun hadj hw ↦ (psiDivisibilityGraph C).loopless.irrefl u₀ (hw ▸ hadj),
          fun hw₀ ↦ ?_⟩
        let L : Subgroup G := w₀.1.map C.subtype
        have hmap_le : ∀ A B : Subgroup C, A.map C.subtype ≤ B.map C.subtype ↔ A ≤ B :=
          fun A B ↦ ⟨fun h x hx ↦ by
            obtain ⟨y, hy, hyx⟩ := h ⟨x, hx, rfl⟩
            exact Subtype.val_injective hyx ▸ hy, Subgroup.map_mono⟩
        have hmap_lt : ∀ A B : Subgroup C, A.map C.subtype < B.map C.subtype ↔ A < B :=
          fun A B ↦ by simp only [lt_iff_le_not_ge, hmap_le]
        have hL_ne_bot : L ≠ ⊥ := fun hbot ↦ w₀.2 (le_bot_iff.mp
          ((hmap_le w₀.1 ⊥).mp (by simpa [L] using le_of_eq hbot)))
        let wL : PsiVertex G := ⟨L, hL_ne_bot⟩
        have hwL_ne : wL ≠ u := fun heq ↦ hw₀ (Subtype.ext (le_antisymm
          ((hmap_le w₀.1 H₀).mp (by rw [hH₀_map]; exact le_of_eq (congrArg Subtype.val heq)))
          ((hmap_le H₀ w₀.1).mp (by rw [hH₀_map]; exact ge_of_eq (congrArg Subtype.val heq)))))
        have hadj_L : (psiDivisibilityGraph G).Adj u wL := by
          have hmem : wL ∈ ({u} : Set (PsiVertex G))ᶜ := hwL_ne
          rwa [← SimpleGraph.neighborSet_eq_compl_singleton.mpr hu, SimpleGraph.mem_neighborSet]
            at hmem
        have hpsi_eq : ∀ A : Subgroup C,
            Monoid.elementOrderSum (A.map C.subtype) = Monoid.elementOrderSum A := fun A ↦
          (Monoid.elementOrderSum_congr
            (Subgroup.equivMapOfInjective A C.subtype Subtype.val_injective)).symm
        rw [psiDivisibilityGraph_adj] at hadj_L ⊢
        change (u.1 < L ∧ Monoid.elementOrderSum u.1 ∣ Monoid.elementOrderSum L) ∨
            (L < u.1 ∧ Monoid.elementOrderSum L ∣ Monoid.elementOrderSum u.1) at hadj_L
        rw [← hH₀_map] at hadj_L
        simpa only [L, hmap_lt, hpsi_eq] using hadj_L
      let isoC := cyclicPsiDivisibilityGraphIso (rfl : Nat.card C = Nat.card C)
      have hcard_H₀ : Nat.card H₀ < Nat.card C :=
        lt_of_le_of_ne
          (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card H₀)) fun heq ↦ by
            have htop₀ : H₀ = ⊤ := Subgroup.eq_top_of_card_eq H₀ heq
            have heq_C : u.1 = C := by
              rw [← hH₀_map, htop₀]
              ext x
              exact ⟨fun ⟨y, _, hyx⟩ ↦ hyx ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, Subgroup.mem_top _, rfl⟩⟩
            exact hu_lt_C.ne heq_C
      have hiso_univ : (cyclicDivisorPsiGraph (Nat.card C)).IsUniversal (isoC u₀) := by
        rw [← SimpleGraph.neighborSet_eq_compl_singleton]
        ext d
        simp only [SimpleGraph.mem_neighborSet, Set.mem_compl_iff, Set.mem_singleton_iff]
        refine ⟨fun hadj hd ↦ (cyclicDivisorPsiGraph _).loopless.irrefl _ (hd ▸ hadj),
          fun hd ↦ ?_⟩
        have hne₀ : isoC.symm d ≠ u₀ := fun h ↦ hd (by simpa using congrArg isoC h)
        have hmem₀ : isoC.symm d ∈ (psiDivisibilityGraph C).neighborSet u₀ := by
          rw [SimpleGraph.neighborSet_eq_compl_singleton.mpr hu₀_univ]
          exact hne₀
        simpa using isoC.map_adj_iff.mpr hmem₀
      exact not_isUniversal_cyclicDivisorPsiGraph_of_lt (isoC u₀) hcard_H₀ hiso_univ

private lemma isDominatingSet_singleton_iff_isUniversal {V : Type*} (Γ : SimpleGraph V) (u : V) :
    Γ.IsDominatingSet {u} ↔ Γ.IsUniversal u := by
  rw [SimpleGraph.isDominatingSet_iff_setClosedNeighborSet_eq_univ,
    SimpleGraph.setClosedNeighborSet_singleton, SimpleGraph.closedNeighborSet_def,
    SimpleGraph.insert_neighborSet_eq_univ]

/-- A nontrivial finite group $G$ is $\psi$-divisible if and only if $\psi_G$ admits a singleton
dominating set $\{u\}$. -/
theorem isPsiDivisible_iff_exists_singleton_dominatingSet (G : Type*) [Group G] [Finite G]
    [Nontrivial G] :
    Group.IsPsiDivisible G ↔ ∃ u : PsiVertex G, (psiDivisibilityGraph G).IsDominatingSet {u} := by
  simp_rw [isDominatingSet_singleton_iff_isUniversal]
  exact isPsiDivisible_iff_exists_isUniversal G

/-- A nontrivial finite group $G$ is $\psi$-divisible if and only if the domination number
$\gamma(\psi_G)$ equals $1$. -/
theorem isPsiDivisible_iff_dominationNumber_eq_one (G : Type*) [Group G] [Finite G] [Nontrivial G]
    [Fintype (PsiVertex G)] :
    Group.IsPsiDivisible G ↔ (psiDivisibilityGraph G).dominationNumber = 1 := by
  rw [isPsiDivisible_iff_exists_singleton_dominatingSet]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h1 ↦ ?_⟩
  · refine le_antisymm ?_ (psiDivisibilityGraph G).one_le_dominationNumber_of_nonempty
    have hle := (psiDivisibilityGraph G).dominationNumber_le_of_isDominatingSet
      (S := ({u} : Finset (PsiVertex G))) (by simpa using hu)
    simpa using hle
  · obtain ⟨S, hS, hcard⟩ :=
      (psiDivisibilityGraph G).exists_isDominatingSet_card_eq_dominationNumber
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (hcard.trans h1)
    exact ⟨u, by simpa using hS⟩

end UniversalAndDomination

/-! ### 5. Equivalence for Finite Commutative Groups and Intended-Domain Checks -/

section AbelianEquivalence

/-- For any nontrivial finite commutative group $G$, the following three conditions are
equivalent:
1. $G$ is $\psi$-divisible;
2. $G$ is cyclic of squarefree order;
3. $\psi_G$ has a universal vertex. -/
theorem tfae_isPsiDivisible_commGroup (G : Type*) [CommGroup G] [Finite G] [Nontrivial G] :
    List.TFAE
      [Group.IsPsiDivisible G,
        IsCyclic G ∧ Squarefree (Nat.card G),
        ∃ u : PsiVertex G, (psiDivisibilityGraph G).IsUniversal u] := by
  tfae_have 1 ↔ 2 := Group.isPsiDivisible_iff_isCyclic_and_squarefree G
  tfae_have 1 ↔ 3 := isPsiDivisible_iff_exists_isUniversal G
  tfae_finish

/-- For any nontrivial finite commutative group $G$, $\psi_G$ admits a universal vertex if and
only if $G$ is cyclic of squarefree order. -/
theorem exists_isUniversal_psiDivisibilityGraph_commGroup_iff (G : Type*) [CommGroup G] [Finite G]
    [Nontrivial G] :
    (∃ u : PsiVertex G, (psiDivisibilityGraph G).IsUniversal u) ↔
      IsCyclic G ∧ Squarefree (Nat.card G) :=
  (isPsiDivisible_iff_exists_isUniversal G).symm.trans
    (Group.isPsiDivisible_iff_isCyclic_and_squarefree G)

/-- Positive intended-domain check on $C_6$ (`Multiplicative (ZMod 6)`): $C_6$ is $\psi$-divisible
and $\psi_{C_6}$ possesses a universal vertex. -/
theorem isPsiDivisible_and_exists_isUniversal_zmod_six :
    Group.IsPsiDivisible (Multiplicative (ZMod 6)) ∧
      ∃ u : PsiVertex (Multiplicative (ZMod 6)),
        (psiDivisibilityGraph (Multiplicative (ZMod 6))).IsUniversal u := by
  have hcard : Nat.card (Multiplicative (ZMod 6)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have _ : Nontrivial (Multiplicative (ZMod 6)) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; decide)
  have hsq : Squarefree (Nat.card (Multiplicative (ZMod 6))) := by
    rw [hcard]
    intro x hx
    have hle : x * x ≤ 6 := Nat.le_of_dvd (by decide) hx
    have hx_lt : x < 3 := by nlinarith
    have hxc : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases hxc with rfl | rfl | rfl
    · exact absurd hx (by decide)
    · exact isUnit_one
    · exact absurd hx (by decide)
  have hpsi : Group.IsPsiDivisible (Multiplicative (ZMod 6)) :=
    (Group.isPsiDivisible_iff_isCyclic_and_squarefree _).mpr ⟨inferInstance, hsq⟩
  exact ⟨hpsi, (isPsiDivisible_iff_exists_isUniversal _).mp hpsi⟩

/-- Negative intended-domain check on $C_4$ (`Multiplicative (ZMod 4)`): $C_4$ is not
$\psi$-divisible and $\psi_{C_4}$ has no universal vertex. -/
theorem not_isPsiDivisible_and_not_exists_isUniversal_zmod_four :
    ¬ Group.IsPsiDivisible (Multiplicative (ZMod 4)) ∧
      ¬ ∃ u : PsiVertex (Multiplicative (ZMod 4)),
        (psiDivisibilityGraph (Multiplicative (ZMod 4))).IsUniversal u := by
  have hcard : Nat.card (Multiplicative (ZMod 4)) = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have _ : Nontrivial (Multiplicative (ZMod 4)) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; decide)
  have hnsq : ¬ Squarefree (Nat.card (Multiplicative (ZMod 4))) := by
    rw [hcard]
    intro hsq
    exact absurd (Nat.isUnit_iff.mp (hsq 2 (by decide))) (by decide)
  have hnpsi : ¬ Group.IsPsiDivisible (Multiplicative (ZMod 4)) := fun h ↦
    hnsq ((Group.isPsiDivisible_iff_isCyclic_and_squarefree _).mp h).2
  exact ⟨hnpsi, fun hu ↦ hnpsi ((isPsiDivisible_iff_exists_isUniversal _).mpr hu)⟩

end AbelianEquivalence

end Papers.arxiv_2203_00071

end
