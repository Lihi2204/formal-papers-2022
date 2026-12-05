module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Primitive ideals and
   Jacobson's structure spaces of noncommutative semigroups", arXiv:2209.12507,
   https://arxiv.org/abs/2209.12507. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12507.PrimitiveIdeals
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sober
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Basic

/-!
# The Jacobson Topology on $\mathrm{Prim}(S)$

This module formalizes Section 2 of Amartya Goswami, *Primitive ideals and Jacobson's structure
spaces of noncommutative semigroups* (`arXiv:2209.12507`): the kernel $\mathcal{D}_X$ and
Kuratowski closure operator $\mathcal{C}(X)$, the Jacobson topology on $\mathrm{Prim}(S)$,
$T_0$-separation, compactness for monoids, irreducible closed subsets, generic points, irreducible
components, Noetherianity, finiteness of minimal primitive ideals, and continuity of pullback maps.

## Main declarations

- `Papers.arxiv_2209_12507.idealKernel`, `Papers.arxiv_2209_12507.jacobsonClosure`,
  `Papers.arxiv_2209_12507.zeroLocus`
- `Papers.arxiv_2209_12507.jacobsonClosure_empty`,
  `Papers.arxiv_2209_12507.subset_jacobsonClosure`,
  `Papers.arxiv_2209_12507.jacobsonClosure_idem`,
  `Papers.arxiv_2209_12507.jacobsonClosure_union`
- `Papers.arxiv_2209_12507.Prim.instTopologicalSpace`,
  `Papers.arxiv_2209_12507.Prim.closure_eq_jacobsonClosure`
- `Papers.arxiv_2209_12507.Prim.instT0Space`
- `Papers.arxiv_2209_12507.Prim.instCompactSpace`
- `Papers.arxiv_2209_12507.Prim.isIrreducible_and_isClosed_iff_exists_closure_singleton`,
  `Papers.arxiv_2209_12507.Prim.quasiSober_of_prime_imp_primitive`,
  `Papers.arxiv_2209_12507.Prim.quasiSober_of_commSemigroup_withZero`
- `Papers.arxiv_2209_12507.Prim.isGenericPoint_unique`,
  `Papers.arxiv_2209_12507.Prim.existsUnique_isGenericPoint`
- `Papers.arxiv_2209_12507.Prim.mem_irreducibleComponents_iff`
- `Papers.arxiv_2209_12507.Prim.noetherianSpace_of_noetherian`
- `Papers.arxiv_2209_12507.Prim.finite_irreducibleComponents_of_noetherian`,
  `Papers.arxiv_2209_12507.Prim.finite_minimalPrimitive_of_noetherian_quasiSober`
- `Papers.arxiv_2209_12507.Prim.comap`, `Papers.arxiv_2209_12507.Prim.continuous_comap`

## Source correspondence

- `main.tex` (`arXiv:2209.12507`), Section 2:
  - Equation (1) (lines 155–158): `idealKernel`, `jacobsonClosure`
  - Proposition 2.1 (lines 162–179): `jacobsonClosure_empty`,
    `subset_jacobsonClosure`, `jacobsonClosure_idem`, `jacobsonClosure_union`
  - Proposition 2.2 (lines 185–187): `Prim.instT0Space`
  - Theorem 2.3 (lines 189–199): `Prim.instCompactSpace`
  - Lemma 2.4 (lines 204–212, repaired under `QuasiSober (Prim S)`):
    `Prim.isIrreducible_closure_singleton`, `Prim.idealKernel_proper_and_prime_of_isIrreducible`,
    `Prim.exists_closure_singleton_eq_iff_isPrimitive_idealKernel`,
    `Prim.isIrreducible_and_isClosed_iff_exists_closure_singleton`,
    `Prim.quasiSober_of_prime_imp_primitive`
  - Proposition 2.5 (lines 214–220, existence repaired under `QuasiSober (Prim S)`):
    `Prim.isGenericPoint_unique`, `Prim.existsUnique_isGenericPoint`
  - Proposition 2.6 (lines 224–230, repaired under `QuasiSober (Prim S)`):
    `Prim.mem_irreducibleComponents_iff`
  - Proposition 2.7 (lines 235–242): `Prim.noetherianSpace_of_noetherian`
  - Corollary 2.8 (lines 244–253, minimal primitive finiteness repaired under `QuasiSober (Prim
    S)`):
    `Prim.finite_irreducibleComponents_of_noetherian`,
    `Prim.finite_minimalPrimitive_of_noetherian_quasiSober`
  - Proposition 2.9 (lines 255–265, repaired for surjective homomorphisms):
    `Prim.comap`, `Prim.continuous_comap`
- See `Papers/arxiv_2209_12507/Counterexamples.lean`,
  `Papers/arxiv_2209_12507/NonSoberCounterexample.lean`, and `README.md#formalization-notes`.
-/

public section

universe u v

namespace Papers.arxiv_2209_12507

open Set TopologicalSpace
open scoped Pointwise

/-! ### 1. Kernel $\mathcal{D}_X$, Kuratowski Closure $\mathcal{C}(X)$, and Jacobson Topology -/

section Kuratowski

variable {S : Type u} [Semigroup S]

/-- The kernel $\mathcal{D}_X = \bigcap_{\mathfrak{q} \in X} \mathfrak{q}$ of a subset
$X \subseteq \mathrm{Prim}(S)$, bundled as a (possibly empty) two-sided ideal of $S$. -/
def idealKernel (X : Set (Prim S)) : Semigroup.TwoSidedIdeal S :=
  Semigroup.TwoSidedIdeal.ofSet (⋂ q ∈ X, (q.asIdeal : Set S))
    (Semigroup.isTwoSidedIdeal_sInter fun _ h ↦ by
      rcases h with ⟨q, rfl⟩
      exact Semigroup.isTwoSidedIdeal_sInter fun _ h' ↦ by
        rcases h' with ⟨_, rfl⟩
        exact q.asIdeal.isTwoSidedIdeal)

@[simp]
theorem mem_idealKernel_iff {X : Set (Prim S)} {s : S} :
    s ∈ idealKernel X ↔ ∀ q ∈ X, s ∈ q.asIdeal := by
  change s ∈ (⋂ q ∈ X, (q.asIdeal : Set S)) ↔ _
  simp

theorem coe_idealKernel (X : Set (Prim S)) :
    (idealKernel X : Set S) = ⋂ q ∈ X, (q.asIdeal : Set S) := by rfl

@[simp]
theorem idealKernel_empty : idealKernel (∅ : Set (Prim S)) = topIdeal S := by
  ext s
  simp

@[simp]
theorem idealKernel_singleton (p : Prim S) : idealKernel ({p} : Set (Prim S)) = p.asIdeal := by
  ext s
  simp

theorem idealKernel_anti {X Y : Set (Prim S)} (hXY : X ⊆ Y) : idealKernel Y ≤ idealKernel X :=
  fun _ hs ↦ mem_idealKernel_iff.mpr fun q hq ↦ mem_idealKernel_iff.mp hs q (hXY hq)

theorem coe_idealKernel_union (X Y : Set (Prim S)) :
    (idealKernel (X ∪ Y) : Set S) = (idealKernel X : Set S) ∩ (idealKernel Y : Set S) := by
  ext s
  simp only [SetLike.mem_coe, mem_idealKernel_iff, Set.mem_union, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun q hq ↦ h q (Or.inl hq), fun q hq ↦ h q (Or.inr hq)⟩,
    fun ⟨hX, hY⟩ q hq ↦ hq.elim (hX q) (hY q)⟩

/-- The zero locus (hull)
$V(A) = \{\mathfrak{p} \in \mathrm{Prim}(S) \mid A \subseteq \mathfrak{p}\}$
associated to a subset $A \subseteq S$. -/
def zeroLocus (A : Set S) : Set (Prim S) :=
  {p : Prim S | A ⊆ (p.asIdeal : Set S)}

lemma zeroLocus_def (A : Set S) : zeroLocus A = {p : Prim S | A ⊆ (p.asIdeal : Set S)} := by rfl

@[simp]
theorem mem_zeroLocus_iff {A : Set S} {p : Prim S} :
    p ∈ zeroLocus A ↔ A ⊆ (p.asIdeal : Set S) := by rfl

/-- The Jacobson (hull-kernel) closure operator
$\mathcal{C}(X) = \{\mathfrak{p} \in \mathrm{Prim}(S) \mid \mathcal{D}_X \subseteq \mathfrak{p}\}$
on $\mathrm{Prim}(S)$ (Equation `\label{clop}`). -/
def jacobsonClosure (X : Set (Prim S)) : Set (Prim S) :=
  zeroLocus (idealKernel X : Set S)

lemma jacobsonClosure_def (X : Set (Prim S)) :
    jacobsonClosure X = zeroLocus (idealKernel X : Set S) := by rfl

@[simp]
theorem mem_jacobsonClosure_iff {X : Set (Prim S)} {p : Prim S} :
    p ∈ jacobsonClosure X ↔ idealKernel X ≤ p.asIdeal := by rfl

/-- Kuratowski condition (i): $\mathcal{C}(\emptyset) = \emptyset$
(Proposition `\label{ztp}`(\ref{clee})). -/
@[simp]
theorem jacobsonClosure_empty : jacobsonClosure (∅ : Set (Prim S)) = ∅ := by
  ext p
  simp only [mem_jacobsonClosure_iff, idealKernel_empty, Set.mem_empty_iff_false, iff_false]
  intro hle
  apply p.coe_ne_univ
  exact Set.eq_univ_iff_forall.mpr fun s ↦ hle (mem_topIdeal s)

/-- Kuratowski condition (ii): $X \subseteq \mathcal{C}(X)$
(Proposition `\label{ztp}`(\ref{clxx})). -/
theorem subset_jacobsonClosure (X : Set (Prim S)) : X ⊆ jacobsonClosure X :=
  fun p hp _ hs ↦ mem_idealKernel_iff.mp hs p hp

theorem jacobsonClosure_mono {X Y : Set (Prim S)} (hXY : X ⊆ Y) :
    jacobsonClosure X ⊆ jacobsonClosure Y :=
  fun _ hp ↦ (idealKernel_anti hXY).trans hp

/-- Kuratowski condition (iii): $\mathcal{C}(\mathcal{C}(X)) = \mathcal{C}(X)$
(Proposition `\label{ztp}`(\ref{clclx})). -/
@[simp]
theorem jacobsonClosure_idem (X : Set (Prim S)) :
    jacobsonClosure (jacobsonClosure X) = jacobsonClosure X := by
  refine Set.Subset.antisymm ?_ (subset_jacobsonClosure _)
  intro p hp
  rw [mem_jacobsonClosure_iff] at hp ⊢
  refine le_trans ?_ hp
  intro s hs
  exact mem_idealKernel_iff.mpr fun q hq ↦ (mem_jacobsonClosure_iff.mp hq) hs

/-- Kuratowski condition (iv): $\mathcal{C}(X \cup Y) = \mathcal{C}(X) \cup \mathcal{C}(Y)$
(Proposition `\label{ztp}`(\ref{clxy})). -/
theorem jacobsonClosure_union (X Y : Set (Prim S)) :
    jacobsonClosure (X ∪ Y) = jacobsonClosure X ∪ jacobsonClosure Y := by
  refine Set.Subset.antisymm ?_
    (Set.union_subset (jacobsonClosure_mono Set.subset_union_left)
      (jacobsonClosure_mono Set.subset_union_right))
  intro p hp
  rw [mem_jacobsonClosure_iff] at hp
  by_cases hX : (idealKernel X : Set S).Nonempty
  · by_cases hY : (idealKernel Y : Set S).Nonempty
    · have hmul : (idealKernel X : Set S) * (idealKernel Y : Set S) ⊆ (p.asIdeal : Set S) := by
        refine (ideal_mul_subset_inter (idealKernel X) (idealKernel Y)).trans ?_
        rw [← coe_idealKernel_union]
        exact hp
      have hprime := p.isPrimitive.isPrimeIdeal
      exact (isPrimeIdeal_iff.mp hprime).2.2 (idealKernel X) (idealKernel Y) hX hY hmul
    · rw [Set.not_nonempty_iff_eq_empty] at hY
      right
      rw [mem_jacobsonClosure_iff]
      intro s hs
      have : s ∈ (idealKernel Y : Set S) := hs
      rw [hY] at this
      exact False.elim this
  · rw [Set.not_nonempty_iff_eq_empty] at hX
    left
    rw [mem_jacobsonClosure_iff]
    intro s hs
    have : s ∈ (idealKernel X : Set S) := hs
    rw [hX] at this
    exact False.elim this

/-- The zero locus $V(A)$ is fixed by the Jacobson closure operator $\mathcal{C}$. -/
theorem jacobsonClosure_zeroLocus (A : Set S) :
    jacobsonClosure (zeroLocus A) = zeroLocus A := by
  refine Set.Subset.antisymm ?_ (subset_jacobsonClosure _)
  intro p hp
  rw [mem_jacobsonClosure_iff] at hp
  rw [mem_zeroLocus_iff]
  intro s hs
  exact hp (mem_idealKernel_iff.mpr fun q hq ↦ (mem_zeroLocus_iff.mp hq) hs)

/-- The Jacobson (hull-kernel) topology on $\mathrm{Prim}(S)$, whose closed sets are the fixed
points of $\mathcal{C}$. -/
instance Prim.instTopologicalSpace : TopologicalSpace (Prim S) :=
  TopologicalSpace.ofClosed {X : Set (Prim S) | jacobsonClosure X = X}
    jacobsonClosure_empty
    (fun A hA ↦ by
      change jacobsonClosure (⋂₀ A) = ⋂₀ A
      refine Set.Subset.antisymm ?_ (subset_jacobsonClosure _)
      intro p hp X hXA
      have hcl : jacobsonClosure X = X := hA hXA
      rw [← hcl]
      exact jacobsonClosure_mono (Set.sInter_subset_of_mem hXA) hp)
    (fun A hA B hB ↦ by
      change jacobsonClosure (A ∪ B) = A ∪ B
      rw [jacobsonClosure_union, hA, hB])

namespace Prim

/-- A subset of $\mathrm{Prim}(S)$ is closed in the Jacobson topology if and only if
$\mathcal{C}(X) = X$. -/
theorem isClosed_iff {X : Set (Prim S)} : IsClosed X ↔ jacobsonClosure X = X := by
  rw [← isOpen_compl_iff]
  change Xᶜᶜ ∈ {Y : Set (Prim S) | jacobsonClosure Y = Y} ↔ jacobsonClosure X = X
  rw [compl_compl]
  rfl

/-- The topological closure in the Jacobson topology coincides with $\mathcal{C}(X)$. -/
@[simp]
theorem closure_eq_jacobsonClosure (X : Set (Prim S)) : closure X = jacobsonClosure X := by
  refine Set.Subset.antisymm ?_ ?_
  · exact closure_minimal (subset_jacobsonClosure X)
      (isClosed_iff.mpr (jacobsonClosure_idem X))
  · exact (jacobsonClosure_mono subset_closure).trans
      (isClosed_iff.mp isClosed_closure).le

/-- The closure of a singleton $\{\mathfrak{p}\}$ in $\mathrm{Prim}(S)$ is
$\{\mathfrak{q} \in \mathrm{Prim}(S) \mid \mathfrak{p} \le \mathfrak{q}\}$. -/
theorem closure_singleton_eq (p : Prim S) :
    closure ({p} : Set (Prim S)) = {q : Prim S | p ≤ q} := by
  ext q
  simp only [closure_eq_jacobsonClosure, mem_jacobsonClosure_iff, idealKernel_singleton,
    Set.mem_ofPred_eq, Prim.le_iff]

/-- Every zero locus $V(A)$ is closed in $\mathrm{Prim}(S)$. -/
theorem isClosed_zeroLocus (A : Set S) : IsClosed (zeroLocus A) :=
  isClosed_iff.mpr (jacobsonClosure_zeroLocus A)

/-- Every closed subset $K$ of $\mathrm{Prim}(S)$ equals $V(\mathcal{D}_K)$. -/
theorem zeroLocus_idealKernel_eq_of_isClosed {K : Set (Prim S)} (hK : IsClosed K) :
    zeroLocus (idealKernel K : Set S) = K :=
  isClosed_iff.mp hK

/-! ### 2. $T_0$-Separation and Compactness for Monoids -/

/-- Every structure space $\mathrm{Prim}(S)$ is a $T_0$-space (Proposition `\label{t0a}`). -/
instance instT0Space : T0Space (Prim S) := by
  refine ⟨fun p q hpq ↦ ?_⟩
  have hcl : closure ({p} : Set (Prim S)) = closure ({q} : Set (Prim S)) :=
    inseparable_iff_closure_eq.mp hpq
  have hp_mem : p ∈ closure ({q} : Set (Prim S)) := hcl ▸ subset_closure rfl
  have hq_mem : q ∈ closure ({p} : Set (Prim S)) := hcl.symm ▸ subset_closure rfl
  rw [closure_singleton_eq] at hp_mem hq_mem
  exact le_antisymm hq_mem hp_mem

end Prim

end Kuratowski

section Compactness

variable {S : Type u} [Monoid S]

/-- If $S$ is a semigroup with identity (a monoid), then the structure space $\mathrm{Prim}(S)$
is compact (Theorem `\label{csb}`). -/
instance Prim.instCompactSpace : CompactSpace (Prim S) := by
  by_cases hne : Nonempty (Prim S)
  · obtain ⟨p₀⟩ := hne
    have hmax_ne : (greatestProperIdeal S : Set S).Nonempty :=
      p₀.nonempty.mono (le_greatestProperIdeal_of_coe_ne_univ p₀.coe_ne_univ)
    let m : Prim S := ⟨greatestProperIdeal S, isPrimitiveIdeal_greatestProperIdeal hmax_ne⟩
    have hm_mem_closed : ∀ {K : Set (Prim S)}, IsClosed K → K.Nonempty → m ∈ K := by
      intro K hK ⟨p, hp⟩
      rw [← Prim.zeroLocus_idealKernel_eq_of_isClosed hK, mem_zeroLocus_iff]
      intro s hs
      have hsp : s ∈ p.asIdeal := mem_idealKernel_iff.mp hs p hp
      exact le_greatestProperIdeal_of_coe_ne_univ p.coe_ne_univ hsp
    refine isCompact_univ_iff.mp ?_
    refine isCompact_iff_finite_subcover.mpr fun U hU hcov ↦ ?_
    have hm_union : m ∈ ⋃ i, U i := hcov (Set.mem_univ m)
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hm_union
    refine ⟨{i₀}, fun p _ ↦ ?_⟩
    simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
    by_contra hpU
    have hne_compl : (U i₀)ᶜ.Nonempty := ⟨p, hpU⟩
    exact (hm_mem_closed (hU i₀).isClosed_compl hne_compl) hi₀
  · have : IsEmpty (Prim S) := not_nonempty_iff.mp hne
    infer_instance

end Compactness

/-! ### 3. Irreducible Closed Subsets, Generic Points, and Irreducible Components -/

section Irreducibility

variable {S : Type u} [Semigroup S]

namespace Prim

/-- For every $\mathfrak{p} \in \mathrm{Prim}(S)$, the singleton closure $\mathcal{C}(\mathfrak{p})$
is irreducible. -/
theorem isIrreducible_closure_singleton (p : Prim S) :
    IsIrreducible (closure ({p} : Set (Prim S))) :=
  isIrreducible_singleton.closure

/-- If $K \subseteq \mathrm{Prim}(S)$ is irreducible, then its kernel $\mathcal{D}_K$
is proper and satisfies the prime ideal product condition
$\mathfrak{a}\mathfrak{b} \subseteq \mathcal{D}_K \implies \mathfrak{a} \subseteq \mathcal{D}_K
\lor \mathfrak{b} \subseteq \mathcal{D}_K$. -/
theorem idealKernel_proper_and_prime_of_isIrreducible {K : Set (Prim S)}
    (hK_irr : IsIrreducible K) :
    (idealKernel K : Set S) ≠ Set.univ ∧
      ∀ a b : Semigroup.TwoSidedIdeal S,
        (a : Set S).Nonempty → (b : Set S).Nonempty →
        (a : Set S) * (b : Set S) ⊆ (idealKernel K : Set S) →
        a ≤ idealKernel K ∨ b ≤ idealKernel K := by
  constructor
  · intro huniv
    obtain ⟨p, hp⟩ := hK_irr.nonempty
    apply p.coe_ne_univ
    refine Set.eq_univ_iff_forall.mpr fun s ↦ ?_
    have hs : s ∈ (idealKernel K : Set S) := huniv.symm ▸ Set.mem_univ s
    exact mem_idealKernel_iff.mp hs p hp
  · intro a b ha hb hab
    have hsub : K ⊆ zeroLocus (a : Set S) ∪ zeroLocus (b : Set S) := by
      intro p hp
      have habp : (a : Set S) * (b : Set S) ⊆ (p.asIdeal : Set S) :=
        hab.trans fun s hs ↦ mem_idealKernel_iff.mp hs p hp
      rcases (isPrimeIdeal_iff.mp p.isPrimitive.isPrimeIdeal).2.2 a b ha hb habp with ha' | hb'
      · exact Or.inl ha'
      · exact Or.inr hb'
    have hcases := (isPreirreducible_iff_isClosed_union_isClosed.mp hK_irr.isPreirreducible)
      (zeroLocus (a : Set S)) (zeroLocus (b : Set S))
      (isClosed_zeroLocus _) (isClosed_zeroLocus _) hsub
    rcases hcases with hKa | hKb
    · left
      intro s hs
      exact mem_idealKernel_iff.mpr fun p hp ↦ (mem_zeroLocus_iff.mp (hKa hp)) hs
    · right
      intro s hs
      exact mem_idealKernel_iff.mpr fun p hp ↦ (mem_zeroLocus_iff.mp (hKb hp)) hs

/-- Algebraic characterization of when a closed subset $K \subseteq \mathrm{Prim}(S)$
is the closure of a single primitive ideal: this holds if and only if $\mathcal{D}_K$ is primitive
(Repaired Lemma `\label{lemprime}`). -/
theorem exists_closure_singleton_eq_iff_isPrimitive_idealKernel {K : Set (Prim S)}
    (hK_closed : IsClosed K) :
    (∃ p : Prim S, K = closure ({p} : Set (Prim S))) ↔ IsPrimitiveIdeal (idealKernel K) := by
  constructor
  · rintro ⟨p, rfl⟩
    have hEq : idealKernel (closure ({p} : Set (Prim S))) = p.asIdeal := by
      ext s
      simp only [mem_idealKernel_iff, closure_singleton_eq, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h p le_rfl, fun hs q hq ↦ hq hs⟩
    rw [hEq]
    exact p.isPrimitive
  · intro hprim
    refine ⟨⟨idealKernel K, hprim⟩, ?_⟩
    calc K = zeroLocus (idealKernel K : Set S) :=
        (zeroLocus_idealKernel_eq_of_isClosed hK_closed).symm
      _ = closure ({⟨idealKernel K, hprim⟩} : Set (Prim S)) := by
        ext q
        simp only [mem_zeroLocus_iff, closure_singleton_eq, Set.mem_ofPred_eq, Prim.le_iff]
        rfl

/-- Algebraic sufficient criterion for $\mathrm{Prim}(S)$ to be quasi-sober: if $S$ has a least
nonempty two-sided ideal (for instance, a zero element) and every prime ideal of $S$ is primitive,
then $\mathrm{Prim}(S)$ is quasi-sober. -/
theorem quasiSober_of_prime_imp_primitive
    (hker : ∃ z : S, ∀ p : Prim S, z ∈ p.asIdeal)
    (hprime_prim : ∀ q : Semigroup.TwoSidedIdeal S, IsPrimeIdeal q → IsPrimitiveIdeal q) :
    QuasiSober (Prim S) := by
  constructor
  intro K hK_irr hK_closed
  obtain ⟨hne_univ, hprod⟩ := idealKernel_proper_and_prime_of_isIrreducible hK_irr
  obtain ⟨z, hz⟩ := hker
  have hne : (idealKernel K : Set S).Nonempty :=
    ⟨z, mem_idealKernel_iff.mpr fun p _ ↦ hz p⟩
  have hprime : IsPrimeIdeal (idealKernel K) :=
    isPrimeIdeal_iff.mpr ⟨hne, hne_univ, hprod⟩
  have hprim : IsPrimitiveIdeal (idealKernel K) := hprime_prim (idealKernel K) hprime
  refine ⟨⟨idealKernel K, hprim⟩, ?_⟩
  rw [isGenericPoint_def]
  symm
  calc K = zeroLocus (idealKernel K : Set S) :=
      (zeroLocus_idealKernel_eq_of_isClosed hK_closed).symm
    _ = closure ({⟨idealKernel K, hprim⟩} : Set (Prim S)) := by
      ext q
      simp only [mem_zeroLocus_iff, closure_singleton_eq, Set.mem_ofPred_eq, Prim.le_iff]
      rfl

/-- For any commutative semigroup with zero, $\mathrm{Prim}(S)$ is quasi-sober. -/
theorem quasiSober_of_commSemigroup_withZero {T : Type u} [CommSemigroup T] [Zero T]
    (hzero_mul : ∀ t : T, (0 : T) * t = 0) :
    QuasiSober (Prim T) := by
  refine quasiSober_of_prime_imp_primitive ⟨0, fun p ↦ ?_⟩
    (fun _ hq ↦ isPrimitiveIdeal_iff_isPrimeIdeal_of_commSemigroup.mpr hq)
  obtain ⟨a, ha⟩ := p.nonempty
  simpa only [hzero_mul] using p.asIdeal.mul_left_mem 0 ha

/-- Repaired Lemma `\label{lemprime}`: when $\mathrm{Prim}(S)$ is quasi-sober, the irreducible
closed subsets of $\mathrm{Prim}(S)$ are precisely the singleton closures
$\mathcal{C}(\mathfrak{p})$ for $\mathfrak{p} \in \mathrm{Prim}(S)$. -/
theorem isIrreducible_and_isClosed_iff_exists_closure_singleton [QuasiSober (Prim S)]
    {K : Set (Prim S)} :
    (IsIrreducible K ∧ IsClosed K) ↔ ∃ p : Prim S, K = closure ({p} : Set (Prim S)) := by
  constructor
  · rintro ⟨hK_irr, hK_closed⟩
    obtain ⟨p, hp⟩ := QuasiSober.sober hK_irr hK_closed
    exact ⟨p, hp.def.symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨isIrreducible_closure_singleton p, isClosed_closure⟩

/-- Unconditional uniqueness of generic points in $\mathrm{Prim}(S)$ (from $T_0$-separation). -/
theorem isGenericPoint_unique {K : Set (Prim S)} {p q : Prim S}
    (hp : IsGenericPoint p K) (hq : IsGenericPoint q K) : p = q :=
  hp.eq hq

/-- Repaired Proposition (lines 214–216): when $\mathrm{Prim}(S)$ is quasi-sober, every
irreducible closed subset of $\mathrm{Prim}(S)$ has a unique generic point. -/
theorem existsUnique_isGenericPoint [QuasiSober (Prim S)] {K : Set (Prim S)}
    (hK_irr : IsIrreducible K) (hK_closed : IsClosed K) :
    ∃! p : Prim S, IsGenericPoint p K := by
  obtain ⟨p, hp⟩ := QuasiSober.sober hK_irr hK_closed
  exact ⟨p, hp, fun q hq ↦ hq.eq hp⟩

/-- Repaired Proposition `\label{thmirre}`: when $\mathrm{Prim}(S)$ is quasi-sober, the
irreducible components of $\mathrm{Prim}(S)$ are precisely the closed sets
$\mathcal{C}(\mathfrak{p})$ for minimal primitive ideals $\mathfrak{p}$ of $S$. -/
theorem mem_irreducibleComponents_iff [QuasiSober (Prim S)] {K : Set (Prim S)} :
    K ∈ irreducibleComponents (Prim S) ↔
      ∃ p : Prim S, IsMinimalPrimitive p ∧ K = closure ({p} : Set (Prim S)) := by
  rw [irreducibleComponents_eq_maximals_closed]
  simp only [Set.mem_ofPred_eq, Maximal]
  constructor
  · rintro ⟨⟨hK_closed, hK_irr⟩, hmax⟩
    obtain ⟨p, rfl⟩ :=
      isIrreducible_and_isClosed_iff_exists_closure_singleton.mp ⟨hK_irr, hK_closed⟩
    refine ⟨p, isMinimalPrimitive_iff.mpr fun q hqp ↦ ?_, rfl⟩
    have hsub : closure ({p} : Set (Prim S)) ⊆ closure ({q} : Set (Prim S)) := by
      intro r hr
      rw [closure_singleton_eq] at hr ⊢
      exact hqp.trans hr
    have hrev := hmax ⟨isClosed_closure, isIrreducible_closure_singleton q⟩ hsub
    have hq_mem : q ∈ closure ({p} : Set (Prim S)) := hrev (subset_closure rfl)
    rwa [closure_singleton_eq] at hq_mem
  · rintro ⟨p, hmin, rfl⟩
    refine ⟨⟨isClosed_closure, isIrreducible_closure_singleton p⟩,
      fun L ⟨hL_closed, hL_irr⟩ hsub ↦ ?_⟩
    obtain ⟨q, rfl⟩ :=
      isIrreducible_and_isClosed_iff_exists_closure_singleton.mp ⟨hL_irr, hL_closed⟩
    have hp_mem : p ∈ closure ({q} : Set (Prim S)) := hsub (subset_closure rfl)
    rw [closure_singleton_eq] at hp_mem
    have hpq : p ≤ q := (isMinimalPrimitive_iff.mp hmin) q hp_mem
    intro r hr
    rw [closure_singleton_eq] at hr ⊢
    exact hpq.trans hr

/-! ### 4. Noetherian Semigroups and Finiteness of Minimal Primitive Ideals -/

/-- If a semigroup $S$ is Noetherian, then its structure space $\mathrm{Prim}(S)$ is a
Noetherian topological space (Proposition `\label{fwn}`). -/
theorem noetherianSpace_of_noetherian (hS : IsNoetherianSemigroup S) :
    NoetherianSpace (Prim S) := by
  refine ((noetherianSpace_tfae (α := Prim S)).out 1 2).mpr ?_
  refine RelEmbedding.wellFounded_iff_isEmpty.mpr ⟨fun f ↦ ?_⟩
  let g : ℕ →o Semigroup.TwoSidedIdeal S :=
    ⟨fun n ↦ idealKernel (f n : Set (Prim S)), fun m n hmn ↦ by
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · exact le_rfl
      · exact idealKernel_anti (le_of_lt (f.map_rel_iff.mpr hlt))⟩
  obtain ⟨N, hN⟩ := (isNoetherianSemigroup_iff_monotone_stabilizes.mp hS) g
  have hEq : f (N + 1) = f N := by
    apply Closeds.ext
    rw [← zeroLocus_idealKernel_eq_of_isClosed (f N).isClosed,
      ← zeroLocus_idealKernel_eq_of_isClosed (f (N + 1)).isClosed]
    have hker : idealKernel (f (N + 1) : Set (Prim S)) = idealKernel (f N : Set (Prim S)) :=
      hN (N + 1) (Nat.le_succ N)
    rw [hker]
  have hlt : f (N + 1) < f N := f.map_rel_iff.mpr (Nat.lt_succ_self N)
  exact lt_irrefl (f N) (hEq ▸ hlt)

/-- Every Noetherian semigroup has only finitely many irreducible components in $\mathrm{Prim}(S)$
(unconditional part of Corollary, lines 244–253). -/
theorem finite_irreducibleComponents_of_noetherian (hS : IsNoetherianSemigroup S) :
    (irreducibleComponents (Prim S)).Finite := by
  have : NoetherianSpace (Prim S) := noetherianSpace_of_noetherian hS
  exact NoetherianSpace.finite_irreducibleComponents

/-- Repaired Corollary (lines 244–246): if $S$ is a Noetherian semigroup whose structure space
$\mathrm{Prim}(S)$ is quasi-sober, then the set of minimal primitive ideals of $S$ is finite. -/
theorem finite_minimalPrimitive_of_noetherian_quasiSober
    (hS : IsNoetherianSemigroup S) [QuasiSober (Prim S)] :
    {p : Prim S | IsMinimalPrimitive p}.Finite := by
  have hfin : (irreducibleComponents (Prim S)).Finite :=
    finite_irreducibleComponents_of_noetherian hS
  let φ : Prim S → Set (Prim S) := fun p ↦ closure ({p} : Set (Prim S))
  have hinj : Function.Injective φ := fun p q hpq ↦ by
    have hgp : IsGenericPoint q (closure ({p} : Set (Prim S))) := by
      rw [isGenericPoint_def]
      exact hpq.symm
    exact (isGenericPoint_closure (x := p)).eq hgp
  have hsub : φ '' {p : Prim S | IsMinimalPrimitive p} ⊆ irreducibleComponents (Prim S) := by
    rintro _ ⟨p, hp, rfl⟩
    exact mem_irreducibleComponents_iff.mpr ⟨p, hp, rfl⟩
  exact (hfin.subset hsub).of_finite_image hinj.injOn

end Prim

end Irreducibility

/-! ### 5. Continuity of Pullback Along Surjective Homomorphisms -/

section Functoriality

variable {S : Type u} {T : Type v} [Semigroup S] [Semigroup T]

/-- The pullback map $\varphi_* : \mathrm{Prim}(T) \to \mathrm{Prim}(S)$,
$\mathfrak{p} \mapsto \varphi^{-1}(\mathfrak{p})$, defined for any *surjective* semigroup
homomorphism $\varphi : S \to T$ (Repaired Proposition `\label{conmap}`). -/
def Prim.comap (φ : S →ₙ* T) (hφ : Function.Surjective φ) : Prim T → Prim S :=
  fun p ↦ ⟨Semigroup.TwoSidedIdeal.ofSet (φ ⁻¹' (p.asIdeal : Set T))
      (p.asIdeal.isTwoSidedIdeal.preimage φ),
    p.isPrimitive.preimage_of_surjective φ hφ⟩

@[simp]
theorem Prim.comap_asIdeal (φ : S →ₙ* T) (hφ : Function.Surjective φ) (p : Prim T) :
    ((Prim.comap φ hφ p).asIdeal : Set S) = φ ⁻¹' (p.asIdeal : Set T) := by rfl

/-- Repaired Proposition `\label{conmap}`: for any surjective semigroup homomorphism
$\varphi : S \to T$, the induced map $\varphi_* : \mathrm{Prim}(T) \to \mathrm{Prim}(S)$
is continuous for the Jacobson topologies. -/
theorem Prim.continuous_comap (φ : S →ₙ* T) (hφ : Function.Surjective φ) :
    Continuous (Prim.comap φ hφ) := by
  rw [continuous_iff_isClosed]
  intro K hK
  have hpre : Prim.comap φ hφ ⁻¹' K =
      zeroLocus (idealGenerated (φ '' (idealKernel K : Set S)) : Set T) := by
    ext q
    have hKeq : Prim.comap φ hφ q ∈ K ↔
        Prim.comap φ hφ q ∈ zeroLocus (idealKernel K : Set S) := by
      rw [Prim.zeroLocus_idealKernel_eq_of_isClosed hK]
    rw [Set.mem_preimage, hKeq, mem_zeroLocus_iff, mem_zeroLocus_iff, Prim.comap_asIdeal]
    constructor
    · intro hsub
      exact idealGenerated_le_iff.mpr (Set.image_subset_iff.mpr hsub)
    · intro hsub
      exact Set.image_subset_iff.mp ((subset_idealGenerated _).trans hsub)
  rw [hpre]
  exact Prim.isClosed_zeroLocus _

end Functoriality

end Papers.arxiv_2209_12507
