module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rameez Raja, "Degenerations and order of
   graphs realized by finite abelian groups", arXiv:2205.08795 (v1),
   https://arxiv.org/abs/2205.08795. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Group-Annihilator Ideals, Group-Annihilator Graphs, and Graph Degenerations

This module develops the algebraic and graph-theoretic foundations for Rameez Raja's study of
degenerations and partial orders on graphs realized by finite abelian groups (`arXiv:2205.08795v1`),
inside `namespace Papers.arxiv_2205_08795`:

1. **Element-annihilator ideals and ideal-annihilators** (`elemAnnihilator`, `IsIdealAnnihilator`):
   for an additive abelian group $G$ and $a \in G$, the ideal
   $[a : G] = \{r \in \mathbb{Z} \mid rG \subseteq \mathbb{Z}a\} \trianglelefteq \mathbb{Z}$, its
   identification with $\mathrm{Ann}_{\mathbb{Z}}(G / \mathbb{Z}a)$, its evaluation at $0$ and $-a$,
   and invariance under additive group isomorphisms (`elemAnnihilator_addEquiv_apply`,
   `isIdealAnnihilator_addEquiv_iff`).
2. **Group-annihilator graphs** (`groupAnnihilatorGraph`): the simple graph $\Gamma(G)$ on vertex
   set $G$ in which distinct elements $a, b \in G$ are adjacent if and only if
   $([a : G][b : G]) G = \{0\}$, together with its scalar-multiplication characterization, a
   constructive `DecidableRel` instance on finite groups, adjacency of $0$ to all nonzero vertices,
   universal connectedness, and functoriality under additive group isomorphisms
   (`toGroupAnnihilatorGraphIso`).
3. **Cyclic and higher-rank $p$-group annihilator structure**: exact evaluation
   $[p^i u : \mathbb{Z}/p^n\mathbb{Z}] = p^i\mathbb{Z}$ and adjacency criterion $n \le i + j$ on
   cyclic $p$-groups $\mathbb{Z}/p^n\mathbb{Z}$, and the higher-rank theorem showing that for
   $\ell \ge 2$ and $n \ge 1$, every element of $(\mathbb{Z}/p^n\mathbb{Z})^\ell$ has annihilator
   $p^n\mathbb{Z}$, $\Gamma((\mathbb{Z}/p^n\mathbb{Z})^\ell) = \top$, and
   $\mathrm{Aut}(\Gamma((\mathbb{Z}/p\mathbb{Z})^\ell))$ acts transitively on
   $(\mathbb{Z}/p\mathbb{Z})^\ell$.
4. **Graph degenerations and subgraph containment** (`GraphEdgeDegeneratesTo`,
   `GraphDegeneratesTo`, `SubgraphLE`): edge-level and graph-level degeneration via graph
   homomorphisms, the characterization of `GraphDegeneratesTo` via emptiness or existence of a
   homomorphism, and the subgraph preorder `SubgraphLE` with its isomorphism-to-subgraph
   equivalence.

## Main declarations

* `elemAnnihilator`, `elemAnnihilator_eq_annihilator_quotient`, `elemAnnihilator_addEquiv_apply`
* `IsIdealAnnihilator`, `isIdealAnnihilator_zero`, `isIdealAnnihilator_addEquiv_iff`
* `groupAnnihilatorGraph`, `groupAnnihilatorGraph_adj_iff_forall_smul`,
  `instDecidableRelGroupAnnihilatorGraphAdj`, `zero_adj_groupAnnihilatorGraph`,
  `connected_groupAnnihilatorGraph`, `toGroupAnnihilatorGraphIso`
* `exists_eq_prime_pow_mul_unit`, `elemAnnihilator_prime_pow_mul_unit`,
  `groupAnnihilatorGraph_prime_pow_adj_of_units`, `elemAnnihilator_pi_eq_span`,
  `groupAnnihilatorGraph_pi_eq_top`, `exists_aut_groupAnnihilatorGraph_pi_apply_eq`
* `GraphEdgeDegeneratesTo`, `GraphDegeneratesTo`,
  `graphDegeneratesTo_iff_eq_bot_or_nonempty_hom`, `SubgraphLE`, `subgraphLE_congr_iso`,
  `subgraphLE_iff_exists_iso_subgraph`, `SubgraphLE.graphDegeneratesTo`

## Source correspondence

* Section 2, $a$-annihilator $[a : G]$, quotient-annihilator identity, and ideal-annihilators
  (`Degenerations.tex`, lines 210–212): `elemAnnihilator`,
  `elemAnnihilator_eq_annihilator_quotient`, `IsIdealAnnihilator`, `isIdealAnnihilator_zero`.
* Section 2, group-annihilator graph $\Gamma(G)$ and universal adjacency of $0$
  (`Degenerations.tex`, lines 213–214, 237): `groupAnnihilatorGraph`,
  `zero_adj_groupAnnihilatorGraph`, `connected_groupAnnihilatorGraph`.
* Section 2, cyclic $p$-group proposition and orbit adjacency (`Degenerations.tex`, lines 231–238):
  `elemAnnihilator_prime_pow_mul_unit`, `groupAnnihilatorGraph_prime_pow_adj_of_units`.
* Section 2, higher-rank $p$-group theorem and transitive automorphism action
  (`Degenerations.tex`, lines 240–243): `elemAnnihilator_pi_eq_span`,
  `groupAnnihilatorGraph_pi_eq_top`, `exists_aut_groupAnnihilatorGraph_pi_apply_eq`.
* Section 3, Definition 6 (`Degenerations.tex`, lines 328–329):
  `GraphEdgeDegeneratesTo`, `GraphDegeneratesTo`,
  `graphDegeneratesTo_iff_eq_bot_or_nonempty_hom`.
* Section 4, subgraph containment partial order (`Degenerations.tex`, line 552): `SubgraphLE`,
  `subgraphLE_iff_exists_iso_subgraph`.
-/

public section

namespace Papers.arxiv_2205_08795

/-! ### 1. Element-annihilator ideals and ideal-annihilators -/

section ElemAnnihilator

/-- For an additive commutative group $G$ and $a \in G$, `elemAnnihilator G a` is the ideal
$[a : G] = \{r \in \mathbb{Z} \mid \forall g \in G,\; r \cdot g \in \mathbb{Z}a\}$ of $\mathbb{Z}$
consisting of all integers multiplying $G$ into the cyclic subgroup generated by $a$. -/
def elemAnnihilator (G : Type*) [AddCommGroup G] (a : G) : Ideal ℤ where
  carrier := { r : ℤ | ∀ g : G, r • g ∈ AddSubgroup.zmultiples a }
  add_mem' {r s} hr hs g := by
    rw [add_smul]
    exact (AddSubgroup.zmultiples a).add_mem (hr g) (hs g)
  zero_mem' g := by
    rw [zero_smul]
    exact (AddSubgroup.zmultiples a).zero_mem
  smul_mem' c {r} hr g := by
    rw [smul_eq_mul, mul_comm, mul_smul]
    exact hr (c • g)

/-- Definitional carrier identity for `elemAnnihilator`. -/
theorem elemAnnihilator_def (G : Type*) [AddCommGroup G] (a : G) :
    (elemAnnihilator G a : Set ℤ) = { r : ℤ | ∀ g : G, r • g ∈ AddSubgroup.zmultiples a } :=
  (rfl)

@[simp, grind =]
theorem mem_elemAnnihilator_iff {G : Type*} [AddCommGroup G] {a : G} {r : ℤ} :
    r ∈ elemAnnihilator G a ↔ ∀ g : G, r • g ∈ AddSubgroup.zmultiples a :=
  Iff.rfl

/-- The $a$-annihilator $[a : G]$ coincides with the $\mathbb{Z}$-module annihilator of the
quotient group $G / \mathbb{Z}a$. -/
theorem elemAnnihilator_eq_annihilator_quotient (G : Type*) [AddCommGroup G] (a : G) :
    elemAnnihilator G a = Module.annihilator ℤ (G ⧸ AddSubgroup.zmultiples a) := by
  ext r
  rw [mem_elemAnnihilator_iff, Module.mem_annihilator]
  refine ⟨fun hr q ↦ ?_, fun hr g ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
    exact hr g
  · rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_zsmul]
    exact hr (QuotientAddGroup.mk g)

/-- Every integer annihilating $G$ lies in $[a : G]$ for any $a \in G$. -/
theorem annihilator_le_elemAnnihilator (G : Type*) [AddCommGroup G] (a : G) :
    Module.annihilator ℤ G ≤ elemAnnihilator G a := by
  intro r hr g
  rw [Module.mem_annihilator] at hr
  rw [hr g]
  exact (AddSubgroup.zmultiples a).zero_mem

/-- The $0$-annihilator $[0 : G]$ is the $\mathbb{Z}$-module annihilator of $G$. -/
@[simp]
theorem elemAnnihilator_zero (G : Type*) [AddCommGroup G] :
    elemAnnihilator G 0 = Module.annihilator ℤ G := by
  ext r
  simp [Module.mem_annihilator]

@[simp]
theorem elemAnnihilator_neg {G : Type*} [AddCommGroup G] (a : G) :
    elemAnnihilator G (-a) = elemAnnihilator G a := by
  ext r
  simp [AddSubgroup.zmultiples_neg]

/-- An additive group isomorphism preserves element-annihilator ideals. -/
@[simp]
theorem elemAnnihilator_addEquiv_apply {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (e : G₁ ≃+ G₂) (a : G₁) :
    elemAnnihilator G₂ (e a) = elemAnnihilator G₁ a := by
  ext r
  simp only [mem_elemAnnihilator_iff]
  refine ⟨fun hr g ↦ ?_, fun hr g ↦ ?_⟩
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hr (e g))
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, e.injective (by simpa [map_zsmul] using hk)⟩
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hr (e.symm g))
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simpa [map_zsmul] using congrArg e hk⟩

private theorem mul_ideal_smul_top_eq_bot_iff {G : Type*} [AddCommGroup G] {I J : Ideal ℤ} :
    (I * J) • (⊤ : Submodule ℤ G) = ⊥ ↔ ∀ r ∈ I, ∀ s ∈ J, ∀ g : G, (r * s) • g = 0 := by
  rw [eq_bot_iff, Submodule.smul_le]
  refine ⟨fun h r hr s hs g ↦ ?_, fun h ↦ ?_⟩
  · have hmem := h (r * s) (Ideal.mul_mem_mul hr hs) g Submodule.mem_top
    rwa [Submodule.mem_bot] at hmem
  · have hle : I * J ≤ Module.annihilator ℤ G :=
      Ideal.mul_le.mpr fun r hr s hs ↦ by
        rw [Module.mem_annihilator]
        exact h r hr s hs
    intro r hr g _
    have hmem := hle hr
    rw [Module.mem_annihilator] at hmem
    rw [Submodule.mem_bot]
    exact hmem g

/-- An element $a \in G$ is an *ideal-annihilator* of $G$ if there exists a nonzero element
$b \in G$ such that $([a : G][b : G]) G = \{0\}$. -/
def IsIdealAnnihilator (G : Type*) [AddCommGroup G] (a : G) : Prop :=
  ∃ b : G, b ≠ 0 ∧ (elemAnnihilator G a * elemAnnihilator G b) • (⊤ : Submodule ℤ G) = ⊥

/-- Definitional characterization of `IsIdealAnnihilator`. -/
theorem isIdealAnnihilator_def (G : Type*) [AddCommGroup G] (a : G) :
    IsIdealAnnihilator G a ↔
      ∃ b : G, b ≠ 0 ∧ (elemAnnihilator G a * elemAnnihilator G b) • (⊤ : Submodule ℤ G) = ⊥ :=
  Iff.rfl

@[simp, grind =]
theorem isIdealAnnihilator_iff {G : Type*} [AddCommGroup G] {a : G} :
    IsIdealAnnihilator G a ↔
      ∃ b : G, b ≠ 0 ∧ (elemAnnihilator G a * elemAnnihilator G b) • (⊤ : Submodule ℤ G) = ⊥ :=
  Iff.rfl

/-- In any nontrivial additive commutative group $G$, the zero element is an ideal-annihilator
since $[0 : G][b : G]G = \mathrm{Ann}_{\mathbb{Z}}(G)[b : G]G = \{0\}$ for any $b \ne 0$. -/
theorem isIdealAnnihilator_zero (G : Type*) [AddCommGroup G] [Nontrivial G] :
    IsIdealAnnihilator G 0 := by
  obtain ⟨b, hb⟩ := exists_ne (0 : G)
  refine ⟨b, hb, mul_ideal_smul_top_eq_bot_iff.mpr fun r hr s _ g ↦ ?_⟩
  rw [elemAnnihilator_zero, Module.mem_annihilator] at hr
  rw [mul_comm, mul_smul, hr g, smul_zero]

/-- Additive group isomorphisms preserve ideal-annihilator elements. -/
theorem isIdealAnnihilator_addEquiv_iff {G₁ G₂ : Type*} [AddCommGroup G₁]
    [AddCommGroup G₂] (e : G₁ ≃+ G₂) (a : G₁) :
    IsIdealAnnihilator G₂ (e a) ↔ IsIdealAnnihilator G₁ a := by
  simp only [isIdealAnnihilator_iff, mul_ideal_smul_top_eq_bot_iff,
    elemAnnihilator_addEquiv_apply]
  refine ⟨fun ⟨b, hb, h⟩ ↦ ⟨e.symm b, ?_, fun r hr s hs g ↦ ?_⟩,
    fun ⟨b, hb, h⟩ ↦ ⟨e b, ?_, fun r hr s hs g ↦ ?_⟩⟩
  · simpa using hb
  · rw [elemAnnihilator_addEquiv_apply] at hs
    exact e.injective (by simpa [map_zsmul] using h r hr s hs (e g))
  · simpa using hb
  · rw [elemAnnihilator_addEquiv_apply] at hs
    simpa [map_zsmul] using congrArg e (h r hr s hs (e.symm g))

end ElemAnnihilator

/-! ### 2. The group-annihilator graph $\Gamma(G)$ -/

section GroupAnnihilatorGraph

/-- The *group-annihilator graph* $\Gamma(G)$ of an additive commutative group $G$ has vertex set
$G$, with two distinct elements $a, b \in G$ adjacent if and only if
$([a : G][b : G]) G = \{0\}$. -/
def groupAnnihilatorGraph (G : Type*) [AddCommGroup G] : SimpleGraph G where
  Adj a b := a ≠ b ∧ (elemAnnihilator G a * elemAnnihilator G b) • (⊤ : Submodule ℤ G) = ⊥
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [mul_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional adjacency characterization of `groupAnnihilatorGraph`. -/
theorem groupAnnihilatorGraph_def (G : Type*) [AddCommGroup G] (a b : G) :
    (groupAnnihilatorGraph G).Adj a b ↔
      a ≠ b ∧ (elemAnnihilator G a * elemAnnihilator G b) • (⊤ : Submodule ℤ G) = ⊥ :=
  Iff.rfl

@[simp, grind =]
theorem groupAnnihilatorGraph_adj {G : Type*} [AddCommGroup G] {a b : G} :
    (groupAnnihilatorGraph G).Adj a b ↔
      a ≠ b ∧ (elemAnnihilator G a * elemAnnihilator G b) • (⊤ : Submodule ℤ G) = ⊥ :=
  Iff.rfl

/-- Elementwise scalar-multiplication criterion for adjacency in $\Gamma(G)$: distinct elements
$a, b \in G$ are adjacent if and only if $(rs) \cdot g = 0$ for all $r \in [a : G]$,
$s \in [b : G]$, and $g \in G$. -/
theorem groupAnnihilatorGraph_adj_iff_forall_smul {G : Type*} [AddCommGroup G] {a b : G} :
    (groupAnnihilatorGraph G).Adj a b ↔
      a ≠ b ∧ ∀ r ∈ elemAnnihilator G a, ∀ s ∈ elemAnnihilator G b, ∀ g : G, (r * s) • g = 0 := by
  rw [groupAnnihilatorGraph_adj, mul_ideal_smul_top_eq_bot_iff]

private theorem mem_zmultiples_iff_exists_range_card {G : Type*} [AddCommGroup G] [Fintype G]
    {a x : G} :
    x ∈ AddSubgroup.zmultiples a ↔ ∃ k ∈ Finset.range (Fintype.card G), (k : ℤ) • a = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨k, _, hk⟩ ↦ AddSubgroup.mem_zmultiples_iff.mpr ⟨k, hk⟩⟩
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
  have hN : (0 : ℤ) < Fintype.card G := Int.natCast_pos.mpr Fintype.card_pos
  have hnn : 0 ≤ m % (Fintype.card G : ℤ) := Int.emod_nonneg m hN.ne'
  have hlt : m % (Fintype.card G : ℤ) < Fintype.card G := Int.emod_lt_of_pos m hN
  refine ⟨(m % (Fintype.card G : ℤ)).toNat, Finset.mem_range.mpr ?_, ?_⟩
  · exact (Int.toNat_lt hnn).mpr hlt
  · rw [Int.toNat_of_nonneg hnn]
    conv_rhs => rw [← Int.emod_add_mul_ediv m (Fintype.card G : ℤ)]
    rw [add_smul, mul_comm, mul_smul, natCast_zsmul, card_nsmul_eq_zero, smul_zero, add_zero]

private theorem emod_card_zsmul_eq {G : Type*} [AddCommGroup G] [Fintype G] (r : ℤ) (g : G) :
    (r % (Fintype.card G : ℤ)) • g = r • g := by
  conv_rhs => rw [← Int.emod_add_mul_ediv r (Fintype.card G : ℤ)]
  rw [add_smul, mul_comm, mul_smul, natCast_zsmul, card_nsmul_eq_zero, smul_zero, add_zero]

/-- Constructive decidability of adjacency in `groupAnnihilatorGraph G` for any finite additive
commutative group $G$ with decidable equality, obtained by reducing integer scalars modulo
`|G|`. -/
instance instDecidableRelGroupAnnihilatorGraphAdj (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] : DecidableRel (groupAnnihilatorGraph G).Adj := fun a b ↦
  let N := Fintype.card G
  decidable_of_iff
    (a ≠ b ∧
      ∀ i ∈ Finset.range N,
        (∀ g : G, ∃ k ∈ Finset.range N, (k : ℤ) • a = (i : ℤ) • g) →
        ∀ j ∈ Finset.range N,
          (∀ g : G, ∃ k ∈ Finset.range N, (k : ℤ) • b = (j : ℤ) • g) →
          ∀ g : G, ((i * j : ℕ) : ℤ) • g = 0)
    (by
      rw [groupAnnihilatorGraph_adj_iff_forall_smul]
      refine and_congr_right fun _ ↦ ⟨fun h r hr s hs g ↦ ?_, fun h i _ hi j _ hj g ↦ ?_⟩
      · have hN : (0 : ℤ) < N := Int.natCast_pos.mpr Fintype.card_pos
        have hr_nn : 0 ≤ r % (N : ℤ) := Int.emod_nonneg r hN.ne'
        have hs_nn : 0 ≤ s % (N : ℤ) := Int.emod_nonneg s hN.ne'
        let i := (r % (N : ℤ)).toNat
        let j := (s % (N : ℤ)).toNat
        have hi_mem : i ∈ Finset.range N :=
          Finset.mem_range.mpr ((Int.toNat_lt hr_nn).mpr (Int.emod_lt_of_pos r hN))
        have hj_mem : j ∈ Finset.range N :=
          Finset.mem_range.mpr ((Int.toNat_lt hs_nn).mpr (Int.emod_lt_of_pos s hN))
        have hi_eq : (i : ℤ) = r % (N : ℤ) := Int.toNat_of_nonneg hr_nn
        have hj_eq : (j : ℤ) = s % (N : ℤ) := Int.toNat_of_nonneg hs_nn
        have hi_ann : ∀ x : G, ∃ k ∈ Finset.range N, (k : ℤ) • a = (i : ℤ) • x := fun x ↦ by
          rw [← mem_zmultiples_iff_exists_range_card, hi_eq, emod_card_zsmul_eq]
          exact hr x
        have hj_ann : ∀ x : G, ∃ k ∈ Finset.range N, (k : ℤ) • b = (j : ℤ) • x := fun x ↦ by
          rw [← mem_zmultiples_iff_exists_range_card, hj_eq, emod_card_zsmul_eq]
          exact hs x
        have hij := h i hi_mem hi_ann j hj_mem hj_ann g
        rw [Nat.cast_mul, mul_smul, hi_eq, hj_eq, emod_card_zsmul_eq,
          emod_card_zsmul_eq, ← mul_smul] at hij
        exact hij
      · have hi' : (i : ℤ) ∈ elemAnnihilator G a := fun x ↦
          mem_zmultiples_iff_exists_range_card.mpr (hi x)
        have hj' : (j : ℤ) ∈ elemAnnihilator G b := fun x ↦
          mem_zmultiples_iff_exists_range_card.mpr (hj x)
        simpa [Nat.cast_mul] using h (i : ℤ) hi' (j : ℤ) hj' g)

/-- The identity element $0 \in G$ is adjacent in $\Gamma(G)$ to every nonzero element of $G$. -/
theorem zero_adj_groupAnnihilatorGraph {G : Type*} [AddCommGroup G] {a : G} (ha : a ≠ 0) :
    (groupAnnihilatorGraph G).Adj 0 a := by
  refine groupAnnihilatorGraph_adj_iff_forall_smul.mpr ⟨ha.symm, fun r hr s _ g ↦ ?_⟩
  rw [elemAnnihilator_zero, Module.mem_annihilator] at hr
  rw [mul_comm, mul_smul, hr g, smul_zero]

/-- Every nonzero element of $G$ is adjacent in $\Gamma(G)$ to $0$. -/
theorem adj_zero_groupAnnihilatorGraph {G : Type*} [AddCommGroup G] {a : G} (ha : a ≠ 0) :
    (groupAnnihilatorGraph G).Adj a 0 :=
  (zero_adj_groupAnnihilatorGraph ha).symm

/-- For every additive commutative group $G$, the group-annihilator graph $\Gamma(G)$ is
connected, since $0$ is adjacent to every nonzero vertex. -/
theorem connected_groupAnnihilatorGraph (G : Type*) [AddCommGroup G] :
    (groupAnnihilatorGraph G).Connected := by
  classical
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun a ↦ ?_⟩
  by_cases ha : a = 0
  · subst ha
    exact SimpleGraph.Reachable.refl 0
  · exact (zero_adj_groupAnnihilatorGraph ha).reachable

/-- An additive group isomorphism induces a graph isomorphism between group-annihilator graphs. -/
def toGroupAnnihilatorGraphIso {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (e : G₁ ≃+ G₂) :
    groupAnnihilatorGraph G₁ ≃g groupAnnihilatorGraph G₂ where
  toEquiv := e.toEquiv
  map_rel_iff' {a b} := by
    change (groupAnnihilatorGraph G₂).Adj (e a) (e b) ↔ (groupAnnihilatorGraph G₁).Adj a b
    rw [groupAnnihilatorGraph_adj_iff_forall_smul, groupAnnihilatorGraph_adj_iff_forall_smul,
      e.injective.ne_iff, elemAnnihilator_addEquiv_apply, elemAnnihilator_addEquiv_apply]
    refine and_congr_right fun _ ↦
      ⟨fun h r hr s hs g ↦ e.injective (by simpa [map_zsmul] using h r hr s hs (e g)),
       fun h r hr s hs g ↦ by simpa [map_zsmul] using congrArg e (h r hr s hs (e.symm g))⟩

@[simp]
theorem toGroupAnnihilatorGraphIso_apply {G₁ G₂ : Type*} [AddCommGroup G₁]
    [AddCommGroup G₂] (e : G₁ ≃+ G₂) (a : G₁) :
    toGroupAnnihilatorGraphIso e a = e a :=
  (rfl)

@[simp]
theorem toGroupAnnihilatorGraphIso_symm {G₁ G₂ : Type*} [AddCommGroup G₁]
    [AddCommGroup G₂] (e : G₁ ≃+ G₂) :
    (toGroupAnnihilatorGraphIso e).symm = toGroupAnnihilatorGraphIso e.symm :=
  (rfl)

@[simp]
theorem toGroupAnnihilatorGraphIso_refl (G : Type*) [AddCommGroup G] :
    toGroupAnnihilatorGraphIso (AddEquiv.refl G) = SimpleGraph.Iso.refl :=
  (rfl)

@[simp]
theorem toGroupAnnihilatorGraphIso_trans {G₁ G₂ G₃ : Type*} [AddCommGroup G₁]
    [AddCommGroup G₂] [AddCommGroup G₃] (e₁ : G₁ ≃+ G₂) (e₂ : G₂ ≃+ G₃) :
    toGroupAnnihilatorGraphIso (e₁.trans e₂) =
      (toGroupAnnihilatorGraphIso e₁).trans (toGroupAnnihilatorGraphIso e₂) :=
  (rfl)

end GroupAnnihilatorGraph

/-! ### 3. Cyclic and higher-rank $p$-group annihilator structure -/

section ZModAnnihilator

/-- Every element of $\mathbb{Z}/p^n\mathbb{Z}$ for a prime $p$ can be written as $p^i u$ for some
$i \le n$ and unit $u \in (\mathbb{Z}/p^n\mathbb{Z})^\times$. -/
theorem exists_eq_prime_pow_mul_unit {p n : ℕ} (hp : p.Prime) (a : ZMod (p ^ n)) :
    ∃ i ≤ n, ∃ u : (ZMod (p ^ n))ˣ,
      a = (p ^ i : ZMod (p ^ n)) * (u : ZMod (p ^ n)) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  by_cases ha : a = 0
  · refine ⟨n, le_rfl, 1, ?_⟩
    rw [ha, Units.val_one, mul_one, ← Nat.cast_pow, ZMod.natCast_self]
  · have hval_ne : a.val ≠ 0 := by
      intro h0
      apply ha
      rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero]
    obtain ⟨i, b, hndvd, hval⟩ := Nat.exists_eq_pow_mul_and_not_dvd hval_ne p hp.ne_one
    have hb_pos : 0 < b := Nat.pos_of_ne_zero fun hb0 ↦ by
      rw [hb0, mul_zero] at hval
      exact hval_ne hval
    have hi_lt : i < n := by
      have hlt : p ^ i < p ^ n :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_right (p ^ i) hb_pos) (hval ▸ ZMod.val_lt a)
      exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
    have hcop : Nat.Coprime b (p ^ n) := (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right n
    refine ⟨i, hi_lt.le, ZMod.unitOfCoprime b hcop, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ← Nat.cast_pow, ← Nat.cast_mul, ← hval, ZMod.natCast_zmod_val]

/-- In the cyclic $p$-group $\mathbb{Z}/p^n\mathbb{Z}$, for any $i \le n$ and unit
$u \in (\mathbb{Z}/p^n\mathbb{Z})^\times$, the $(p^i u)$-annihilator is $p^i\mathbb{Z}$. -/
theorem elemAnnihilator_prime_pow_mul_unit {p n i : ℕ} (hp : p.Prime) (hi : i ≤ n)
    (u : (ZMod (p ^ n))ˣ) :
    elemAnnihilator (ZMod (p ^ n)) ((p ^ i : ZMod (p ^ n)) * (u : ZMod (p ^ n))) =
      Ideal.span {((p ^ i : ℕ) : ℤ)} := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  refine le_antisymm (fun r hr ↦ ?_) ?_
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hr 1)
    rw [zsmul_eq_mul, zsmul_eq_mul, mul_one] at hk
    have hcast :
        (((k * ((u : ZMod (p ^ n)).val : ℤ) * ((p ^ i : ℕ) : ℤ) : ℤ)) : ZMod (p ^ n)) =
          (r : ZMod (p ^ n)) := by
      push_cast
      rw [ZMod.natCast_zmod_val, mul_assoc, mul_comm (u : ZMod (p ^ n))]
      exact hk
    have hdvd_n :
        ((p ^ n : ℕ) : ℤ) ∣ r - k * ((u : ZMod (p ^ n)).val : ℤ) * ((p ^ i : ℕ) : ℤ) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast
    have hdvd_i : ((p ^ i : ℕ) : ℤ) ∣ ((p ^ n : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hi)
    have hdvd_sub :
        ((p ^ i : ℕ) : ℤ) ∣ r - k * ((u : ZMod (p ^ n)).val : ℤ) * ((p ^ i : ℕ) : ℤ) :=
      dvd_trans hdvd_i hdvd_n
    have hdvd_r : ((p ^ i : ℕ) : ℤ) ∣ r := by
      have hadd := dvd_add hdvd_sub (dvd_mul_left ((p ^ i : ℕ) : ℤ)
        (k * ((u : ZMod (p ^ n)).val : ℤ)))
      simpa using hadd
    exact Ideal.mem_span_singleton.mpr hdvd_r
  · rw [Ideal.span_singleton_le_iff_mem]
    intro g
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨((g * ↑u⁻¹ : ZMod (p ^ n)).val : ℤ), ?_⟩
    rw [zsmul_eq_mul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast,
      Nat.cast_pow, mul_assoc g (↑u⁻¹ : ZMod (p ^ n)), ← mul_assoc (↑u⁻¹ : ZMod (p ^ n))]
    have hinv : (↑u⁻¹ : ZMod (p ^ n)) * ((p ^ i : ZMod (p ^ n)) * (u : ZMod (p ^ n))) =
        (p ^ i : ZMod (p ^ n)) := by
      calc
        (↑u⁻¹ : ZMod (p ^ n)) * ((p ^ i : ZMod (p ^ n)) * (u : ZMod (p ^ n)))
          = ((↑u⁻¹ : ZMod (p ^ n)) * (u : ZMod (p ^ n))) * (p ^ i : ZMod (p ^ n)) := by ring
        _ = (p ^ i : ZMod (p ^ n)) := by rw [Units.inv_mul, one_mul]
    rw [mul_assoc (↑u⁻¹ : ZMod (p ^ n)), hinv, mul_comm]

/-- Adjacency characterization for orbit elements $p^i u$ and $p^j v$ in
$\Gamma(\mathbb{Z}/p^n\mathbb{Z})$: they are adjacent if and only if they are distinct and
$n \le i + j$. -/
theorem groupAnnihilatorGraph_prime_pow_adj_of_units {p n i j : ℕ} (hp : p.Prime)
    (hi : i ≤ n) (hj : j ≤ n) (u v : (ZMod (p ^ n))ˣ) :
    (groupAnnihilatorGraph (ZMod (p ^ n))).Adj
      ((p ^ i : ZMod (p ^ n)) * (u : ZMod (p ^ n)))
      ((p ^ j : ZMod (p ^ n)) * (v : ZMod (p ^ n))) ↔
      (p ^ i : ZMod (p ^ n)) * (u : ZMod (p ^ n)) ≠
        (p ^ j : ZMod (p ^ n)) * (v : ZMod (p ^ n)) ∧ n ≤ i + j := by
  rw [groupAnnihilatorGraph_adj, elemAnnihilator_prime_pow_mul_unit hp hi u,
    elemAnnihilator_prime_pow_mul_unit hp hj v, Ideal.span_singleton_mul_span_singleton]
  refine and_congr_right fun _ ↦ ?_
  rw [eq_bot_iff, Submodule.smul_le]
  have hcast : ((p ^ i : ℕ) : ℤ) * ((p ^ j : ℕ) : ℤ) = ((p ^ (i + j) : ℕ) : ℤ) := by
    rw [← Nat.cast_mul, ← pow_add]
  rw [hcast]
  refine ⟨fun h ↦ ?_, fun h r hr g _ ↦ ?_⟩
  · have hmem : ((p ^ (i + j) : ℕ) : ℤ) ∈ Ideal.span {((p ^ (i + j) : ℕ) : ℤ)} :=
      Ideal.mem_span_singleton_self _
    have h0 := h _ hmem 1 Submodule.mem_top
    rw [Submodule.mem_bot, zsmul_eq_mul, mul_one, Int.cast_natCast,
      ZMod.natCast_eq_zero_iff] at h0
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h0
  · obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hr
    have hdvd : p ^ n ∣ p ^ (i + j) := Nat.pow_dvd_pow p h
    have hzero : ((p ^ (i + j) : ℕ) : ZMod (p ^ n)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Submodule.mem_bot, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, hzero, zero_mul,
      zero_mul]

private theorem dvd_or_dvd_zmod_prime_pow {p n : ℕ} (hp : p.Prime) (x y : ZMod (p ^ n)) :
    (∃ c : ZMod (p ^ n), y = c * x) ∨ (∃ c : ZMod (p ^ n), x = c * y) := by
  obtain ⟨i, _, u, rfl⟩ := exists_eq_prime_pow_mul_unit hp x
  obtain ⟨j, _, v, rfl⟩ := exists_eq_prime_pow_mul_unit hp y
  rcases le_total i j with hij | hji
  · refine Or.inl ⟨(p ^ (j - i) : ZMod (p ^ n)) * (v : ZMod (p ^ n)) * ↑u⁻¹, ?_⟩
    have hpow : (p ^ (j - i) : ZMod (p ^ n)) * (p ^ i : ZMod (p ^ n)) = (p ^ j : ZMod (p ^ n)) := by
      rw [← pow_add, Nat.sub_add_cancel hij]
    calc
      (p ^ j : ZMod (p ^ n)) * (v : ZMod (p ^ n))
        = ((p ^ (j - i) : ZMod (p ^ n)) * (p ^ i : ZMod (p ^ n))) *
            ((↑u⁻¹ * (u : ZMod (p ^ n))) * (v : ZMod (p ^ n))) := by
          rw [hpow, Units.inv_mul, one_mul]
      _ = (p ^ (j - i) : ZMod (p ^ n)) * (v : ZMod (p ^ n)) * ↑u⁻¹ *
            ((p ^ i : ZMod (p ^ n)) * (u : ZMod (p ^ n))) := by ring
  · refine Or.inr ⟨(p ^ (i - j) : ZMod (p ^ n)) * (u : ZMod (p ^ n)) * ↑v⁻¹, ?_⟩
    have hpow : (p ^ (i - j) : ZMod (p ^ n)) * (p ^ j : ZMod (p ^ n)) = (p ^ i : ZMod (p ^ n)) := by
      rw [← pow_add, Nat.sub_add_cancel hji]
    calc
      (p ^ i : ZMod (p ^ n)) * (u : ZMod (p ^ n))
        = ((p ^ (i - j) : ZMod (p ^ n)) * (p ^ j : ZMod (p ^ n))) *
            ((↑v⁻¹ * (v : ZMod (p ^ n))) * (u : ZMod (p ^ n))) := by
          rw [hpow, Units.inv_mul, one_mul]
      _ = (p ^ (i - j) : ZMod (p ^ n)) * (u : ZMod (p ^ n)) * ↑v⁻¹ *
            ((p ^ j : ZMod (p ^ n)) * (v : ZMod (p ^ n))) := by ring

/-- For any prime $p$, positive integer $n \ge 1$, and rank $\ell \ge 2$, the element-annihilator
of every element $a \in (\mathbb{Z}/p^n\mathbb{Z})^\ell$ is $p^n\mathbb{Z}$. -/
theorem elemAnnihilator_pi_eq_span {p n l : ℕ} (hp : p.Prime) (hn : 0 < n) (hl : 2 ≤ l)
    (a : Fin l → ZMod (p ^ n)) :
    elemAnnihilator (Fin l → ZMod (p ^ n)) a = Ideal.span {((p ^ n : ℕ) : ℤ)} := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine le_antisymm (fun r hr ↦ ?_) ?_
  · let i₀ : Fin l := ⟨0, by omega⟩
    let i₁ : Fin l := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := fun h ↦ by
      have hval := congrArg Fin.val h
      simp [i₀, i₁] at hval
    obtain ⟨k₀, hk₀⟩ := AddSubgroup.mem_zmultiples_iff.mp (hr (Pi.single i₀ 1))
    obtain ⟨k₁, hk₁⟩ := AddSubgroup.mem_zmultiples_iff.mp (hr (Pi.single i₁ 1))
    have eq00 := congr_fun hk₀ i₀
    have eq01 := congr_fun hk₀ i₁
    have eq11 := congr_fun hk₁ i₁
    have eq10 := congr_fun hk₁ i₀
    simp only [Pi.smul_apply, zsmul_eq_mul, Pi.single_eq_same, mul_one,
      Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h01.symm, mul_zero] at eq00 eq01 eq11 eq10
    have hr_zero : (r : ZMod (p ^ (m + 1))) = 0 := by
      rcases dvd_or_dvd_zmod_prime_pow hp (a i₀) (a i₁) with ⟨c, hc⟩ | ⟨c, hc⟩
      · rw [← eq11, hc, ← mul_assoc, mul_comm (k₁ : ZMod (p ^ (m + 1))) c, mul_assoc, eq10,
          mul_zero]
      · rw [← eq00, hc, ← mul_assoc, mul_comm (k₀ : ZMod (p ^ (m + 1))) c, mul_assoc, eq01,
          mul_zero]
    exact Ideal.mem_span_singleton.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd r _).mp hr_zero)
  · rw [Ideal.span_singleton_le_iff_mem]
    intro g
    have hg : ((p ^ (m + 1) : ℕ) : ℤ) • g = 0 := by
      ext j
      rw [Pi.smul_apply, Pi.zero_apply, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self,
        zero_mul]
    rw [hg]
    exact (AddSubgroup.zmultiples a).zero_mem

/-- For any prime $p$, positive integer $n \ge 1$, and rank $\ell \ge 2$, the group-annihilator
graph $\Gamma((\mathbb{Z}/p^n\mathbb{Z})^\ell)$ is the complete graph $\top$. -/
theorem groupAnnihilatorGraph_pi_eq_top {p n l : ℕ} (hp : p.Prime) (hn : 0 < n) (hl : 2 ≤ l) :
    groupAnnihilatorGraph (Fin l → ZMod (p ^ n)) = ⊤ := by
  ext a b
  rw [groupAnnihilatorGraph_adj_iff_forall_smul, SimpleGraph.top_adj,
    elemAnnihilator_pi_eq_span hp hn hl a, elemAnnihilator_pi_eq_span hp hn hl b]
  refine and_iff_left fun r hr s hs g ↦ ?_
  obtain ⟨k₁, rfl⟩ := Ideal.mem_span_singleton.mp hr
  obtain ⟨k₂, rfl⟩ := Ideal.mem_span_singleton.mp hs
  ext j
  rw [Pi.smul_apply, Pi.zero_apply, zsmul_eq_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, zero_mul, zero_mul]

/-- For any prime $p$ and rank $\ell \ge 2$, the automorphism group of
$\Gamma((\mathbb{Z}/p\mathbb{Z})^\ell)$ acts transitively on $(\mathbb{Z}/p\mathbb{Z})^\ell$. -/
theorem exists_aut_groupAnnihilatorGraph_pi_apply_eq {p l : ℕ} (hp : p.Prime) (hl : 2 ≤ l)
    (x y : Fin l → ZMod p) :
    ∃ σ : groupAnnihilatorGraph (Fin l → ZMod p) ≃g groupAnnihilatorGraph (Fin l → ZMod p),
      σ x = y := by
  have heq : groupAnnihilatorGraph (Fin l → ZMod p) = ⊤ := by
    let e : (Fin l → ZMod (p ^ 1)) ≃+ (Fin l → ZMod p) :=
      AddEquiv.piCongrRight fun _ ↦ (ZMod.ringEquivCongr (pow_one p)).toAddEquiv
    ext a b
    have hadj :
        (groupAnnihilatorGraph (Fin l → ZMod p)).Adj a b ↔
          (groupAnnihilatorGraph (Fin l → ZMod (p ^ 1))).Adj (e.symm a) (e.symm b) :=
      (toGroupAnnihilatorGraphIso e.symm).map_rel_iff.symm
    rw [hadj, groupAnnihilatorGraph_pi_eq_top hp Nat.zero_lt_one hl, SimpleGraph.top_adj,
      SimpleGraph.top_adj, e.symm.injective.ne_iff]
  let τ : (Fin l → ZMod p) ≃ (Fin l → ZMod p) :=
    { toFun := fun z ↦ z + (y - x)
      invFun := fun z ↦ z - (y - x)
      left_inv := fun z ↦ add_sub_cancel_right z (y - x)
      right_inv := fun z ↦ sub_add_cancel z (y - x) }
  refine ⟨{
    toEquiv := τ
    map_rel_iff' := fun {a b} ↦ by
      rw [heq, SimpleGraph.top_adj, SimpleGraph.top_adj, τ.injective.ne_iff] }, ?_⟩
  exact add_sub_cancel x y

end ZModAnnihilator

/-! ### 4. Graph degenerations and subgraph containment -/

section Degenerations

/-- Given simple graphs $G_1$ and $G_2$, an edge $(a, b)$ of $G_1$ *degenerates to* an edge
$(u, v)$ of $G_2$ if $G_1.\mathrm{Adj}\; a\; b$, $G_2.\mathrm{Adj}\; u\; v$, and there exists a
graph homomorphism $\varphi : G_1 \to_g G_2$ with $\varphi(a) = u$ and $\varphi(b) = v$. -/
def GraphEdgeDegeneratesTo {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (a b : V₁) (u v : V₂) : Prop :=
  G₁.Adj a b ∧ G₂.Adj u v ∧ ∃ φ : G₁ →g G₂, φ a = u ∧ φ b = v

/-- Definitional characterization of `GraphEdgeDegeneratesTo`. -/
theorem graphEdgeDegeneratesTo_def {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (a b : V₁) (u v : V₂) :
    GraphEdgeDegeneratesTo G₁ G₂ a b u v ↔
      G₁.Adj a b ∧ G₂.Adj u v ∧ ∃ φ : G₁ →g G₂, φ a = u ∧ φ b = v :=
  Iff.rfl

@[simp, grind =]
theorem graphEdgeDegeneratesTo_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {a b : V₁} {u v : V₂} :
    GraphEdgeDegeneratesTo G₁ G₂ a b u v ↔
      G₁.Adj a b ∧ G₂.Adj u v ∧ ∃ φ : G₁ →g G₂, φ a = u ∧ φ b = v :=
  Iff.rfl

/-- Since a graph homomorphism preserves adjacency, `G₂.Adj u v` is redundant once `G₁.Adj a b`
and `φ : G₁ →g G₂` with `φ a = u`, `φ b = v` are given. -/
theorem graphEdgeDegeneratesTo_iff_adj_and_exists_hom {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {a b : V₁} {u v : V₂} :
    GraphEdgeDegeneratesTo G₁ G₂ a b u v ↔
      G₁.Adj a b ∧ ∃ φ : G₁ →g G₂, φ a = u ∧ φ b = v := by
  constructor
  · rintro ⟨hab, -, hφ⟩
    exact ⟨hab, hφ⟩
  · rintro ⟨hab, φ, rfl, rfl⟩
    exact ⟨hab, φ.map_adj hab, φ, rfl, rfl⟩

/-- Every edge of a simple graph degenerates to itself via the identity homomorphism. -/
theorem GraphEdgeDegeneratesTo.refl {V : Type*} {G : SimpleGraph V} {a b : V} (hab : G.Adj a b) :
    GraphEdgeDegeneratesTo G G a b a b :=
  ⟨hab, hab, SimpleGraph.Hom.id, rfl, rfl⟩

/-- Transitivity of edge degeneration under composition of graph homomorphisms. -/
theorem GraphEdgeDegeneratesTo.trans {V₁ V₂ V₃ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃} {a b : V₁} {u v : V₂} {x y : V₃}
    (h₁ : GraphEdgeDegeneratesTo G₁ G₂ a b u v) (h₂ : GraphEdgeDegeneratesTo G₂ G₃ u v x y) :
    GraphEdgeDegeneratesTo G₁ G₃ a b x y := by
  obtain ⟨hab, _, φ, rfl, rfl⟩ := h₁
  obtain ⟨_, hxy, ψ, rfl, rfl⟩ := h₂
  exact ⟨hab, hxy, ψ.comp φ, rfl, rfl⟩

/-- Simultaneous reversal of endpoints preserves `GraphEdgeDegeneratesTo`. -/
theorem GraphEdgeDegeneratesTo.symm {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {a b : V₁} {u v : V₂} (h : GraphEdgeDegeneratesTo G₁ G₂ a b u v) :
    GraphEdgeDegeneratesTo G₁ G₂ b a v u := by
  obtain ⟨hab, huv, φ, ha, hb⟩ := h
  exact ⟨hab.symm, huv.symm, φ, hb, ha⟩

/-- Equivalence of `GraphEdgeDegeneratesTo` under reversing both endpoint pairs `(a, b)` and
`(u, v)`. -/
theorem graphEdgeDegeneratesTo_comm {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {a b : V₁} {u v : V₂} :
    GraphEdgeDegeneratesTo G₁ G₂ b a v u ↔ GraphEdgeDegeneratesTo G₁ G₂ a b u v :=
  ⟨GraphEdgeDegeneratesTo.symm, GraphEdgeDegeneratesTo.symm⟩

/-- A simple graph $G_1$ *degenerates to* $G_2$ if every edge of $G_1$ degenerates to some edge
of $G_2$. -/
def GraphDegeneratesTo {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : Prop :=
  ∀ a b : V₁, G₁.Adj a b → ∃ u v : V₂, GraphEdgeDegeneratesTo G₁ G₂ a b u v

/-- Definitional characterization of `GraphDegeneratesTo`. -/
theorem graphDegeneratesTo_def {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    GraphDegeneratesTo G₁ G₂ ↔
      ∀ a b : V₁, G₁.Adj a b → ∃ u v : V₂, GraphEdgeDegeneratesTo G₁ G₂ a b u v :=
  Iff.rfl

@[simp, grind =]
theorem graphDegeneratesTo_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} :
    GraphDegeneratesTo G₁ G₂ ↔
      ∀ a b : V₁, G₁.Adj a b → ∃ u v : V₂, GraphEdgeDegeneratesTo G₁ G₂ a b u v :=
  Iff.rfl

/-- Any graph homomorphism $G_1 \to_g G_2$ witnesses that $G_1$ degenerates to $G_2$. -/
theorem GraphDegeneratesTo.of_hom {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ →g G₂) : GraphDegeneratesTo G₁ G₂ :=
  fun a b hab ↦ ⟨φ a, φ b, hab, φ.map_adj hab, φ, rfl, rfl⟩

/-- A simple graph $G_1$ degenerates to $G_2$ if and only if $G_1 = \bot$ (edgeless) or there
exists a graph homomorphism $G_1 \to_g G_2$. -/
theorem graphDegeneratesTo_iff_eq_bot_or_nonempty_hom {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} :
    GraphDegeneratesTo G₁ G₂ ↔ G₁ = ⊥ ∨ Nonempty (G₁ →g G₂) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hbot : G₁ = ⊥
    · exact Or.inl hbot
    · refine Or.inr ?_
      have hex : ∃ a b : V₁, G₁.Adj a b := by
        by_contra hno
        push Not at hno
        apply hbot
        ext a b
        simp [hno a b]
      obtain ⟨a, b, hab⟩ := hex
      obtain ⟨_, _, _, _, φ, -, -⟩ := h a b hab
      exact ⟨φ⟩
  · rcases h with rfl | hφ
    · intro _ _ hab
      exact False.elim hab
    · obtain ⟨φ⟩ := hφ
      exact GraphDegeneratesTo.of_hom φ

/-- The edgeless simple graph `⊥` degenerates to any simple graph. -/
theorem bot_graphDegeneratesTo {V₁ V₂ : Type*} (G₂ : SimpleGraph V₂) :
    GraphDegeneratesTo (⊥ : SimpleGraph V₁) G₂ :=
  fun _ _ hab ↦ False.elim hab

/-- Every simple graph degenerates to itself. -/
@[refl]
theorem GraphDegeneratesTo.refl {V : Type*} (G : SimpleGraph V) : GraphDegeneratesTo G G :=
  GraphDegeneratesTo.of_hom SimpleGraph.Hom.id

/-- Graph degeneration is transitive. -/
theorem GraphDegeneratesTo.trans {V₁ V₂ V₃ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {G₃ : SimpleGraph V₃} (h₁ : GraphDegeneratesTo G₁ G₂) (h₂ : GraphDegeneratesTo G₂ G₃) :
    GraphDegeneratesTo G₁ G₃ := by
  intro a b hab
  obtain ⟨u, v, huv⟩ := h₁ a b hab
  obtain ⟨x, y, hxy⟩ := h₂ u v huv.2.1
  exact ⟨x, y, huv.trans hxy⟩

/-- Graph degeneration is invariant under graph isomorphism in both arguments. -/
theorem graphDegeneratesTo_congr_iso {V₁ V₁' V₂ V₂' : Type*} {G₁ : SimpleGraph V₁}
    {G₁' : SimpleGraph V₁'} {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'}
    (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂') :
    GraphDegeneratesTo G₁ G₂ ↔ GraphDegeneratesTo G₁' G₂' :=
  ⟨fun h ↦ (GraphDegeneratesTo.of_hom e₁.symm.toHom).trans
      (h.trans (GraphDegeneratesTo.of_hom e₂.toHom)),
   fun h ↦ (GraphDegeneratesTo.of_hom e₁.toHom).trans
      (h.trans (GraphDegeneratesTo.of_hom e₂.symm.toHom))⟩

end Degenerations

section SubgraphLE

/-- The subgraph containment preorder `SubgraphLE G₁ G₂` holds when there is an injective vertex
map $f : V_1 \hookrightarrow V_2$ preserving adjacency, i.e., $G_2$ contains a subgraph isomorphic
to $G_1$. -/
def SubgraphLE {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : Prop :=
  ∃ f : V₁ ↪ V₂, ∀ u v : V₁, G₁.Adj u v → G₂.Adj (f u) (f v)

/-- Definitional characterization of `SubgraphLE`. -/
theorem subgraphLE_def {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    SubgraphLE G₁ G₂ ↔ ∃ f : V₁ ↪ V₂, ∀ u v : V₁, G₁.Adj u v → G₂.Adj (f u) (f v) :=
  Iff.rfl

@[simp, grind =]
theorem subgraphLE_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} :
    SubgraphLE G₁ G₂ ↔ ∃ f : V₁ ↪ V₂, ∀ u v : V₁, G₁.Adj u v → G₂.Adj (f u) (f v) :=
  Iff.rfl

/-- Every simple graph is subgraph-contained in itself. -/
@[refl]
theorem SubgraphLE.refl {V : Type*} (G : SimpleGraph V) : SubgraphLE G G :=
  ⟨Function.Embedding.refl V, fun _ _ h ↦ h⟩

/-- Subgraph containment is transitive. -/
theorem SubgraphLE.trans {V₁ V₂ V₃ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {G₃ : SimpleGraph V₃} (h₁ : SubgraphLE G₁ G₂) (h₂ : SubgraphLE G₂ G₃) :
    SubgraphLE G₁ G₃ := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  exact ⟨f.trans g, fun u v huv ↦ hg (f u) (f v) (hf u v huv)⟩

/-- Any graph isomorphism $G_1 \simeq_g G_2$ witnesses `SubgraphLE G₁ G₂`. -/
theorem SubgraphLE.of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : SubgraphLE G₁ G₂ :=
  ⟨e.toEquiv.toEmbedding, fun _ _ h ↦ e.map_adj_iff.mpr h⟩

/-- Subgraph containment is invariant under graph isomorphism in both arguments. -/
theorem subgraphLE_congr_iso {V₁ V₁' V₂ V₂' : Type*} {G₁ : SimpleGraph V₁}
    {G₁' : SimpleGraph V₁'} {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'}
    (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂') :
    SubgraphLE G₁ G₂ ↔ SubgraphLE G₁' G₂' :=
  ⟨fun h ↦ (SubgraphLE.of_iso e₁.symm).trans (h.trans (SubgraphLE.of_iso e₂)),
   fun h ↦ (SubgraphLE.of_iso e₁).trans (h.trans (SubgraphLE.of_iso e₂.symm))⟩

/-- Equivalence of `SubgraphLE` with Mathlib's copy-containment relation `SimpleGraph.IsContained`.
-/
theorem subgraphLE_iff_isContained {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} :
    SubgraphLE G₁ G₂ ↔ SimpleGraph.IsContained G₁ G₂ :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨⟨⟨f, fun {u v} h ↦ hf u v h⟩, f.injective⟩⟩,
   fun ⟨c⟩ ↦ ⟨c.toEmbedding, fun _ _ h ↦ c.toHom.map_adj h⟩⟩

/-- `SubgraphLE G₁ G₂` holds if and only if $G_2$ has a subgraph $H$ whose coercion is isomorphic
to $G_1$. -/
theorem subgraphLE_iff_exists_iso_subgraph {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} :
    SubgraphLE G₁ G₂ ↔ ∃ H : G₂.Subgraph, Nonempty (G₁ ≃g H.coe) :=
  subgraphLE_iff_isContained.trans SimpleGraph.isContained_iff_exists_iso_subgraph

/-- Subgraph containment implies graph degeneration. -/
theorem SubgraphLE.graphDegeneratesTo {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (h : SubgraphLE G₁ G₂) : GraphDegeneratesTo G₁ G₂ := by
  obtain ⟨f, hf⟩ := h
  exact GraphDegeneratesTo.of_hom ⟨f, fun {u v} huv ↦ hf u v huv⟩

end SubgraphLE

end Papers.arxiv_2205_08795
