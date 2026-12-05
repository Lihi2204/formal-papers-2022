module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing Yao, Mingjun Zhang, Sihua Yang,
   Guoxing Wang, "New Techniques Based On Odd-Edge Total Colorings In Topological Cryptosystem",
   arXiv:2205.02477, https://arxiv.org/abs/2205.02477. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Fintype.CardEmbedding
public import Papers.arxiv_2205_02477.Examples
public import Papers.arxiv_2205_02477.UniversalLattices

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Complexity Lower Bounds and Lattice Witnesses

Exact enumerative lower bounds via `Nat.Partition`, `(p.choose b)`, `b!`, `M!`, and `(3q)!`
Topcode-string permutations (`Sections 4.1.2` and `5.2`), together with non-degenerate concrete
witnesses for `UniformWMagicSpecBase`, LARVC & twin LARVC lattices, `vertexCoincideGraph`,
lobsters, `TraditionalLattice`, and `universalTree`.

## Main declarations

* **Combinatorial complexity**: `OrderedLeafPlan`, `card_orderedLeafPlan`, `LARVCPlan`,
  `card_larvcPlan`, `card_topcodeString_perms`.
* **Concrete witnesses**: `exampleUniformBase3`, `example_larvc_and_twin_witness`,
  `path5DiffColoring`, `path5_vertexCoincide_iso_cycle4`,
  `isLobster_subdividedClaw_not_isCaterpillar`, `exampleLatticeBasis`,
  `exampleLatticeBasis_linearIndependent`, `exampleTraditionalLattice`,
  `example_complementComplexGraphicLattice_witness`, `example_universalTree_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2205_02477

open SimpleGraph

section ComplexityAndWitnesses

/-- Ordered leaf-attachment plan on a finite vertex type `V` (`L2054–2056`, `L2290`): chooses
a partition of `m ≥ 1` leaves into `b ≥ 2` positive parts (`Nat.Partition m` with `card = b`,
note `Nat.Partition` parts are automatically `≥ 1`) and an injective assignment of those `b`
parts onto `b` vertices (`Fin b ↪ V`, encoding `b! * choose |V| b` choices when `b ≤ |V|`). -/
abbrev OrderedLeafPlan (V : Type*) (m b : ℕ) : Type _ :=
  {μ : Nat.Partition m // Multiset.card μ.parts = b} × (Fin b ↪ V)

/-- Exact enumeration of `OrderedLeafPlan V m b`:
`|OrderedLeafPlan V m b| = P(m, b) * b! * choose |V| b` (`L2058`, `L2290`). -/
theorem card_orderedLeafPlan {V : Type*} [Fintype V] (m b : ℕ) :
    Fintype.card (OrderedLeafPlan V m b) =
      Fintype.card {μ : Nat.Partition m // Multiset.card μ.parts = b} *
        (b.factorial * (Fintype.card V).choose b) := by
  classical
  rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose]

/-- Full LARVC leaf-addition and permutation plan space (`Eq. (eqa:exponential-level-number-11)`
`L2080` / `L2294`): a permutation of the `M` pieces together with an `OrderedLeafPlan` on each
piece `j : Fin M` satisfying the source partition bounds `2 ≤ bPart j`, `1 ≤ mPart j`, and
`bPart j ≤ p j` (`L2054`, `L2290`). The multiplicative factor `n(⊙_{j=1}^A H_{i_j})` of
`Eq. (eqa:exponential-level-numbers)` (`L2072`, `L2294`) counts distinct isomorphism classes
after choosing a leaf-addition plan. -/
structure LARVCPlan (M : ℕ) (p mPart bPart : Fin M → ℕ) where
  /-- Leaf count on each piece is positive (`m_{i_j} ≥ 1`). -/
  hmPos : ∀ j : Fin M, 1 ≤ mPart j
  /-- Number of attached base vertices per piece is at least `2` (`b_{i_j} ≥ 2`). -/
  hbTwo : ∀ j : Fin M, 2 ≤ bPart j
  /-- Selected vertex count per piece does not exceed the base vertex count `p(T_{i_j})`. -/
  hbLe : ∀ j : Fin M, bPart j ≤ p j
  /-- Permutation of the `M` pieces. -/
  perm : Equiv.Perm (Fin M)
  /-- Ordered leaf-attachment plan on each piece `j : Fin M`. -/
  plan : ∀ j : Fin M, OrderedLeafPlan (Fin (p j)) (mPart j) (bPart j)

/-- Scoped `Fintype` instance for `LARVCPlan M p mPart bPart`. -/
noncomputable scoped instance instFintypeLARVCPlan (M : ℕ) (p mPart bPart : Fin M → ℕ) :
    Fintype (LARVCPlan M p mPart bPart) :=
  let _ : DecidablePred (fun (_ : Unit) ↦
      (∀ j : Fin M, 1 ≤ mPart j) ∧ (∀ j : Fin M, 2 ≤ bPart j) ∧
        (∀ j : Fin M, bPart j ≤ p j)) := Classical.decPred _
  Fintype.ofEquiv
    ({ _h : Unit // (∀ j : Fin M, 1 ≤ mPart j) ∧ (∀ j : Fin M, 2 ≤ bPart j) ∧
        (∀ j : Fin M, bPart j ≤ p j) } ×
      Equiv.Perm (Fin M) × (∀ j : Fin M, OrderedLeafPlan (Fin (p j)) (mPart j) (bPart j)))
    { toFun := fun ⟨⟨_, hm, hb, hl⟩, σ, pl⟩ ↦ ⟨hm, hb, hl, σ, pl⟩
      invFun := fun x ↦ ⟨⟨(), x.hmPos, x.hbTwo, x.hbLe⟩, x.perm, x.plan⟩
      left_inv := fun ⟨⟨(), _, _, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl }

/-- Exact closed-form cardinality of `LARVCPlan M p mPart bPart`, matching `n_string`
(`Eq. (eqa:exponential-level-number-11)` `L2080`, `L2294`) under the partition admissibility
hypotheses `1 ≤ mPart j`, `2 ≤ bPart j`, and `bPart j ≤ p j`. -/
theorem card_larvcPlan (M : ℕ) (p mPart bPart : Fin M → ℕ)
    (hmPos : ∀ j : Fin M, 1 ≤ mPart j) (hbTwo : ∀ j : Fin M, 2 ≤ bPart j)
    (hbLe : ∀ j : Fin M, bPart j ≤ p j) :
    Fintype.card (LARVCPlan M p mPart bPart) =
      M.factorial * ∏ j : Fin M,
        (Fintype.card {μ : Nat.Partition (mPart j) // Multiset.card μ.parts = bPart j} *
          ((bPart j).factorial * (p j).choose (bPart j))) := by
  classical
  let e : LARVCPlan M p mPart bPart ≃
      Equiv.Perm (Fin M) × (∀ j : Fin M, OrderedLeafPlan (Fin (p j)) (mPart j) (bPart j)) :=
    { toFun := fun x ↦ ⟨x.perm, x.plan⟩
      invFun := fun y ↦ ⟨hmPos, hbTwo, hbLe, y.1, y.2⟩
      left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_pi]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simpa only [Fintype.card_fin] using card_orderedLeafPlan (V := Fin (p j)) (mPart j) (bPart j)

/-- Exact count `(3q)!` of number-based string permutations from a `3 × q` Topcode-matrix
(`L2285`). -/
theorem card_topcodeString_perms (q : ℕ) :
    Fintype.card (Equiv.Perm (Fin (3 * q))) = (3 * q).factorial := by
  rw [Fintype.card_perm, Fintype.card_fin]

section ConcreteWitnesses

/-- Positive witness: `starGraph 0` (`K_2`), `pathGraph 3`, and `cycleGraph 4` form a genuine
3-element non-tree `UniformWMagicSpecBase` for `.gracefulDifference` with `k* = 0`. -/
noncomputable def exampleUniformBase3 : UniformWMagicSpecBase.{0} 3 .gracefulDifference 0 where
  toBase :=
    { V := fun i ↦ match i with
        | 0 => Fin 2
        | 1 => Fin 3
        | 2 => Fin 4
      finV := fun i ↦ match i with
        | 0 => inferInstance
        | 1 => inferInstance
        | 2 => inferInstance
      graph := fun i ↦ match i with
        | 0 => starGraph (0 : Fin 2)
        | 1 => pathGraph 3
        | 2 => cycleGraph 4
      conn := fun i ↦ match i with
        | 0 => (isTree_starGraph (0 : Fin 2)).connected
        | 1 => (isTree_pathGraph.mpr (by decide)).connected
        | 2 => connected_cycleGraph_add_one
      bip := fun i ↦ match i with
        | 0 => (isTree_starGraph (0 : Fin 2)).isBipartite
        | 1 => (isTree_pathGraph.mpr (by decide)).isBipartite
        | 2 => exists_isBipartitePartition_iff.mp ⟨cycle4X, cycle4Y, isBipartitePartition_cycle4⟩
      coloring := fun i ↦ match i with
        | 0 => starDiffLabeling 1
        | 1 => path3DiffLabeling
        | 2 => cycle4GracefulDiffLabeling
      magic := fun i ↦ match i with
        | 0 => isUniformCompoundOddEdgeWMagic_of_isOddEdgeWMagicTotalSpec
            (by rw [ncard_edgeSet_starGraph])
            (starDiffLabeling_gracefulDifference 1 le_rfl).1.2.1
        | 1 => isUniformCompoundOddEdgeWMagic_of_isOddEdgeWMagicTotalSpec
            (by rw [ncard_edgeSet_path3]; decide) path3DiffLabeling_gracefulDifference.1.2.1
        | 2 => isUniformCompoundOddEdgeWMagic_of_isOddEdgeWMagicTotalSpec
            (by rw [ncard_edgeSet_cycle4]; decide) cycle4GracefulDiffLabeling_spec.1.2.1
      hasSharedColor := fun i ↦ match i with
        | 0 => ⟨0, rfl⟩
        | 1 => ⟨1, rfl⟩
        | 2 => ⟨0, rfl⟩
      pairwiseNonIso := fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact ⟨fun e ↦ by have := Fintype.card_congr e.toEquiv; simp at this⟩
        · exact ⟨fun e ↦ by have := Fintype.card_congr e.toEquiv; simp at this⟩
        · exact ⟨fun e ↦ by have := Fintype.card_congr e.toEquiv; simp at this⟩
        · exact absurd rfl hij
        · exact ⟨fun e ↦ by have := Fintype.card_congr e.toEquiv; simp at this⟩
        · exact ⟨fun e ↦ by have := Fintype.card_congr e.toEquiv; simp at this⟩
        · exact ⟨fun e ↦ by have := Fintype.card_congr e.toEquiv; simp at this⟩
        · exact absurd rfl hij }
  spec := fun i ↦ match i with
    | 0 => (starDiffLabeling_gracefulDifference 1 le_rfl).1.2.1
    | 1 => path3DiffLabeling_gracefulDifference.1.2.1
    | 2 => cycle4GracefulDiffLabeling_spec.1.2.1

/-- Concrete 3-component witness of `larvc_uniform_exists` and `twin_larvc_lattice_exists` on
`exampleUniformBase3`, certifying `InLARVCLatticeFor` (`M = 3`, `idx = id`, `mLeaf = ![1, 1, 1]`)
as well as `InLARVCLattice`. -/
theorem example_larvc_and_twin_witness :
    let twinBase := twinUniformWMagicBase_of_difference (m := 3) (kStar := 0)
      (Or.inl rfl) exampleUniformBase3
    (∃ (W : Type) (_ : Finite W) (T : SimpleGraph W) (F : TotalColoring T)
        (u₀ : ∀ j, exampleUniformBase3.toBase.V (id j))
        (dec : ∀ j, DecidableEq (exampleUniformBase3.toBase.V (id j))),
      InLARVCLatticeFor exampleUniformBase3.toBase 3 (by decide) id
        (fun j ↦ @singleVertexCount _ (dec j) (u₀ j) ((![1, 1, 1] : Fin 3 → ℕ) j)) T ∧
      InLARVCLattice exampleUniformBase3.toBase T ∧ T.Connected ∧ T.IsBipartite ∧
      IsUniformCompoundOddEdgeWMagic .gracefulDifference 0 false T F) ∧
    (∃ (W : Type) (_ : Finite W) (J : SimpleGraph W) (F : TotalColoring J)
        (u₀ : ∀ j, twinBase.twinBase.V (id j))
        (dec : ∀ j, DecidableEq (twinBase.twinBase.V (id j))),
      InLARVCLatticeFor twinBase.twinBase 3 (by decide) id
        (fun j ↦ @singleVertexCount _ (dec j) (u₀ j) ((![1, 1, 1] : Fin 3 → ℕ) j)) J ∧
      InLARVCLattice twinBase.twinBase J ∧ J.Connected ∧ J.IsBipartite ∧
      IsUniformCompoundOddEdgeWMagic .gracefulDifference 0 true J F) :=
  ⟨larvc_uniform_exists (Or.inl rfl) exampleUniformBase3 ![1, 1, 1] (by decide) id ![1, 1, 1]
      (fun j ↦ by fin_cases j <;> decide),
    twin_larvc_lattice_exists
      (twinUniformWMagicBase_of_difference (m := 3) (kStar := 0) (Or.inl rfl) exampleUniformBase3)
      ![1, 1, 1] (by decide) id ![1, 1, 1] (fun j ↦ by fin_cases j <;> decide)⟩

/-- Concrete vertex-coinciding quotient witness (`rem:333333` & `Fig. vertex-coincide`): a
non-injective set-ordered odd-edge graceful-difference total coloring on `pathGraph 5` (`0~1~2~3~4`)
with `f(0) = f(4) = 0` maps by `vertexCoincideHom` (`P_5 →g P_5 / (0 ~ 4) ≃g cycleGraph 4`) to an
injective set-ordered odd-edge graceful-difference total labeling on `cycleGraph 4`. -/
def path5DiffColoring : TotalColoring (pathGraph 5) :=
  TotalColoring.mk'
    ![0, 3, 2, 7, 0]
    (fun u v _ ↦
      Int.natAbs (((![0, 3, 2, 7, 0] : Fin 5 → ℕ) u : ℤ) - ((![0, 3, 2, 7, 0] : Fin 5 → ℕ) v : ℤ)))
    (fun _ _ _ ↦ by rw [← Int.natAbs_neg, neg_sub])

private lemma path5DiffColoring_noLoop :
    NoLoop (pathGraph 5) (Setoid.ker path5DiffColoring.vertex) := by
  intro u v huv hker
  rw [pathGraph_adj] at huv
  change path5DiffColoring.vertex u = path5DiffColoring.vertex v at hker
  fin_cases u <;> fin_cases v <;> simp_all [path5DiffColoring]

private lemma path5DiffColoring_noColl :
    NoEdgeCollision (pathGraph 5) (Setoid.ker path5DiffColoring.vertex) := by
  have hker04 : ∀ a b : Fin 5, path5DiffColoring.vertex a = path5DiffColoring.vertex b →
      a = b ∨ (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [path5DiffColoring]
  intro u₁ v₁ u₂ v₂ h1 h2 hs
  rw [Sym2.eq_iff] at hs
  rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have ha' := hker04 u₁ u₂ (Quotient.exact ha)
    have hb' := hker04 v₁ v₂ (Quotient.exact hb)
    rw [pathGraph_adj] at h1 h2
    rcases ha' with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hb' with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | rfl | (exfalso; omega)
  · have ha' := hker04 u₁ v₂ (Quotient.exact ha)
    have hb' := hker04 v₁ u₂ (Quotient.exact hb)
    rw [pathGraph_adj] at h1 h2
    rcases ha' with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hb' with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact Sym2.eq_swap | (exfalso; omega)

theorem path5_vertexCoincide_iso_cycle4 :
    ∃ (hNoLoop : NoLoop (pathGraph 5) (Setoid.ker path5DiffColoring.vertex))
      (hNoColl : NoEdgeCollision (pathGraph 5) (Setoid.ker path5DiffColoring.vertex)),
      IsOddEdgeWMagicTotalSpec .gracefulDifference
        (vertexCoincideGraph (pathGraph 5) (Setoid.ker path5DiffColoring.vertex))
        (vertexCoincideTotalColoring (pathGraph 5) (Setoid.ker path5DiffColoring.vertex)
          hNoLoop hNoColl path5DiffColoring (fun _ _ h ↦ h)) 0 ∧
      Function.Injective
        (vertexCoincideTotalColoring (pathGraph 5) (Setoid.ker path5DiffColoring.vertex)
          hNoLoop hNoColl path5DiffColoring (fun _ _ h ↦ h)).vertex ∧
      Nonempty (vertexCoincideGraph (pathGraph 5) (Setoid.ker path5DiffColoring.vertex) ≃g
        cycleGraph 4) := by
  have hNoLoop := path5DiffColoring_noLoop
  have hNoColl := path5DiffColoring_noColl
  have hq5 : (pathGraph 5).edgeSet.ncard = 4 := by
    rw [edgeSet_ncard_eq_card_edgeFinset]
    simpa using (isTree_pathGraph.mpr (by decide : (5 : ℕ) ≠ 0)).card_edgeFinset
  have hSpec5 : IsOddEdgeWMagicTotalSpec .gracefulDifference (pathGraph 5) path5DiffColoring 0 := by
    refine ⟨fun v ↦ by rw [hq5]; fin_cases v <;> decide, ?_, fun u v huv ↦ ?_⟩
    · rw [hq5]
      ext n
      simp only [mem_oddInterval_iff]
      constructor
      · rintro ⟨⟨e, he⟩, rfl⟩
        induction e using Sym2.inductionOn with | _ u v =>
        have hadj : (pathGraph 5).Adj u v := he
        change path5DiffColoring.edgeVal u v hadj ∈ oddInterval 4
        rw [path5DiffColoring, TotalColoring.mk'_edgeVal, mem_oddInterval_iff]
        rw [pathGraph_adj] at hadj
        fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | decide
      · rintro ⟨⟨k, rfl⟩, hlt⟩
        have hk : k < 4 := by omega
        interval_cases k
        · exact ⟨⟨s(1, 2), by simp [pathGraph_adj]⟩, by
            change path5DiffColoring.edgeVal 1 2 (by simp [pathGraph_adj]) = 1
            rw [path5DiffColoring, TotalColoring.mk'_edgeVal]; decide⟩
        · exact ⟨⟨s(0, 1), by simp [pathGraph_adj]⟩, by
            change path5DiffColoring.edgeVal 0 1 (by simp [pathGraph_adj]) = 3
            rw [path5DiffColoring, TotalColoring.mk'_edgeVal]; decide⟩
        · exact ⟨⟨s(2, 3), by simp [pathGraph_adj]⟩, by
            change path5DiffColoring.edgeVal 2 3 (by simp [pathGraph_adj]) = 5
            rw [path5DiffColoring, TotalColoring.mk'_edgeVal]; decide⟩
        · exact ⟨⟨s(3, 4), by simp [pathGraph_adj]⟩, by
            change path5DiffColoring.edgeVal 3 4 (by simp [pathGraph_adj]) = 7
            rw [path5DiffColoring, TotalColoring.mk'_edgeVal]; decide⟩
    · simp only [path5DiffColoring, TotalColoring.mk'_vertex, TotalColoring.mk'_edgeVal,
        wMagicEq_gracefulDifference]
      rw [pathGraph_adj] at huv
      fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide
  let R := Setoid.ker path5DiffColoring.vertex
  let toC4 : Quotient R → Fin 4 := Quotient.lift ![0, 1, 2, 3, 0] fun a b hab ↦ by
    change path5DiffColoring.vertex a = path5DiffColoring.vertex b at hab
    fin_cases a <;> fin_cases b <;> simp_all [path5DiffColoring]
  let ofC4 : Fin 4 → Quotient R := fun i ↦ Quotient.mk R ⟨i.val, by omega⟩
  have h40 : Quotient.mk R (0 : Fin 5) = Quotient.mk R (4 : Fin 5) :=
    Quotient.sound (by decide : path5DiffColoring.vertex 0 = path5DiffColoring.vertex 4)
  refine ⟨hNoLoop, hNoColl,
    isOddEdgeWMagicTotalSpec_vertexCoincide (pathGraph 5) R hNoLoop hNoColl path5DiffColoring
      (fun _ _ h ↦ h) hSpec5,
    injective_vertexCoincideTotalColoring_of_ker (pathGraph 5) path5DiffColoring hNoLoop hNoColl,
    ⟨{ toFun := toC4
       invFun := ofC4
       left_inv := fun q ↦ by
         obtain ⟨v, rfl⟩ := Quotient.exists_rep q
         fin_cases v <;> first | rfl | exact h40
       right_inv := fun i ↦ by fin_cases i <;> rfl
       map_rel_iff' := fun {q₁ q₂} ↦ by
         obtain ⟨a, rfl⟩ := Quotient.exists_rep q₁
         obtain ⟨b, rfl⟩ := Quotient.exists_rep q₂
         constructor
         · intro hc4
           have hne : Quotient.mk R a ≠ Quotient.mk R b := by
             intro h; rw [h] at hc4; exact (cycleGraph 4).loopless.irrefl _ hc4
           refine ⟨hne, ?_⟩
           have hnorm : ∀ x : Fin 5,
               ∃ x' : Fin 4, Quotient.mk R x = Quotient.mk R ⟨x'.val, by omega⟩ := fun x ↦ by
             fin_cases x
             · exact ⟨0, rfl⟩
             · exact ⟨1, rfl⟩
             · exact ⟨2, rfl⟩
             · exact ⟨3, rfl⟩
             · exact ⟨0, h40.symm⟩
           obtain ⟨a', ha'⟩ := hnorm a
           obtain ⟨b', hb'⟩ := hnorm b
           rw [ha', hb'] at hc4 ⊢
           fin_cases a' <;> fin_cases b' <;> dsimp at hc4 ⊢
           · exact absurd hc4 (by decide)
           · exact ⟨0, 1, rfl, rfl, by decide⟩
           · exact absurd hc4 (by decide)
           · exact ⟨4, 3, h40.symm, rfl, by decide⟩
           · exact ⟨1, 0, rfl, rfl, by decide⟩
           · exact absurd hc4 (by decide)
           · exact ⟨1, 2, rfl, rfl, by decide⟩
           · exact absurd hc4 (by decide)
           · exact absurd hc4 (by decide)
           · exact ⟨2, 1, rfl, rfl, by decide⟩
           · exact absurd hc4 (by decide)
           · exact ⟨2, 3, rfl, rfl, by decide⟩
           · exact ⟨3, 4, rfl, h40.symm, by decide⟩
           · exact absurd hc4 (by decide)
           · exact ⟨3, 2, rfl, rfl, by decide⟩
           · exact absurd hc4 (by decide)
         · rintro ⟨_, u, v, hu, hv, hadj⟩
           have hker04 : ∀ x y : Fin 5, path5DiffColoring.vertex x = path5DiffColoring.vertex y →
               toC4 (Quotient.mk R x) = toC4 (Quotient.mk R y) := fun x y hxy ↦
             congrArg toC4 (Quotient.sound hxy)
           change (cycleGraph 4).Adj (toC4 (Quotient.mk R a)) (toC4 (Quotient.mk R b))
           rw [← hker04 u a (Quotient.exact hu), ← hker04 v b (Quotient.exact hv)]
           rw [pathGraph_adj] at hadj
           fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | decide }⟩⟩

/-- Concrete `subdividedClaw` (`Fin 7`, leaves `4, 5, 6` and stems `1, 2, 3`) witness: it is a
lobster (`IsLobster`) that is NOT a caterpillar (`not_isCaterpillar_subdividedClaw`). -/
theorem isLobster_subdividedClaw_not_isCaterpillar :
    IsLobster subdividedClaw ∧ ¬ subdividedClaw.IsCaterpillar := by
  refine ⟨⟨isTree_subdividedClaw, {4, 5, 6}, ?_, ?_⟩, not_isCaterpillar_subdividedClaw⟩
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;>
      exact isLeaf_iff_degree_eq_one.mpr (by decide)
  · let e : (subdividedClaw.induce ({4, 5, 6} : Set (Fin 7))ᶜ) ≃g starGraph (0 : Fin 4) :=
      { toFun := fun ⟨x, hx⟩ ↦ match x with
          | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3
          | 4 => False.elim (hx (by simp))
          | 5 => False.elim (hx (by simp))
          | 6 => False.elim (hx (by simp))
        invFun := fun y ↦ match y with
          | 0 => ⟨0, by simp⟩
          | 1 => ⟨1, by simp⟩
          | 2 => ⟨2, by simp⟩
          | 3 => ⟨3, by simp⟩
        left_inv := fun ⟨x, hx⟩ ↦ by fin_cases x <;> first | rfl | exact absurd (by simp) hx
        right_inv := fun y ↦ by fin_cases y <;> rfl
        map_rel_iff' := fun {a b} ↦ by
          rcases a with ⟨xa, ha⟩; rcases b with ⟨xb, hb⟩
          have ha' : xa = 0 ∨ xa = 1 ∨ xa = 2 ∨ xa = 3 := by
            fin_cases xa <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
              exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) |
              exact absurd (by simp) ha
          have hb' : xb = 0 ∨ xb = 1 ∨ xb = 2 ∨ xb = 3 := by
            fin_cases xb <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
              exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) |
              exact absurd (by simp) hb
          rcases ha' with rfl | rfl | rfl | rfl <;>
            rcases hb' with rfl | rfl | rfl | rfl <;>
            exact of_decide_eq_true rfl }
    exact e.isCaterpillar_iff.mpr (isCaterpillar_starGraph (0 : Fin 4))

/-- Concrete `TraditionalLattice 2 4` witness containing `complexCycle4` and `complexStar4`'s
partner `2 • (1,-1,-1,1)`: demonstrates both realizable vectors in `complementComplexGraphicLattice`
and a non-realizable lattice vector `![1, 3, 3, -3]` violating graphic realizability. -/
def exampleLatticeBasis : Fin 2 → Fin 4 → ℤ :=
  ![![2, 2, 2, -2], ![1, -1, -1, 1]]

theorem exampleLatticeBasis_linearIndependent :
    LinearIndependent ℝ (fun i : Fin 2 ↦ intVecToEuclidean 4 (exampleLatticeBasis i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) hc
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) hc
  simp only [Fin.sum_univ_two, PiLp.zero_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intVecToEuclidean_apply,
    exampleLatticeBasis, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have h0' : c 0 * 2 + c 1 = 0 := by norm_num at h0; linarith
  have h1' : c 0 * 2 - c 1 = 0 := by norm_num at h1; linarith
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  fin_cases i
  · exact hc0
  · exact hc1

/-- Concrete `TraditionalLattice 2 4` generated by `exampleLatticeBasis`. -/
noncomputable def exampleTraditionalLattice : TraditionalLattice 2 4 :=
  TraditionalLattice.ofInt (by decide) exampleLatticeBasis exampleLatticeBasis_linearIndependent

/-- `complexCycle4` lies in `complementComplexGraphicLattice exampleTraditionalLattice`, while
`![1, 3, 3, -3] = b₀ - b₁` is a genuine lattice vector that cannot be realized by any
`ComplexGraph (Fin 4)`. -/
theorem example_complementComplexGraphicLattice_witness :
    complexCycle4 ∈ complementComplexGraphicLattice exampleTraditionalLattice ∧
    (intVecToEuclidean 4 ![1, 3, 3, -3] ∈ exampleTraditionalLattice.toSubmodule) ∧
    (¬ ∃ G : ComplexGraph (Fin 4), G.signedDegree = ![1, 3, 3, -3]) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [exampleTraditionalLattice, mem_complementComplexGraphicLattice_ofInt_iff]
    refine ⟨![1, 0], funext fun j ↦ ?_⟩
    rw [complexCycle4_signedDegree]
    fin_cases j <;> decide
  · have hsub : intVecToEuclidean 4 ![1, 3, 3, -3] =
        exampleTraditionalLattice.generators 0 - exampleTraditionalLattice.generators 1 := by
      ext j
      simp only [exampleTraditionalLattice, TraditionalLattice.ofInt_generators,
        intVecToEuclidean_apply, PiLp.sub_apply, exampleLatticeBasis]
      fin_cases j <;> norm_num
    rw [hsub, TraditionalLattice.toSubmodule_def]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩)
  · rintro ⟨G, hG⟩
    classical
    have hdeg : ∀ i : Fin 4, G.graph.degree i = (G.signedDegree i).natAbs := fun i ↦ by
      rcases (G.union_univ ▸ Set.mem_univ i : i ∈ G.realSet ∪ G.imagSet) with hi | hi
      · rw [G.signedDegree_eq_degree_of_mem_real hi, Int.natAbs_natCast]
      · rw [G.signedDegree_eq_neg_degree_of_mem_imag hi, Int.natAbs_neg, Int.natAbs_natCast]
    have hd0 : G.graph.degree 0 = 1 := by rw [hdeg 0, hG]; decide
    have hd1 : G.graph.degree 1 = 3 := by rw [hdeg 1, hG]; decide
    have hd2 : G.graph.degree 2 = 3 := by rw [hdeg 2, hG]; decide
    have h1all : ∀ w : Fin 4, w ≠ 1 → G.graph.Adj 1 w := fun w hw ↦ by
      have hcard : (G.graph.neighborFinset 1).card = 3 := by
        rw [card_neighborFinset_eq_degree, hd1]
      have hsub : G.graph.neighborFinset 1 ⊆ Finset.univ.erase 1 := fun x hx ↦
        Finset.mem_erase.mpr ⟨((mem_neighborFinset _ _ _).mp hx).ne.symm, Finset.mem_univ _⟩
      have heq : G.graph.neighborFinset 1 = Finset.univ.erase 1 :=
        Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
      exact (mem_neighborFinset _ _ _).mp (heq ▸ Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩)
    have h2all : ∀ w : Fin 4, w ≠ 2 → G.graph.Adj 2 w := fun w hw ↦ by
      have hcard : (G.graph.neighborFinset 2).card = 3 := by
        rw [card_neighborFinset_eq_degree, hd2]
      have hsub : G.graph.neighborFinset 2 ⊆ Finset.univ.erase 2 := fun x hx ↦
        Finset.mem_erase.mpr ⟨((mem_neighborFinset _ _ _).mp hx).ne.symm, Finset.mem_univ _⟩
      have heq : G.graph.neighborFinset 2 = Finset.univ.erase 2 :=
        Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
      exact (mem_neighborFinset _ _ _).mp (heq ▸ Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩)
    have h01 : (1 : Fin 4) ∈ G.graph.neighborFinset 0 :=
      (mem_neighborFinset _ _ _).mpr (h1all 0 (by decide)).symm
    have h02 : (2 : Fin 4) ∈ G.graph.neighborFinset 0 :=
      (mem_neighborFinset _ _ _).mpr (h2all 0 (by decide)).symm
    have h2le : 2 ≤ (G.graph.neighborFinset 0).card := by
      have := Finset.card_le_card (show ({1, 2} : Finset (Fin 4)) ⊆ G.graph.neighborFinset 0 by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)
      simpa using this
    rw [card_neighborFinset_eq_degree, hd0] at h2le
    omega

/-- Concrete `universalTree` witness (`Section 6`): attaching `![1, 0]` and `![0, 2]` leaves to
`pathGraph 2` yields universal tree `caterpillarGraph ![1, 2]` (up to isomorphism) with induced
total colorings for every `kind : WMagicKind`. -/
theorem example_universalTree_witness (kind : WMagicKind) :
    let m : Fin 2 → Fin 2 → ℕ := ![ ![1, 0], ![0, 2] ]
    ∃ (f : TotalColoring (universalTree (pathGraph 2) m)) (c : ℕ),
      IsOddEdgeWMagicTotalColoring kind (universalTree (pathGraph 2) m) f c ∧
      ∀ k : Fin 2,
        let f_k := f.pullback (attachPendantsEmbUniversal (pathGraph 2) m k)
        Set.range f_k.vertex ⊆ Set.range f.vertex ∧
        Set.range f_k.edge ⊆ Set.range f.edge := by
  let m : Fin 2 → Fin 2 → ℕ := ![ ![1, 0], ![0, 2] ]
  have hq : 1 ≤ (universalTree (pathGraph 2) m).edgeSet.ncard := by
    rw [ncard_edgeSet_universalTree, edgeSet_ncard_eq_card_edgeFinset]
    have h2 : (pathGraph 2).edgeFinset.card = 1 := by
      simpa using (isTree_pathGraph.mpr (by decide : (2 : ℕ) ≠ 0)).card_edgeFinset
    omega
  obtain ⟨f, c, hf, hind⟩ :=
    universalTree_induced_coloring (isTree_pathGraph.mpr (by decide : (2 : ℕ) ≠ 0)) m hq kind
  exact ⟨f, c, hf, fun k ↦ ⟨(hind k).1, (hind k).2.1⟩⟩

end ConcreteWitnesses

end ComplexityAndWitnesses

end Papers.arxiv_2205_02477
