module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rameez Raja, Samir Ahmad Wagay,
   "Realization of zero-divisor graphs of finite commutative rings as threshold graphs",
   arXiv:2203.14217v2, https://arxiv.org/abs/2203.14217. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.AlternatingThreshold
public import PaperLib.Combinatorics.SimpleGraph.BeckZeroDivisor
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import PaperLib.NumberTheory.PseudoCographsPolar.ZeroDivisorGraph
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Preliminaries: Beck Zero-Divisor Graphs, Equitable Partitions, Joins, and Divisor Graphs

Formalization of Sections 1 and 2.1 of Rameez Raja and Samir Ahmad Wagay,
*Realization of zero-divisor graphs of finite commutative rings as threshold graphs*
(`arXiv:2203.14217v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Beck's zero-divisor graph: universal `0`, connectivity, `1 ≤ eccent ≤ 2`, `radius = 1`,
   `diam ≤ 2`, star structure under `NoZeroDivisors`, and finite-field threshold star `K_{1,q-1}`.
2. Equitable partition matrix Eq. `(1)`, Figure 1 threshold graph `0^4 1^3 0^2 1`, its 4-part
   equitable quotient matrix Eq. `(2)`, characteristic polynomial, and root multiplicities.
3. Generalized joins (`SimpleGraph.subst`, Def. 1) and divisor quotient graphs `Υ_n`.
-/

public section

namespace Papers.arxiv_2203_14217

open scoped Matrix Polynomial

/-! ### 1. Beck's Zero-Divisor Graph and Section 1 Properties -/

/-- In `SimpleGraph.beckZeroDivisorGraph R`, `0 : R` is a universal vertex. -/
theorem zero_isUniversal_beckZDG (R : Type*) [CommMonoidWithZero R] :
    (SimpleGraph.beckZeroDivisorGraph R).IsUniversal (0 : R) :=
  SimpleGraph.isUniversal_zero_beckZeroDivisorGraph R

/-- `SimpleGraph.beckZeroDivisorGraph R` is always connected. -/
theorem beckZDG_connected (R : Type*) [CommMonoidWithZero R] :
    (SimpleGraph.beckZeroDivisorGraph R).Connected :=
  SimpleGraph.beckZeroDivisorGraph_connected R

/-- In `SimpleGraph.beckZeroDivisorGraph R`, the eccentricity of `0` is at most `1`. -/
theorem beckZDG_eccent_le_one (R : Type*) [CommMonoidWithZero R] :
    (SimpleGraph.beckZeroDivisorGraph R).eccent (0 : R) ≤ 1 :=
  (SimpleGraph.eccent_le_one_iff (0 : R)).mpr (zero_isUniversal_beckZDG R)

/-- In `SimpleGraph.beckZeroDivisorGraph R` for nontrivial `R`, `0` has eccentricity `1`. -/
theorem beckZDG_eccent_zero (R : Type*) [CommMonoidWithZero R] [Nontrivial R] :
    (SimpleGraph.beckZeroDivisorGraph R).eccent (0 : R) = 1 :=
  SimpleGraph.beckZeroDivisorGraph_eccent_zero R

/-- In `SimpleGraph.beckZeroDivisorGraph R` for nontrivial `R`, the graph radius equals `1`. -/
theorem beckZDG_radius_eq_one (R : Type*) [CommMonoidWithZero R] [Nontrivial R] :
    (SimpleGraph.beckZeroDivisorGraph R).radius = 1 :=
  SimpleGraph.beckZeroDivisorGraph_radius_eq_one R

/-- Any two vertices in `SimpleGraph.beckZeroDivisorGraph R` have extended distance at most `2`. -/
theorem beckZDG_edist_le_two (R : Type*) [CommMonoidWithZero R] (x y : R) :
    (SimpleGraph.beckZeroDivisorGraph R).edist x y ≤ 2 :=
  SimpleGraph.beckZeroDivisorGraph_edist_le_two R x y

/-- Any two vertices in `SimpleGraph.beckZeroDivisorGraph R` have integer distance at most `2`. -/
theorem beckZDG_dist_le_two (R : Type*) [CommMonoidWithZero R] (x y : R) :
    (SimpleGraph.beckZeroDivisorGraph R).dist x y ≤ 2 :=
  SimpleGraph.beckZeroDivisorGraph_dist_le_two R x y

/-- Distinct vertices in `SimpleGraph.beckZeroDivisorGraph R` have distance at least `1`. -/
theorem beckZDG_one_le_dist_of_ne {R : Type*} [CommMonoidWithZero R] {x y : R} (hxy : x ≠ y) :
    1 ≤ (SimpleGraph.beckZeroDivisorGraph R).dist x y :=
  (beckZDG_connected R).pos_dist_of_ne hxy

/-- For nontrivial `R`, every vertex of `beckZeroDivisorGraph R` has eccentricity `≥ 1`. -/
theorem beckZDG_one_le_eccent (R : Type*) [CommMonoidWithZero R] [Nontrivial R] (x : R) :
    1 ≤ (SimpleGraph.beckZeroDivisorGraph R).eccent x := by
  obtain ⟨y, hy⟩ := exists_ne x
  have hed : 1 ≤ (SimpleGraph.beckZeroDivisorGraph R).edist x y := by
    rw [← SimpleGraph.natCast_dist_beckZeroDivisorGraph]
    exact_mod_cast beckZDG_one_le_dist_of_ne hy.symm
  exact hed.trans SimpleGraph.edist_le_eccent

/-- In `SimpleGraph.beckZeroDivisorGraph R`, every vertex has eccentricity at most `2`. -/
theorem beckZDG_eccent_le_two (R : Type*) [CommMonoidWithZero R] (x : R) :
    (SimpleGraph.beckZeroDivisorGraph R).eccent x ≤ 2 :=
  SimpleGraph.eccent_le_ediam.trans (SimpleGraph.beckZeroDivisorGraph_ediam_le_two R)

/-- `SimpleGraph.beckZeroDivisorGraph R` has extended diameter at most `2`. -/
theorem beckZDG_ediam_le_two (R : Type*) [CommMonoidWithZero R] :
    (SimpleGraph.beckZeroDivisorGraph R).ediam ≤ 2 :=
  SimpleGraph.beckZeroDivisorGraph_ediam_le_two R

/-- `SimpleGraph.beckZeroDivisorGraph R` has integer diameter at most `2`. -/
theorem beckZDG_diam_le_two (R : Type*) [CommMonoidWithZero R] :
    (SimpleGraph.beckZeroDivisorGraph R).diam ≤ 2 :=
  SimpleGraph.beckZeroDivisorGraph_diam_le_two R

/-- Under `NoZeroDivisors`, `SimpleGraph.beckZeroDivisorGraph R = SimpleGraph.starGraph 0`. -/
theorem beckZDG_eq_starGraph_of_noZeroDivisors (R : Type*)
    [CommMonoidWithZero R] [NoZeroDivisors R] :
    SimpleGraph.beckZeroDivisorGraph R = SimpleGraph.starGraph (0 : R) :=
  SimpleGraph.beckZeroDivisorGraph_eq_starGraph R

/-- For a field `F`, `beckZeroDivisorGraph F ≃g completeBipartiteGraph Unit {x : F // x ≠ 0}`. -/
noncomputable def beckZDG_iso_completeBipartite_of_field (F : Type*) [Field F] :
    SimpleGraph.beckZeroDivisorGraph F ≃g completeBipartiteGraph Unit {x : F // x ≠ 0} := by
  classical
  let toFun (x : F) : Unit ⊕ {y : F // y ≠ 0} :=
    if hx : x = 0 then Sum.inl () else Sum.inr ⟨x, hx⟩
  let invFun : Unit ⊕ {y : F // y ≠ 0} → F | Sum.inl () => 0 | Sum.inr y => y.1
  refine ⟨⟨toFun, invFun, fun x ↦ by by_cases hx : x = 0 <;> simp [toFun, invFun, hx],
    fun z ↦ by rcases z with ⟨⟩ | ⟨y, hy⟩ <;> simp [toFun, invFun, *]⟩, fun {x y} ↦ ?_⟩
  change (completeBipartiteGraph Unit {z : F // z ≠ 0}).Adj (toFun x) (toFun y) ↔
    (SimpleGraph.beckZeroDivisorGraph F).Adj x y
  rw [SimpleGraph.beckZeroDivisorGraph_adj_iff_of_noZeroDivisors]
  rcases eq_or_ne x 0 with rfl | hx <;> rcases eq_or_ne y 0 with rfl | hy
  · simp [toFun]
  · simp [toFun, hy, completeBipartiteGraph_adj, Ne.symm hy]
  · simp [toFun, hx, completeBipartiteGraph_adj]
  · simp [toFun, hx, hy, completeBipartiteGraph_adj]

/-- For a finite field `F`, `SimpleGraph.beckZeroDivisorGraph F ≃g K_{1, |F| - 1}`. -/
noncomputable def beckZDG_iso_completeBipartite_of_finiteField (F : Type*) [Field F] [Fintype F] :
    SimpleGraph.beckZeroDivisorGraph F ≃g
      completeBipartiteGraph (Fin 1) (Fin (Fintype.card F - 1)) := by
  classical
  have hcard : Fintype.card {x : F // x ≠ 0} = Fintype.card F - 1 := by
    change Fintype.card {x : F // ¬ x = 0} = Fintype.card F - 1
    rw [Fintype.card_subtype_compl]; simp
  let e1 : Unit ≃ Fin 1 :=
    ⟨fun _ ↦ 0, fun _ ↦ (), fun _ ↦ rfl, fun i ↦ Subsingleton.elim 0 i⟩
  exact (beckZDG_iso_completeBipartite_of_field F).trans
    (SimpleGraph.completeBipartiteGraphCongr e1
      ((Fintype.equivFin {x : F // x ≠ 0}).trans (finCongr hcard)))

/-- For a finite field `F`, `SimpleGraph.beckZeroDivisorGraph F` equals `starGraph 0`, is connected
and threshold, and is isomorphic to `K_{1, |F| - 1}`. -/
theorem beckZDG_isThreshold_of_finiteField (F : Type*) [Field F] [Finite F] :
    SimpleGraph.beckZeroDivisorGraph F = SimpleGraph.starGraph (0 : F) ∧
      (SimpleGraph.beckZeroDivisorGraph F).Connected ∧
      (SimpleGraph.beckZeroDivisorGraph F).IsThresholdGraph ∧
      Nonempty (SimpleGraph.beckZeroDivisorGraph F ≃g
        completeBipartiteGraph (Fin 1) (Fin (Nat.card F - 1))) := by
  have : Fintype F := Fintype.ofFinite F
  refine ⟨beckZDG_eq_starGraph_of_noZeroDivisors F, beckZDG_connected F,
    SimpleGraph.beckZeroDivisorGraph_isThresholdGraph_of_noZeroDivisors F, ?_⟩
  rw [Nat.card_eq_fintype_card]; exact ⟨beckZDG_iso_completeBipartite_of_finiteField F⟩

/-! ### 2. Creation Sequences, Equitable Partition Matrix Eq. (1), and Figure 1 -/

/-- Equitable partition matrix `M = (a_{ij})` for a partition `π : V → I` of `G`. -/
noncomputable def equitablePartitionMatrix {V I : Type*} [Fintype V] [DecidableEq I]
    (G : SimpleGraph V) (π : V → I) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ if i = j then
      @ite ℝ (G.IsClique {v : V | π v = i}) (Classical.propDecidable _)
        (((Finset.univ.filter fun v : V ↦ π v = i).card - 1 : ℕ) : ℝ) 0
    else @ite ℝ (∃ u ∈ {v : V | π v = i}, ∃ v ∈ {v : V | π v = j}, G.Adj u v)
      (Classical.propDecidable _) ((Finset.univ.filter fun v : V ↦ π v = j).card : ℝ) 0

/-- Definitional expansion of `equitablePartitionMatrix`. -/
theorem equitablePartitionMatrix_def {V I : Type*} [Fintype V] [DecidableEq I]
    (G : SimpleGraph V) (π : V → I) :
    equitablePartitionMatrix G π = Matrix.of fun i j ↦ if i = j then
        @ite ℝ (G.IsClique {v : V | π v = i}) (Classical.propDecidable _)
          (((Finset.univ.filter fun v : V ↦ π v = i).card - 1 : ℕ) : ℝ) 0
      else @ite ℝ (∃ u ∈ {v : V | π v = i}, ∃ v ∈ {v : V | π v = j}, G.Adj u v)
        (Classical.propDecidable _) ((Finset.univ.filter fun v : V ↦ π v = j).card : ℝ) 0 := by
  rfl

/-- Entry formula for `equitablePartitionMatrix`. -/
@[simp] theorem equitablePartitionMatrix_apply {V I : Type*} [Fintype V] [DecidableEq I]
    (G : SimpleGraph V) (π : V → I) (i j : I) :
    equitablePartitionMatrix G π i j = if i = j then
        @ite ℝ (G.IsClique {v : V | π v = i}) (Classical.propDecidable _)
          (((Finset.univ.filter fun v : V ↦ π v = i).card - 1 : ℕ) : ℝ) 0
      else @ite ℝ (∃ u ∈ {v : V | π v = i}, ∃ v ∈ {v : V | π v = j}, G.Adj u v)
        (Classical.propDecidable _) ((Finset.univ.filter fun v : V ↦ π v = j).card : ℝ) 0 := by
  rfl

/-- If each fiber of `π` is a clique or independent set and distinct fibers have all or no cross
edges, `π` is an equitable partition of `G.adjMatrix ℝ` with quotient
`equitablePartitionMatrix G π`. -/
theorem isEquitablePartition_equitablePartitionMatrix {V I : Type*}
    [Fintype V] [DecidableEq I] (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → I)
    (hself : ∀ i : I, G.IsClique {v : V | π v = i} ∨ G.IsIndepSet {v : V | π v = i})
    (hcross : ∀ i j : I, i ≠ j →
      G.IsCompleteBetween {v : V | π v = i} {v : V | π v = j} ∨
        ∀ u ∈ {v : V | π v = i}, ∀ v ∈ {v : V | π v = j}, ¬ G.Adj u v) :
    Matrix.IsEquitablePartition π (equitablePartitionMatrix G π) (G.adjMatrix ℝ) := by
  rw [Matrix.isEquitablePartition_iff]; intro u b
  set S : Finset V := Finset.univ.filter (fun v : V ↦ π v = b)
  classical
  rw [equitablePartitionMatrix_apply]
  by_cases hub : π u = b
  · subst hub; rw [ite_eq_left (rfl : π u = π u)]
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
    rcases hself (π u) with hcl | hind
    · rw [ite_eq_left hcl, ← Finset.sum_erase_add _ _ huS]
      have hrest : ∑ v ∈ S.erase u, G.adjMatrix ℝ u v = ∑ _v ∈ S.erase u, (1 : ℝ) :=
        Finset.sum_congr rfl fun v hv ↦ by
          simp [SimpleGraph.adjMatrix_apply, hcl (rfl : π u = π u)
            (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2 (Finset.mem_erase.mp hv).1.symm]
      rw [hrest, Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.adjMatrix_apply,
        ite_eq_right (G.loopless.irrefl u), add_zero, Finset.card_erase_of_mem huS]
    · have hzero : ∀ v ∈ S, G.adjMatrix ℝ u v = 0 := fun v hv ↦ by
        rcases eq_or_ne u v with rfl | hne
        · simp [SimpleGraph.adjMatrix_apply]
        · simp [SimpleGraph.adjMatrix_apply,
            hind (rfl : π u = π u) (Finset.mem_filter.mp hv).2 hne]
      rw [Finset.sum_eq_zero hzero]
      by_cases hcl : G.IsClique {v : V | π v = π u}
      · have hle : S.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
          by_contra hxy
          exact hind (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy
            (hcl (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy)
        rw [ite_eq_left hcl, Nat.sub_eq_zero_of_le hle, Nat.cast_zero]
      · rw [ite_eq_right hcl]
  · rw [ite_eq_right hub]
    rcases hcross (π u) b hub with hcomp | hnone
    · rcases S.eq_empty_or_nonempty with hS0 | ⟨v₀, hv₀⟩
      · have hnex : ¬ ∃ u' ∈ {v : V | π v = π u}, ∃ v' ∈ {v : V | π v = b}, G.Adj u' v' := by
          rintro ⟨_, _, v', hv', _⟩
          exact Finset.notMem_empty v' (hS0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v', hv'⟩)
        rw [hS0, Finset.sum_empty, ite_eq_right hnex]
      · have hex : ∃ u' ∈ {v : V | π v = π u}, ∃ v' ∈ {v : V | π v = b}, G.Adj u' v' :=
          ⟨u, rfl, v₀, (Finset.mem_filter.mp hv₀).2, hcomp rfl (Finset.mem_filter.mp hv₀).2⟩
        have hones : ∑ v ∈ S, G.adjMatrix ℝ u v = ∑ _v ∈ S, (1 : ℝ) :=
          Finset.sum_congr rfl fun v hv ↦ by
            simp [SimpleGraph.adjMatrix_apply, hcomp rfl (Finset.mem_filter.mp hv).2]
        rw [ite_eq_left hex, hones, Finset.sum_const, nsmul_eq_mul, mul_one]
    · have hzero : ∀ v ∈ S, G.adjMatrix ℝ u v = 0 := fun v hv ↦ by
        simp [SimpleGraph.adjMatrix_apply, hnone u rfl v (Finset.mem_filter.mp hv).2]
      have hnex : ¬ ∃ u' ∈ {v : V | π v = π u}, ∃ v' ∈ {v : V | π v = b}, G.Adj u' v' := by
        rintro ⟨u', hu', v', hv', hadj⟩; exact hnone u' hu' v' hv' hadj
      rw [Finset.sum_eq_zero hzero, ite_eq_right hnex]

/-- Creation sequence `0^4 1^3 0^2 1` of the 10-vertex threshold graph. -/
@[expose] def fig1Code : List Bool :=
  [false, false, false, false, true, true, true, false, false, true]

/-- Definitional expansion of `fig1Code`. -/
theorem fig1Code_def :
    fig1Code = [false, false, false, false, true, true, true, false, false, true] := by rfl

/-- The creation-sequence code `fig1Code` has length `10`. -/
@[simp] theorem fig1Code_length : fig1Code.length = 10 := by rfl

/-- The threshold graph on `Fin 10` realized by creation sequence `0^4 1^3 0^2 1`. -/
def fig1Graph : SimpleGraph (Fin 10) := SimpleGraph.creationGraph fig1Code

/-- Definitional expansion of `fig1Graph`. -/
theorem fig1Graph_def : fig1Graph = SimpleGraph.creationGraph fig1Code := by rfl

/-- Adjacency characterization in `fig1Graph`. -/
@[simp] theorem fig1Graph_adj {i j : Fin 10} :
    fig1Graph.Adj i j ↔ i ≠ j ∧ fig1Code[max i.1 j.1]'(max_lt i.isLt j.isLt) = true := by rfl

/-- Decidable adjacency instance for `fig1Graph`. -/
instance instDecidableRelFig1GraphAdj : DecidableRel fig1Graph.Adj :=
  fun _ _ ↦ decidable_of_iff' _ fig1Graph_adj

/-- `fig1Graph` is a threshold graph. -/
theorem fig1Graph_isThreshold : fig1Graph.IsThresholdGraph :=
  SimpleGraph.creationGraph_isThresholdGraph fig1Code

/-- The 4-part vertex partition of `fig1Graph`: `V₁={0..3}`, `V₂={4..6}`, `V₃={7,8}`, `V₄={9}`. -/
def fig1Part (i : Fin 10) : Fin 4 :=
  if i.1 < 4 then 0 else if i.1 < 7 then 1 else if i.1 < 9 then 2 else 3

/-- Definitional expansion of `fig1Part`. -/
theorem fig1Part_def : fig1Part = fun i : Fin 10 ↦
    if i.1 < 4 then 0 else if i.1 < 7 then 1 else if i.1 < 9 then 2 else 3 := by rfl

/-- Evaluation of `fig1Part`. -/
@[simp] theorem fig1Part_apply (i : Fin 10) : fig1Part i =
    if i.1 < 4 then 0 else if i.1 < 7 then 1 else if i.1 < 9 then 2 else 3 := by rfl

/-- The 4-part partition `fig1Part` is surjective. -/
theorem fig1Part_surjective : Function.Surjective fig1Part := fun b ↦ by
  fin_cases b <;> first | exact ⟨0, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨7, rfl⟩ | exact ⟨9, rfl⟩

/-- The equitable quotient matrix `M` of `fig1Graph` under `fig1Part`. -/
def fig1Quotient : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => 3 | 0, 3 => 1 | 1, 0 => 4 | 1, 1 => 2 | 1, 3 => 1
    | 2, 3 => 1 | 3, 0 => 4 | 3, 1 => 3 | 3, 2 => 2 | _, _ => 0

/-- Definitional expansion of `fig1Quotient`. -/
theorem fig1Quotient_def :
    fig1Quotient = Matrix.of fun i j ↦ match i, j with
      | 0, 1 => 3 | 0, 3 => 1 | 1, 0 => 4 | 1, 1 => 2 | 1, 3 => 1
      | 2, 3 => 1 | 3, 0 => 4 | 3, 1 => 3 | 3, 2 => 2 | _, _ => 0 := by rfl

/-- Entry evaluation of `fig1Quotient`. -/
@[simp] theorem fig1Quotient_apply (i j : Fin 4) :
    fig1Quotient i j = match i, j with
      | 0, 1 => 3 | 0, 3 => 1 | 1, 0 => 4 | 1, 1 => 2 | 1, 3 => 1
      | 2, 3 => 1 | 3, 0 => 4 | 3, 1 => 3 | 3, 2 => 2 | _, _ => 0 := by rfl

/-- Block sizes `[4, 3, 2, 1]` of the 4-part partition `fig1Part`. -/
@[expose] def fig1BlockSizes (i : Fin 4) : ℕ :=
  if i.1 = 0 then 4 else if i.1 = 1 then 3 else if i.1 = 2 then 2 else 1

/-- Intra-block adjacency indicators `[0, 1, 0, 0]` of the 4-part partition `fig1Part`. -/
def fig1Intra : Fin 4 → ℝ
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0

private def fig1InterBool : Fin 4 → Fin 4 → Bool
  | 0, 1 | 1, 0 | 0, 3 | 3, 0 | 1, 3 | 3, 1 | 2, 3 | 3, 2 => true
  | _, _ => false

/-- Symmetric inter-block adjacency indicators of `fig1Quotient`. -/
def fig1Inter : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if fig1InterBool i j then 1 else 0

/-- `fig1Inter` is symmetric. -/
theorem fig1Inter_isSymm : fig1Inter.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fig1Inter, fig1InterBool]

/-- Canonical equivalence `Fin 10 ≃ Σ i : Fin 4, Fin (fig1BlockSizes i)` matching `fig1Part`. -/
def fig1BlockEquiv : Fin 10 ≃ Σ i : Fin 4, Fin (fig1BlockSizes i) where
  toFun
    | ⟨0, _⟩ => ⟨0, ⟨0, by decide⟩⟩ | ⟨1, _⟩ => ⟨0, ⟨1, by decide⟩⟩
    | ⟨2, _⟩ => ⟨0, ⟨2, by decide⟩⟩ | ⟨3, _⟩ => ⟨0, ⟨3, by decide⟩⟩
    | ⟨4, _⟩ => ⟨1, ⟨0, by decide⟩⟩ | ⟨5, _⟩ => ⟨1, ⟨1, by decide⟩⟩
    | ⟨6, _⟩ => ⟨1, ⟨2, by decide⟩⟩ | ⟨7, _⟩ => ⟨2, ⟨0, by decide⟩⟩
    | ⟨8, _⟩ => ⟨2, ⟨1, by decide⟩⟩ | ⟨9, _⟩ => ⟨3, ⟨0, by decide⟩⟩
  invFun u := match u.1.1, u.2.1 with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
    | 1, 0 => 4 | 1, 1 => 5 | 1, 2 => 6
    | 2, 0 => 7 | 2, 1 => 8 | _, _ => 9
  left_inv i := by fin_cases i <;> rfl
  right_inv u := by rcases u with ⟨i, a⟩; fin_cases i <;> fin_cases a <;> rfl

/-- `fig1BlockEquiv` respects the partition projection `fig1Part`. -/
theorem fig1BlockEquiv_fst (i : Fin 10) : (fig1BlockEquiv i).1 = fig1Part i := by
  fin_cases i <;> rfl

private lemma fig1Graph_adj_iff_bool (x y : Fin 10) :
    fig1Graph.Adj x y ↔ x ≠ y ∧
      (if fig1Part x = fig1Part y then fig1Part x == 1
        else fig1InterBool (fig1Part x) (fig1Part y)) = true := by
  rw [fig1Graph_adj, fig1Part_apply, fig1Part_apply]
  fin_cases x <;> fin_cases y <;> simp [fig1Code, fig1InterBool]

/-- `fig1Quotient` coincides with `Matrix.shiftedBlockEquitableQuotient` for `fig1Graph`. -/
theorem fig1Quotient_eq_shiftedBlockEquitableQuotient :
    fig1Quotient =
      Matrix.shiftedBlockEquitableQuotient fig1BlockSizes 0 fig1Intra fig1Inter := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fig1Quotient_apply, Matrix.shiftedBlockEquitableQuotient_apply,
      fig1BlockSizes, fig1Intra, fig1Inter, fig1InterBool]

/-- Under `fig1BlockEquiv`, the adjacency matrix of `fig1Graph` equals the shifted block-equitable
matrix `Matrix.shiftedBlockEquitableMatrix fig1BlockSizes 0 fig1Intra fig1Inter`. -/
theorem fig1Graph_adjMatrix_eq_shiftedBlock :
    Matrix.reindex fig1BlockEquiv fig1BlockEquiv (fig1Graph.adjMatrix ℝ) =
      Matrix.shiftedBlockEquitableMatrix fig1BlockSizes 0 fig1Intra fig1Inter := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply,
    Matrix.shiftedBlockEquitableMatrix_apply]
  set x := fig1BlockEquiv.symm ⟨i, a⟩; set y := fig1BlockEquiv.symm ⟨j, b⟩
  have hx : fig1Part x = i := by rw [← fig1BlockEquiv_fst, fig1BlockEquiv.apply_symm_apply]
  have hy : fig1Part y = j := by rw [← fig1BlockEquiv_fst, fig1BlockEquiv.apply_symm_apply]
  by_cases huv : (⟨i, a⟩ : Σ k : Fin 4, Fin (fig1BlockSizes k)) = ⟨j, b⟩
  · have hxy : x = y := congrArg fig1BlockEquiv.symm huv; simp [huv, hxy]
  · have hxy : x ≠ y := fun h ↦ huv (fig1BlockEquiv.symm.injective h)
    simp only [huv, ↓reduceIte, fig1Graph_adj_iff_bool]
    simp only [hxy, ne_eq, not_false_eq_true, true_and, hx, hy]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; fin_cases i <;> simp [fig1Intra]
    · simp [hij, fig1Inter]

/-- `fig1Part` is an equitable partition of `fig1Graph` with quotient `fig1Quotient`. -/
theorem fig1_isEquitablePartition :
    Matrix.IsEquitablePartition fig1Part fig1Quotient (fig1Graph.adjMatrix ℝ) := by
  rw [Matrix.isEquitablePartition_iff]; intro i b
  have heq := (Matrix.isEquitablePartition_iff _ _ _).mp
    (Matrix.isEquitablePartition_shiftedBlockEquitableMatrix
      fig1BlockSizes 0 fig1Intra fig1Inter) (fig1BlockEquiv i) b
  rw [← fig1Quotient_eq_shiftedBlockEquitableQuotient, fig1BlockEquiv_fst] at heq
  rw [← heq, Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv fig1BlockEquiv
    (fun v ↦ if fig1Part v = b then fig1Graph.adjMatrix ℝ i v else 0)
    (fun w ↦ if w.1 = b then Matrix.shiftedBlockEquitableMatrix
      fig1BlockSizes 0 fig1Intra fig1Inter (fig1BlockEquiv i) w else 0) fun v ↦ ?_
  have h := congrFun (congrFun fig1Graph_adjMatrix_eq_shiftedBlock
    (fig1BlockEquiv i)) (fig1BlockEquiv v)
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, fig1BlockEquiv.symm_apply_apply,
    fig1BlockEquiv.symm_apply_apply] at h
  rw [fig1BlockEquiv_fst, ← h]

/-- `fig1Quotient` coincides with `equitablePartitionMatrix fig1Graph fig1Part`. -/
theorem fig1Quotient_eq_equitablePartitionMatrix :
    fig1Quotient = equitablePartitionMatrix fig1Graph fig1Part := by
  have hself : ∀ i : Fin 4, fig1Graph.IsClique {v | fig1Part v = i} ∨
      fig1Graph.IsIndepSet {v | fig1Part v = i} := fun i ↦ by
    by_cases hi : i = 1
    · exact Or.inl fun u (hu : fig1Part u = i) v (hv : fig1Part v = i) huv ↦
        (fig1Graph_adj_iff_bool u v).mpr
          ⟨huv, by simp only [hu, hv, hi, ↓reduceIte, beq_self_eq_true]⟩
    · refine Or.inr fun u (hu : fig1Part u = i) v (hv : fig1Part v = i) _ hadj ↦ hi ?_
      have h2 := ((fig1Graph_adj_iff_bool u v).mp hadj).2
      simp only [hu, hv, ↓reduceIte, beq_iff_eq] at h2
      exact h2
  have hcross : ∀ i j : Fin 4, i ≠ j →
      fig1Graph.IsCompleteBetween {v | fig1Part v = i} {v | fig1Part v = j} ∨
        ∀ u ∈ {v | fig1Part v = i}, ∀ v ∈ {v | fig1Part v = j}, ¬ fig1Graph.Adj u v :=
    fun i j hij ↦ by
      by_cases hb : fig1InterBool i j = true
      · exact Or.inl fun u (hu : fig1Part u = i) v (hv : fig1Part v = j) ↦
          (fig1Graph_adj_iff_bool u v).mpr
            ⟨fun h ↦ hij (hu ▸ hv ▸ congrArg fig1Part h),
              by simp only [hu, hv, hij, ↓reduceIte, hb]⟩
      · refine Or.inr fun u (hu : fig1Part u = i) v (hv : fig1Part v = j) hadj ↦ hb ?_
        have h2 := ((fig1Graph_adj_iff_bool u v).mp hadj).2
        simp only [hu, hv, hij, ↓reduceIte] at h2
        exact h2
  have heq := (Matrix.isEquitablePartition_iff _ _ _).mp
    (isEquitablePartition_equitablePartitionMatrix fig1Graph fig1Part hself hcross)
  ext i j; obtain ⟨u, rfl⟩ := fig1Part_surjective i
  exact ((Matrix.isEquitablePartition_iff _ _ _).mp fig1_isEquitablePartition u j).symm.trans
    (heq u j)

/-- Characteristic polynomial of `fig1Quotient`: `X^4 - 2*X^3 - 21*X^2 - 12*X + 24`. -/
theorem fig1Quotient_charpoly :
    fig1Quotient.charpoly =
      Polynomial.X ^ 4 - 2 * Polynomial.X ^ 3 - 21 * Polynomial.X ^ 2 -
        12 * Polynomial.X + 24 := by
  rw [Matrix.charpoly, Matrix.det_fin_four]
  simp [Matrix.charmatrix, fig1Quotient_apply, map_ofNat]; ring

/-- Full characteristic polynomial factorization of `fig1Graph.adjMatrix ℝ`:
`X^4 * (X + 1)^2 * (X^4 - 2 X^3 - 21 X^2 - 12 X + 24)`. -/
theorem fig1Graph_charpoly :
    (fig1Graph.adjMatrix ℝ).charpoly =
      Polynomial.X ^ 4 * (Polynomial.X + 1) ^ 2 *
        (Polynomial.X ^ 4 - 2 * Polynomial.X ^ 3 - 21 * Polynomial.X ^ 2 -
          12 * Polynomial.X + 24) := by
  rw [← Matrix.charpoly_reindex fig1BlockEquiv, fig1Graph_adjMatrix_eq_shiftedBlock,
    Matrix.charpoly_shiftedBlockEquitableMatrix fig1BlockSizes
      (fun i ↦ by fin_cases i <;> decide) 0 fig1Intra fig1Inter,
    ← fig1Quotient_eq_shiftedBlockEquitableQuotient, fig1Quotient_charpoly, Fin.prod_univ_four]
  simp [fig1BlockSizes, fig1Intra, sub_neg_eq_add]; ring

private lemma fig1Graph_charpoly_roots_eq :
    (fig1Graph.adjMatrix ℝ).charpoly.roots =
      Multiset.replicate 4 (0 : ℝ) + Multiset.replicate 2 (-1 : ℝ) +
        (Polynomial.X ^ 4 - 2 * Polynomial.X ^ 3 - 21 * Polynomial.X ^ 2 -
          12 * Polynomial.X + 24 : ℝ[X]).roots := by
  let q : ℝ[X] := Polynomial.X ^ 4 - 2 * Polynomial.X ^ 3 - 21 * Polynomial.X ^ 2 -
    12 * Polynomial.X + 24
  have hq0 : q.eval (0 : ℝ) ≠ 0 := by norm_num [q]
  have hq_ne : q ≠ 0 := fun h ↦ hq0 (by simp [h])
  have hp_ne : (Polynomial.X ^ 4 * (Polynomial.X + 1) ^ 2 : ℝ[X]) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 4 Polynomial.X_ne_zero) (pow_ne_zero 2 (Polynomial.X_add_C_ne_zero 1))
  rw [fig1Graph_charpoly]; change (Polynomial.X ^ 4 * (Polynomial.X + 1) ^ 2 * q).roots = _
  rw [Polynomial.roots_mul (mul_ne_zero hp_ne hq_ne), Polynomial.roots_mul hp_ne,
    Polynomial.roots_X_pow, Polynomial.roots_pow,
    show (Polynomial.X + 1 : ℝ[X]).roots = {(-1 : ℝ)} by
      rw [← Polynomial.C_1, Polynomial.roots_X_add_C],
    Multiset.nsmul_singleton, Multiset.nsmul_singleton]

/-- Eigenvalue `0` has multiplicity `4` in `fig1Graph.adjMatrix ℝ`. -/
theorem fig1Graph_charpoly_roots_count_zero :
    (fig1Graph.adjMatrix ℝ).charpoly.roots.count (0 : ℝ) = 4 := by
  rw [fig1Graph_charpoly_roots_eq, Multiset.count_add, Multiset.count_add,
    Multiset.count_replicate_self, Polynomial.count_roots,
    Polynomial.rootMultiplicity_eq_zero (by rw [Polynomial.IsRoot]; norm_num)]
  simp

/-- Eigenvalue `-1` has multiplicity `2` in `fig1Graph.adjMatrix ℝ`. -/
theorem fig1Graph_charpoly_roots_count_neg_one :
    (fig1Graph.adjMatrix ℝ).charpoly.roots.count (-1 : ℝ) = 2 := by
  rw [fig1Graph_charpoly_roots_eq, Multiset.count_add, Multiset.count_add,
    Multiset.count_replicate_self, Polynomial.count_roots,
    Polynomial.rootMultiplicity_eq_zero (by rw [Polynomial.IsRoot]; norm_num)]
  simp

/-! ### 3. Generalized Join Graph (Definition 1) and Divisor Quotient Graph `Υ_n` -/

section GeneralizedJoin

variable {I : Type*} {W : I → Type*} (Q : SimpleGraph I) (H : ∀ i : I, SimpleGraph (W i))

/-- Intra-part adjacency in the `Q`-generalized join `Q.subst H` coincides with `H i`. -/
theorem generalizedJoin_adj_same {i : I} {u v : W i} :
    (Q.subst H).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (H i).Adj u v := SimpleGraph.subst_adj_mk_same

/-- Inter-part adjacency in `Q.subst H` for distinct parts `i ≠ j`. -/
theorem generalizedJoin_adj_ne {i j : I} (hij : i ≠ j) {u : W i} {v : W j} :
    (Q.subst H).Adj ⟨i, u⟩ ⟨j, v⟩ ↔ Q.Adj i j := SimpleGraph.subst_adj_mk_of_ne hij

/-- Full adjacency characterization for the `Q`-generalized join `Q.subst H`. -/
theorem generalizedJoin_adj_iff (x y : Σ i : I, W i) :
    (Q.subst H).Adj x y ↔
      (∃ h : x.1 = y.1, (H x.1).Adj x.2 (h ▸ y.2)) ∨ (x.1 ≠ y.1 ∧ Q.Adj x.1 y.1) :=
  SimpleGraph.subst_adj

/-- Whenever `Q.Adj i j`, fiber `i` and fiber `j` are completely joined in `Q.subst H`. -/
theorem generalizedJoin_isCompleteBetween_of_adj {i j : I} (hadj : Q.Adj i j) :
    (Q.subst H).IsCompleteBetween (Set.range (Sigma.mk i)) (Set.range (Sigma.mk j)) := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  exact (generalizedJoin_adj_ne Q H (Q.ne_of_adj hadj)).mpr hadj

/-- Whenever `i ≠ j` and `¬ Q.Adj i j`, no edge joins fiber `i` to fiber `j` in `Q.subst H`. -/
theorem generalizedJoin_not_adj_of_not_adj {i j : I} (hij : i ≠ j) (hnadj : ¬ Q.Adj i j) :
    ∀ x ∈ Set.range (Sigma.mk i), ∀ y ∈ Set.range (Sigma.mk j), ¬ (Q.subst H).Adj x y := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ h
  exact hnadj ((generalizedJoin_adj_ne Q H hij).mp h)

end GeneralizedJoin

/-- Congruence of generalized joins under `eQ : Q ≃g Q'` and `eH : ∀ i, H i ≃g H' (eQ i)`. -/
def generalizedJoinIso {I I' : Type*} {W : I → Type*} {W' : I' → Type*}
    {Q : SimpleGraph I} {Q' : SimpleGraph I'}
    {H : ∀ i : I, SimpleGraph (W i)} {H' : ∀ i' : I', SimpleGraph (W' i')}
    (eQ : Q ≃g Q') (eH : ∀ i : I, H i ≃g H' (eQ i)) : Q.subst H ≃g Q'.subst H' where
  toFun x := ⟨eQ x.1, eH x.1 x.2⟩
  invFun y := ⟨eQ.symm y.1, (eH (eQ.symm y.1)).symm ((eQ.apply_symm_apply y.1).symm ▸ y.2)⟩
  left_inv x := by
    rcases x with ⟨i, u⟩
    have h : ∀ (j : I) (_ : j = i) (h' : eQ i = eQ j),
        (⟨j, (eH j).symm (h' ▸ eH i u)⟩ : Σ k : I, W k) = ⟨i, u⟩ := by rintro j rfl h'; simp
    exact h (eQ.symm (eQ i)) (eQ.symm_apply_apply i) (eQ.apply_symm_apply (eQ i)).symm
  right_inv y := by
    rcases y with ⟨i', v⟩
    have h : ∀ (j' : I') (hj : i' = j'),
        (⟨j', hj ▸ v⟩ : Σ k' : I', W' k') = ⟨i', v⟩ := by rintro j' rfl; rfl
    dsimp; rw [(eH (eQ.symm i')).apply_symm_apply]
    exact h (eQ (eQ.symm i')) (eQ.apply_symm_apply i').symm
  map_rel_iff' {x y} := by
    rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
    rcases eq_or_ne i j with rfl | hij
    · change (Q'.subst H').Adj ⟨eQ i, eH i u⟩ ⟨eQ i, eH i v⟩ ↔
        (Q.subst H).Adj ⟨i, u⟩ ⟨i, v⟩
      rw [generalizedJoin_adj_same, generalizedJoin_adj_same, (eH i).map_rel_iff]
    · have hij' : eQ i ≠ eQ j := fun h ↦ hij (eQ.injective h)
      change (Q'.subst H').Adj ⟨eQ i, eH i u⟩ ⟨eQ j, eH j v⟩ ↔ (Q.subst H).Adj ⟨i, u⟩ ⟨j, v⟩
      rw [generalizedJoin_adj_ne Q' H' hij', generalizedJoin_adj_ne Q H hij, eQ.map_rel_iff]

/-- Evaluation of `generalizedJoinIso`. -/
@[simp] theorem generalizedJoinIso_apply {I I' : Type*} {W : I → Type*} {W' : I' → Type*}
    {Q : SimpleGraph I} {Q' : SimpleGraph I'}
    {H : ∀ i : I, SimpleGraph (W i)} {H' : ∀ i' : I', SimpleGraph (W' i')}
    (eQ : Q ≃g Q') (eH : ∀ i : I, H i ≃g H' (eQ i)) (x : Σ i : I, W i) :
    generalizedJoinIso eQ eH x = ⟨eQ x.1, eH x.1 x.2⟩ := by rfl

/-- Any modular partition `P` of `G` realizes `G` as a generalized join of induced subgraphs. -/
noncomputable def generalizedJoin_modularPartition_iso {V I : Type*}
    {G : SimpleGraph V} {P : I → Set V} (hP : G.IsModularPartition P) :
    (G.modularQuotient P).subst (fun i ↦ G.induce (P i)) ≃g G :=
  hP.substIso

/-- The divisor quotient graph `Υ_n` on proper divisors `{d : ℕ // d ∣ n ∧ 1 < d ∧ d < n}`,
where distinct proper divisors `d₁` and `d₂` are adjacent iff `n ∣ d₁ * d₂`. -/
def upsilonGraph (n : ℕ) : SimpleGraph {d : ℕ // d ∣ n ∧ 1 < d ∧ d < n} :=
  SimpleGraph.divisorQuotientGraph n Subtype.val

/-- Definitional expansion of `upsilonGraph`. -/
theorem upsilonGraph_def (n : ℕ) :
    upsilonGraph n = SimpleGraph.divisorQuotientGraph n Subtype.val := by rfl

/-- Adjacency characterization in `upsilonGraph n`. -/
@[simp] theorem upsilonGraph_adj {n : ℕ} {d₁ d₂ : {d : ℕ // d ∣ n ∧ 1 < d ∧ d < n}} :
    (upsilonGraph n).Adj d₁ d₂ ↔ d₁.1 ≠ d₂.1 ∧ n ∣ d₁.1 * d₂.1 := by
  rw [upsilonGraph_def, SimpleGraph.divisorQuotientGraph_adj, Subtype.coe_ne_coe]

/-- Congruence characterization of adjacency in `upsilonGraph n` inside `ZMod n`. -/
theorem upsilonGraph_adj_iff_zmod_mul {n : ℕ}
    {d₁ d₂ : {d : ℕ // d ∣ n ∧ 1 < d ∧ d < n}} :
    (upsilonGraph n).Adj d₁ d₂ ↔ d₁ ≠ d₂ ∧ (d₁.1 : ZMod n) * (d₂.1 : ZMod n) = 0 := by
  rw [upsilonGraph_adj, Subtype.coe_ne_coe, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]

/-- Induced embedding `upsilonGraph n ↪g SimpleGraph.zeroDivisorGraph (ZMod n)`. -/
def upsilonGraphEmbeddingZeroDivisor (n : ℕ) [NeZero n] :
    upsilonGraph n ↪g SimpleGraph.zeroDivisorGraph (ZMod n) where
  toFun d := ⟨(d.1 : ZMod n), ZMod.natCast_mem_nonZeroZeroDivisors d.2.1 d.2.2.1 d.2.2.2⟩
  inj' d₁ d₂ h := by
    have hval := congrArg (fun x : Ring.nonZeroZeroDivisors (ZMod n) ↦ x.1.val) h
    simp only [ZMod.val_natCast_of_lt d₁.2.2.2, ZMod.val_natCast_of_lt d₂.2.2.2] at hval
    exact Subtype.ext hval
  map_rel_iff' {d₁ d₂} := by
    rw [SimpleGraph.zeroDivisorGraph_adj_iff_val_ne, upsilonGraph_adj_iff_zmod_mul]
    refine and_congr ⟨fun hne h ↦ hne (by subst h; rfl), fun hne h ↦ hne ?_⟩ Iff.rfl
    exact Subtype.ext ((ZMod.val_natCast_of_lt d₁.2.2.2).symm.trans
      ((congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt d₂.2.2.2)))

/-- Induced embedding `upsilonGraph n ↪g SimpleGraph.beckZeroDivisorGraph (ZMod n)`. -/
def upsilonGraphEmbeddingBeck (n : ℕ) [NeZero n] :
    upsilonGraph n ↪g SimpleGraph.beckZeroDivisorGraph (ZMod n) :=
  (upsilonGraphEmbeddingZeroDivisor n).trans (SimpleGraph.zeroDivisorGraphEmbeddingBeck (ZMod n))

/-- Evaluation of `upsilonGraphEmbeddingBeck`. -/
@[simp] theorem upsilonGraphEmbeddingBeck_apply {n : ℕ} [NeZero n]
    (d : {d : ℕ // d ∣ n ∧ 1 < d ∧ d < n}) :
    upsilonGraphEmbeddingBeck n d = (d.1 : ZMod n) := by
  rw [upsilonGraphEmbeddingBeck, RelEmbedding.trans_apply,
    SimpleGraph.zeroDivisorGraphEmbeddingBeck_apply]
  rfl

/-- Bijection between proper divisors of `p ^ α` and exponents `{i : ℕ // 1 ≤ i ∧ i < α}`. -/
noncomputable def upsilonPrimePowerEquiv {p α : ℕ} (hp : p.Prime) :
    {d : ℕ // d ∣ p ^ α ∧ 1 < d ∧ d < p ^ α} ≃ {i : ℕ // 1 ≤ i ∧ i < α} where
  toFun d := ⟨d.1.factorization p, by
    obtain ⟨k, hk_le, hdk⟩ := (Nat.dvd_prime_pow hp).mp d.2.1
    rw [hdk, Nat.factorization_pow_self hp]
    have hk0 : k ≠ 0 := fun h ↦ by rw [h, pow_zero] at hdk; have := d.2.2.1; omega
    have hkα : k ≠ α := by rintro rfl; exact d.2.2.2.ne hdk
    exact ⟨Nat.pos_of_ne_zero hk0, lt_of_le_of_ne hk_le hkα⟩⟩
  invFun i := ⟨p ^ i.1, Nat.pow_dvd_pow p i.2.2.le,
    one_lt_pow₀ hp.one_lt (by have := i.2.1; omega), Nat.pow_lt_pow_right hp.one_lt i.2.2⟩
  left_inv d := by
    obtain ⟨k, _, hdk⟩ := (Nat.dvd_prime_pow hp).mp d.2.1
    ext; dsimp; rw [hdk, Nat.factorization_pow_self hp]
  right_inv i := by ext; exact Nat.factorization_pow_self hp

/-- Evaluation of `upsilonPrimePowerEquiv.symm`. -/
@[simp] theorem upsilonPrimePowerEquiv_symm_val {p α : ℕ} (hp : p.Prime)
    (i : {i : ℕ // 1 ≤ i ∧ i < α}) :
    ((upsilonPrimePowerEquiv hp).symm i).1 = p ^ i.1 := by rfl

/-- In `Υ_{p^α}`, `upsilonPrimePowerEquiv` identifies adjacency on exponents `i ∈ {1, ..., α - 1}`
as `i ≠ j ∧ α ≤ i + j`. -/
theorem upsilonPrimePower_adj_iff {p α : ℕ} (hp : p.Prime)
    {i j : {i : ℕ // 1 ≤ i ∧ i < α}} :
    (upsilonGraph (p ^ α)).Adj ((upsilonPrimePowerEquiv hp).symm i)
        ((upsilonPrimePowerEquiv hp).symm j) ↔ i ≠ j ∧ α ≤ i.1 + j.1 := by
  rw [upsilonGraph_adj, upsilonPrimePowerEquiv_symm_val, upsilonPrimePowerEquiv_symm_val,
    ← pow_add, pow_dvd_pow_iff hp.ne_zero (Nat.isUnit_iff.not.mpr hp.ne_one),
    (Nat.pow_right_injective hp.two_le).ne_iff, Subtype.coe_ne_coe]

/-- Isomorphism between `upsilonGraph (p ^ α)` and the exponent-indexed divisor quotient graph. -/
noncomputable def upsilonPrimePowerIso {p α : ℕ} (hp : p.Prime) :
    upsilonGraph (p ^ α) ≃g
      SimpleGraph.divisorQuotientGraph (p ^ α) (fun i : {i : ℕ // 1 ≤ i ∧ i < α} ↦ p ^ i.1) where
  toEquiv := upsilonPrimePowerEquiv hp
  map_rel_iff' {d₁ d₂} := by
    have hd (d : {d : ℕ // d ∣ p ^ α ∧ 1 < d ∧ d < p ^ α}) :
        p ^ (upsilonPrimePowerEquiv hp d).1 = d.1 :=
      congrArg Subtype.val ((upsilonPrimePowerEquiv hp).symm_apply_apply d)
    rw [SimpleGraph.divisorQuotientGraph_adj, upsilonGraph_adj,
      (upsilonPrimePowerEquiv hp).injective.ne_iff, Subtype.coe_ne_coe, hd d₁, hd d₂]

end Papers.arxiv_2203_14217
