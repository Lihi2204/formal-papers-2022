module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Oliver Janzer, "Rational
   exponents near two", arXiv:2203.03375, https://arxiv.org/abs/2203.03375, DOI:
   https://doi.org/10.19086/aic.2022.9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BukhConlon
public import PaperLib.Combinatorics.ExtremalGraphTheory.RationalExponents
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for "Rational Exponents Near Two"

Formalizes the foundational definitions, graph constructions, rooted density and balancedness
identities, and lower bounds from Sections 1–3 of David Conlon and Oliver Janzer,
*Rational Exponents Near Two* (`arXiv:2203.03375`, *Advances in Combinatorics* 2022:9):

1. **Realisable Turán exponents and the Rational Exponents Conjecture**:
   `IsRealisableExponent` and `RationalExponentsConjecture`.
2. **Rooted trees $T_{r,s,s'}$, $F_{r,s} = T_{r,s,0}$, and rooted powers
   $F_{r,s}^t, T_{r,s,s'}^t$**:
   `TreeRootedVertex`, `treeRootedGraph`, `treeRootSet`, `fGraph`, `fRootSet`, `fPower`, `tPower`,
   exact rooted densities (`rootedDensity_treeRootedGraph`, `rootedDensity_fGraph`), balancedness
   characterizations (`isBalancedRooted_treeRootedGraph_iff`, `isBalancedRooted_fGraph`), and
   Bukh–Conlon lower bounds (`exists_le_extremalNumber_fPower`, `rpow_isBigO_extremalNumber_fPower`,
   `exists_le_extremalNumber_tPower`).
3. **Heavy/light $(s+1)$-stars, labelled copies of $F_{r,s}$, niceness, branch loci, and
   $(c, k)$-richness**:
   `commonNeighbors`, `IsHeavyStar`, `IsLightStar`, `LabelledFCopy`, `IsNiceCopy`,
   `commonBranchLocus`, `commonBranchLocusWithExtra`, `IsRichCopy`, and `IsRichCopyWithExtra`.

## Main declarations

* `Papers.arxiv_2203_03375.IsRealisableExponent`,
  `Papers.arxiv_2203_03375.RationalExponentsConjecture`
* `Papers.arxiv_2203_03375.TreeRootedVertex`, `Papers.arxiv_2203_03375.treeRootedGraph`,
  `Papers.arxiv_2203_03375.treeRootSet`, `Papers.arxiv_2203_03375.fGraph`,
  `Papers.arxiv_2203_03375.fRootSet`, `Papers.arxiv_2203_03375.fPower`,
  `Papers.arxiv_2203_03375.tPower`
* `Papers.arxiv_2203_03375.rootedDensity_treeRootedGraph`,
  `Papers.arxiv_2203_03375.rootedDensity_fGraph`,
  `Papers.arxiv_2203_03375.isBalancedRooted_treeRootedGraph_iff`,
  `Papers.arxiv_2203_03375.isBalancedRooted_fGraph`,
  `Papers.arxiv_2203_03375.exists_le_extremalNumber_fPower`,
  `Papers.arxiv_2203_03375.rpow_isBigO_extremalNumber_fPower`,
  `Papers.arxiv_2203_03375.exists_le_extremalNumber_tPower`
* `Papers.arxiv_2203_03375.commonNeighbors`, `Papers.arxiv_2203_03375.IsHeavyStar`,
  `Papers.arxiv_2203_03375.IsLightStar`, `Papers.arxiv_2203_03375.LabelledFCopy`,
  `Papers.arxiv_2203_03375.IsNiceCopy`, `Papers.arxiv_2203_03375.commonBranchLocus`,
  `Papers.arxiv_2203_03375.commonBranchLocusWithExtra`,
  `Papers.arxiv_2203_03375.IsRichCopy`, `Papers.arxiv_2203_03375.IsRichCopyWithExtra`

## Source correspondence

Corresponds to `aic_oliver.tex`:
- Section 1 (, , Figure ):
  `IsRealisableExponent`, `RationalExponentsConjecture`, `fGraph`, `fRootSet`, `fPower`,
  `rootedDensity_fGraph`, `isBalancedRooted_fGraph`, `exists_le_extremalNumber_fPower`.
- Section 2 (Definitions 2.1, 2.3, 2.4, 2.5):
  `IsHeavyStar`, `IsLightStar`, `LabelledFCopy`, `IsNiceCopy`, `commonBranchLocus`, `IsRichCopy`.
- Section 3 (`\section{Concluding remarks}`):
  `TreeRootedVertex`, `treeRootedGraph`, `treeRootSet`, `tPower`,
  `rootedDensity_treeRootedGraph`, `isBalancedRooted_treeRootedGraph_iff`,
  `exists_le_extremalNumber_tPower`, `commonBranchLocusWithExtra`, `IsRichCopyWithExtra`.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter Finset SimpleGraph

namespace Papers.arxiv_2203_03375

/-! ### 1. Realisable Turán Exponents and Rational Exponents Conjecture -/

/-- A real exponent `r` is **realisable** if there exists a finite simple graph `H` whose extremal
number satisfies $\mathrm{ex}(n, H) = \Theta(n^r)$ as $n \to \infty$
(`SimpleGraph.IsRealisableExponent`). -/
abbrev IsRealisableExponent : ℝ → Prop :=
  SimpleGraph.IsRealisableExponent

lemma isRealisableExponent_def (r : ℝ) :
    IsRealisableExponent r =
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
        ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ N₀ : ℕ, ∀ n ≥ N₀,
          c₁ * (n : ℝ) ^ r ≤ (extremalNumber n H : ℝ) ∧
            (extremalNumber n H : ℝ) ≤ c₂ * (n : ℝ) ^ r :=
  SimpleGraph.isRealisableExponent_def r

/-- Characterization of `IsRealisableExponent` in terms of `Asymptotics.IsTheta`. -/
theorem isRealisableExponent_iff_isTheta (r : ℝ) :
    IsRealisableExponent r ↔
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
        (fun n : ℕ ↦ (extremalNumber n H : ℝ)) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ r :=
  SimpleGraph.isRealisableExponent_iff_isTheta r

/-- **Erdős–Simonovits Rational Exponents Conjecture**: every rational
number `r ∈ [1, 2]` is realisable as a Turán exponent
(`SimpleGraph.RationalExponentsConjecture`). -/
abbrev RationalExponentsConjecture : Prop :=
  SimpleGraph.RationalExponentsConjecture

/-- **Bukh–Conlon Rooted Tree Conjecture**: for every finite balanced rooted
tree `(T, R)` and every `t ≥ 1`, $\mathrm{ex}(n, T^t) = O(n^{2 - 1/\rho(T, R)})$. -/
abbrev BukhConlonConjecture : Prop :=
  SimpleGraph.BukhConlonRootedTreeConjecture

/-! ### 2. The Rooted Trees $T_{r,s,s'}$ and $F_{r,s}$ and Their Rooted Powers -/

/-- Vertex set of the rooted tree $T_{r,s,s'}$: a central vertex `center` ($y$), `r` middle
vertices `mid i` ($z_i$), `r * s` leaf roots `leaf i j` ($w_{i,j}$), and `s'` extra leaf roots
`extra m` attached directly to `center`. When `s' = 0`, this is the vertex set of $F_{r,s}$. -/
inductive TreeRootedVertex (r s s' : ℕ) : Type
  | center : TreeRootedVertex r s s'
  | mid (i : Fin r) : TreeRootedVertex r s s'
  | leaf (i : Fin r) (j : Fin s) : TreeRootedVertex r s s'
  | extra (m : Fin s') : TreeRootedVertex r s s'
  deriving DecidableEq

instance instFintypeTreeRootedVertex (r s s' : ℕ) : Fintype (TreeRootedVertex r s s') where
  elems :=
    ({TreeRootedVertex.center} : Finset (TreeRootedVertex r s s')) ∪
      (Finset.univ.image TreeRootedVertex.mid) ∪
      ((Finset.univ : Finset (Fin r × Fin s)).image fun p ↦ TreeRootedVertex.leaf p.1 p.2) ∪
      (Finset.univ.image TreeRootedVertex.extra)
  complete x := by
    cases x <;> simp

/-- Card of `TreeRootedVertex r s s'` equals `1 + r + r * s + s'`. -/
@[simp]
theorem card_treeRootedVertex (r s s' : ℕ) :
    Fintype.card (TreeRootedVertex r s s') = 1 + r + r * s + s' := by
  let e : TreeRootedVertex r s s' ≃ Unit ⊕ Fin r ⊕ (Fin r × Fin s) ⊕ Fin s' :=
    { toFun
        | .center => .inl ()
        | .mid i => .inr (.inl i)
        | .leaf i j => .inr (.inr (.inl (i, j)))
        | .extra m => .inr (.inr (.inr m))
      invFun
        | .inl () => .center
        | .inr (.inl i) => .mid i
        | .inr (.inr (.inl (i, j))) => .leaf i j
        | .inr (.inr (.inr m)) => .extra m
      left_inv x := by cases x <;> rfl
      right_inv y := by rcases y with ⟨⟩ | i | ⟨i, j⟩ | m <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod]
  ring

/-- The simple graph underlying the rooted tree $T_{r,s,s'}$: `center` is adjacent to every
`mid i` and every `extra m`, and each `mid i` is adjacent to `leaf i j` for all `j : Fin s`. -/
def treeRootedGraph (r s s' : ℕ) : SimpleGraph (TreeRootedVertex r s s') where
  Adj
    | .center, .mid _ => True
    | .mid _, .center => True
    | .center, .extra _ => True
    | .extra _, .center => True
    | .mid i, .leaf i' _ => i = i'
    | .leaf i' _, .mid i => i' = i
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> simp_all⟩
  loopless := ⟨fun x h ↦ by
    cases x <;> exact h⟩

instance instDecidableRelTreeRootedGraph (r s s' : ℕ) :
    DecidableRel (treeRootedGraph r s s').Adj
  | .center, .mid _ => instDecidableTrue
  | .mid _, .center => instDecidableTrue
  | .center, .extra _ => instDecidableTrue
  | .extra _, .center => instDecidableTrue
  | .mid i, .leaf i' _ => inferInstanceAs (Decidable (i = i'))
  | .leaf i' _, .mid i => inferInstanceAs (Decidable (i' = i))
  | .center, .center => instDecidableFalse
  | .center, .leaf _ _ => instDecidableFalse
  | .leaf _ _, .center => instDecidableFalse
  | .mid _, .mid _ => instDecidableFalse
  | .mid _, .extra _ => instDecidableFalse
  | .extra _, .mid _ => instDecidableFalse
  | .leaf _ _, .leaf _ _ => instDecidableFalse
  | .leaf _ _, .extra _ => instDecidableFalse
  | .extra _, .leaf _ _ => instDecidableFalse
  | .extra _, .extra _ => instDecidableFalse

@[simp]
lemma treeRootedGraph_adj_center_mid {r s s' : ℕ} (i : Fin r) :
    (treeRootedGraph r s s').Adj .center (.mid i) := trivial

@[simp]
lemma treeRootedGraph_adj_mid_center {r s s' : ℕ} (i : Fin r) :
    (treeRootedGraph r s s').Adj (.mid i) .center := trivial

@[simp]
lemma treeRootedGraph_adj_center_extra {r s s' : ℕ} (m : Fin s') :
    (treeRootedGraph r s s').Adj .center (.extra m) := trivial

@[simp]
lemma treeRootedGraph_adj_extra_center {r s s' : ℕ} (m : Fin s') :
    (treeRootedGraph r s s').Adj (.extra m) .center := trivial

@[simp]
lemma treeRootedGraph_adj_mid_leaf {r s s' : ℕ} (i i' : Fin r) (j : Fin s) :
    (treeRootedGraph r s s').Adj (.mid i) (.leaf i' j) ↔ i = i' := Iff.rfl

@[simp]
lemma treeRootedGraph_adj_leaf_mid {r s s' : ℕ} (i' i : Fin r) (j : Fin s) :
    (treeRootedGraph r s s').Adj (.leaf i' j) (.mid i) ↔ i' = i := Iff.rfl

/-- Boolean root indicator on `TreeRootedVertex r s s'`. -/
def isTreeRootVertex {r s s' : ℕ} : TreeRootedVertex r s s' → Bool
  | .leaf _ _ => true
  | .extra _ => true
  | .center => false
  | .mid _ => false

/-- The root set $R$ of $T_{r,s,s'}$, consisting of all leaves `leaf i j` and `extra m`. -/
def treeRootSet (r s s' : ℕ) : Finset (TreeRootedVertex r s s') :=
  Finset.univ.filter fun x ↦ isTreeRootVertex x = true

@[simp]
lemma mem_treeRootSet_center {r s s' : ℕ} :
    (TreeRootedVertex.center : TreeRootedVertex r s s') ∉ treeRootSet r s s' := by
  dsimp only [treeRootSet]
  rw [Finset.mem_filter]
  simp [isTreeRootVertex]

@[simp]
lemma mem_treeRootSet_mid {r s s' : ℕ} (i : Fin r) :
    (TreeRootedVertex.mid i : TreeRootedVertex r s s') ∉ treeRootSet r s s' := by
  dsimp only [treeRootSet]
  rw [Finset.mem_filter]
  simp [isTreeRootVertex]

@[simp]
lemma mem_treeRootSet_leaf {r s s' : ℕ} (i : Fin r) (j : Fin s) :
    (TreeRootedVertex.leaf i j : TreeRootedVertex r s s') ∈ treeRootSet r s s' := by
  dsimp only [treeRootSet]
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, rfl⟩

@[simp]
lemma mem_treeRootSet_extra {r s s' : ℕ} (m : Fin s') :
    (TreeRootedVertex.extra m : TreeRootedVertex r s s') ∈ treeRootSet r s s' := by
  dsimp only [treeRootSet]
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, rfl⟩

/-- The non-root set `Finset.univ \ treeRootSet r s s'` consists of `center` and `mid i`. -/
theorem univ_sdiff_treeRootSet_eq (r s s' : ℕ) :
    Finset.univ \ treeRootSet r s s' =
      insert TreeRootedVertex.center (Finset.univ.image TreeRootedVertex.mid) := by
  ext x
  cases x <;> simp

/-- There are exactly `r + 1` non-root vertices in $T_{r,s,s'}$. -/
@[simp]
theorem card_univ_sdiff_treeRootSet (r s s' : ℕ) :
    #(Finset.univ \ treeRootSet r s s') = r + 1 := by
  rw [univ_sdiff_treeRootSet_eq, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun _ _ h ↦ TreeRootedVertex.mid.inj h), Finset.card_univ,
    Fintype.card_fin]

/-- The root set `treeRootSet r s s'` has cardinality `r * s + s'`. -/
@[simp]
theorem card_treeRootSet (r s s' : ℕ) :
    #(treeRootSet r s s') = r * s + s' := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (treeRootSet r s s'))
  rw [Finset.card_univ, card_treeRootedVertex, card_univ_sdiff_treeRootSet] at h
  omega

/-- The rooted graph $F_{r,s} = T_{r,s,0}$. -/
abbrev fGraph (r s : ℕ) : SimpleGraph (TreeRootedVertex r s 0) :=
  treeRootedGraph r s 0

/-- The root set of $F_{r,s}$. -/
abbrev fRootSet (r s : ℕ) : Finset (TreeRootedVertex r s 0) :=
  treeRootSet r s 0

/-- The $t$-th rooted power $F_{r,s}^t$ (`SimpleGraph.rootedPower`). -/
abbrev fPower (r s t : ℕ) : SimpleGraph (RootedPowerVertex (fRootSet r s) t) :=
  (fGraph r s).rootedPower (fRootSet r s) t

/-- The $t$-th rooted power $T_{r,s,s'}^t$ (`SimpleGraph.rootedPower`). -/
abbrev tPower (r s s' t : ℕ) : SimpleGraph (RootedPowerVertex (treeRootSet r s s') t) :=
  (treeRootedGraph r s s').rootedPower (treeRootSet r s s') t

/-! ### 3. Incident Edge Counts, Rooted Density, and Balancedness of $T_{r,s,s'}$ -/

/-- Exact edge count of `treeRootedGraph r s s'`. -/
theorem card_edgeFinset_treeRootedGraph (r s s' : ℕ) :
    #(treeRootedGraph r s s').edgeFinset = r * s + r + s' := by
  let f : (Fin r ⊕ (Fin r × Fin s) ⊕ Fin s') → Sym2 (TreeRootedVertex r s s')
    | .inl i => s(.center, .mid i)
    | .inr (.inl (i, j)) => s(.mid i, .leaf i j)
    | .inr (.inr m) => s(.center, .extra m)
  have hcard : Fintype.card (Fin r ⊕ (Fin r × Fin s) ⊕ Fin s') = r * s + r + s' := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
    ring
  rw [← hcard, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun x _ ↦ f x) ?_ ?_ ?_
  · intro x _
    rcases x with i | ⟨i, j⟩ | m <;> simp [f, mem_edgeFinset]
  · intro x₁ _ x₂ _ h
    rcases x₁ with i₁ | ⟨i₁, j₁⟩ | m₁ <;> rcases x₂ with i₂ | ⟨i₂, j₂⟩ | m₂
    · simpa [f] using h
    · simp [f] at h
    · simp [f] at h
    · simp [f] at h
    · simpa [f] using h
    · simp [f] at h
    · simp [f] at h
    · simp [f] at h
    · simpa [f] using h
  · intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with | _ u v =>
    have hadj : (treeRootedGraph r s s').Adj u v := he
    cases u <;> cases v
    · exact False.elim hadj
    · exact ⟨.inl _, Finset.mem_univ _, rfl⟩
    · exact False.elim hadj
    · exact ⟨.inr (.inr _), Finset.mem_univ _, rfl⟩
    · exact ⟨.inl _, Finset.mem_univ _, Sym2.eq_swap⟩
    · exact False.elim hadj
    · change _ = _ at hadj
      subst hadj
      exact ⟨.inr (.inl (_, _)), Finset.mem_univ _, rfl⟩
    · exact False.elim hadj
    · exact False.elim hadj
    · change _ = _ at hadj
      subst hadj
      exact ⟨.inr (.inl (_, _)), Finset.mem_univ _, Sym2.eq_swap⟩
    · exact False.elim hadj
    · exact False.elim hadj
    · exact ⟨.inr (.inr _), Finset.mem_univ _, Sym2.eq_swap⟩
    · exact False.elim hadj
    · exact False.elim hadj
    · exact False.elim hadj

/-- Every edge of `treeRootedGraph r s s'` is incident to a non-root vertex. -/
theorem incidentEdgeFinset_univ_sdiff_treeRootSet (r s s' : ℕ) :
    (treeRootedGraph r s s').incidentEdgeFinset (Finset.univ \ treeRootSet r s s') =
      (treeRootedGraph r s s').edgeFinset := by
  ext e
  refine ⟨fun he ↦ (mem_incidentEdgeFinset.mp he).1, fun he ↦ ?_⟩
  induction e using Sym2.ind with | _ u v =>
  have hadj : (treeRootedGraph r s s').Adj u v := mem_edgeFinset.mp he
  cases u <;> cases v
  · exact False.elim hadj
  · exact mem_incidentEdgeFinset.mpr ⟨he, .center, by simp, Sym2.mem_mk_left _ _⟩
  · exact False.elim hadj
  · exact mem_incidentEdgeFinset.mpr ⟨he, .center, by simp, Sym2.mem_mk_left _ _⟩
  · exact mem_incidentEdgeFinset.mpr ⟨he, .mid _, by simp, Sym2.mem_mk_left _ _⟩
  · exact False.elim hadj
  · exact mem_incidentEdgeFinset.mpr ⟨he, .mid _, by simp, Sym2.mem_mk_left _ _⟩
  · exact False.elim hadj
  · exact False.elim hadj
  · exact mem_incidentEdgeFinset.mpr ⟨he, .mid _, by simp, Sym2.mem_mk_right _ _⟩
  · exact False.elim hadj
  · exact False.elim hadj
  · exact mem_incidentEdgeFinset.mpr ⟨he, .center, by simp, Sym2.mem_mk_right _ _⟩
  · exact False.elim hadj
  · exact False.elim hadj
  · exact False.elim hadj

/-- The rooted density of $T_{r,s,s'}$ equals `(r * s + r + s') / (r + 1)`. -/
theorem rootedDensity_treeRootedGraph (r s s' : ℕ) :
    (treeRootedGraph r s s').rootedDensity (treeRootSet r s s') =
      ((r : ℝ) * (s : ℝ) + (r : ℝ) + (s' : ℝ)) / ((r : ℝ) + 1) := by
  rw [rootedDensity_def, rootedDensityOn_def, incidentEdgeFinset_univ_sdiff_treeRootSet,
    card_edgeFinset_treeRootedGraph, card_univ_sdiff_treeRootSet]
  push_cast
  ring

/-- The rooted density of $F_{r,s}$ equals `(r * s + r) / (r + 1)`. -/
theorem rootedDensity_fGraph (r s : ℕ) :
    (fGraph r s).rootedDensity (fRootSet r s) =
      ((r : ℝ) * (s : ℝ) + (r : ℝ)) / ((r : ℝ) + 1) := by
  simpa using rootedDensity_treeRootedGraph r s 0

/-- Exact incident edge count for any subset $S$ of non-root vertices of $T_{r,s,s'}$. -/
theorem card_incidentEdgeFinset_treeRootedGraph_nonroot {r s s' : ℕ}
    {S : Finset (TreeRootedVertex r s s')}
    (hS : S ⊆ Finset.univ \ treeRootSet r s s') :
    #((treeRootedGraph r s s').incidentEdgeFinset S) =
      if TreeRootedVertex.center ∈ S then
        r + s' + #(S.filter fun x ↦ ∃ i, x = .mid i) * s
      else
        #(S.filter fun x ↦ ∃ i, x = .mid i) * (s + 1) := by
  let I : Finset (Fin r) := Finset.univ.filter fun i ↦ (TreeRootedVertex.mid i) ∈ S
  have hI_card : #(S.filter fun x ↦ ∃ i, x = .mid i) = #I := by
    refine Finset.card_bij (fun x hx ↦ match x with | .mid i => i | _ => ⟨0, by
      rcases (Finset.mem_filter.mp hx).2 with ⟨i, hi⟩; cases hi; exact i.pos⟩) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxS, i, rfl⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxS⟩
    · intro x₁ hx₁ x₂ hx₂ h
      obtain ⟨_, i₁, rfl⟩ := Finset.mem_filter.mp hx₁
      obtain ⟨_, i₂, rfl⟩ := Finset.mem_filter.mp hx₂
      dsimp only at h
      subst h
      rfl
    · intro i hi
      exact ⟨.mid i, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, i, rfl⟩, rfl⟩
  rw [hI_card]
  split_ifs with hc
  · let g : (Fin r ⊕ Fin s' ⊕ (I × Fin s)) → Sym2 (TreeRootedVertex r s s')
      | .inl i => s(.center, .mid i)
      | .inr (.inl m) => s(.center, .extra m)
      | .inr (.inr (i, j)) => s(.mid i.1, .leaf i.1 j)
    have hcard : Fintype.card (Fin r ⊕ Fin s' ⊕ (I × Fin s)) = r + s' + #I * s := by
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_coe]
      ring
    rw [← hcard, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun x _ ↦ g x) ?_ ?_ ?_
    · intro x _
      rcases x with i | m | ⟨i, j⟩
      · exact mem_incidentEdgeFinset.mpr
          ⟨mem_edgeFinset.mpr (treeRootedGraph_adj_center_mid (s := s) (s' := s') i),
            .center, hc, Sym2.mem_mk_left _ _⟩
      · exact mem_incidentEdgeFinset.mpr
          ⟨mem_edgeFinset.mpr (treeRootedGraph_adj_center_extra (r := r) (s := s) m),
            .center, hc, Sym2.mem_mk_left _ _⟩
      · exact mem_incidentEdgeFinset.mpr
          ⟨mem_edgeFinset.mpr ((treeRootedGraph_adj_mid_leaf (s' := s') i.1 i.1 j).mpr rfl),
            .mid i.1, (Finset.mem_filter.mp i.2).2, Sym2.mem_mk_left _ _⟩
    · intro x₁ _ x₂ _ h
      rcases x₁ with i₁ | m₁ | ⟨⟨i₁, hi₁⟩, j₁⟩ <;>
        rcases x₂ with i₂ | m₂ | ⟨⟨i₂, hi₂⟩, j₂⟩
      · simpa [g] using h
      · simp [g] at h
      · simp [g] at h
      · simp [g] at h
      · simpa [g] using h
      · simp [g] at h
      · simp [g] at h
      · simp [g] at h
      · simp only [g, Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq,
          Sym2.eq_iff, TreeRootedVertex.mid.injEq, TreeRootedVertex.leaf.injEq] at h ⊢
        rcases h with ⟨rfl, _, rfl⟩ | ⟨h1, _⟩
        · exact ⟨rfl, rfl⟩
        · cases h1
    · intro e he
      obtain ⟨heE, u, huS, hue⟩ := mem_incidentEdgeFinset.mp he
      induction e using Sym2.ind with | _ a b =>
      have hadj : (treeRootedGraph r s s').Adj a b := mem_edgeFinset.mp heE
      cases a <;> cases b
      · exact False.elim hadj
      · exact ⟨.inl _, Finset.mem_univ _, rfl⟩
      · exact False.elim hadj
      · exact ⟨.inr (.inl _), Finset.mem_univ _, rfl⟩
      · exact ⟨.inl _, Finset.mem_univ _, Sym2.eq_swap⟩
      · exact False.elim hadj
      · change _ = _ at hadj
        subst hadj
        rcases Sym2.mem_iff.mp hue with rfl | rfl
        · exact ⟨.inr (.inr (⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS⟩⟩, _)),
            Finset.mem_univ _, rfl⟩
        · exfalso; have hn := (Finset.mem_sdiff.mp (hS huS)).2; simp at hn
      · exact False.elim hadj
      · exact False.elim hadj
      · change _ = _ at hadj
        subst hadj
        rcases Sym2.mem_iff.mp hue with rfl | rfl
        · exfalso; have hn := (Finset.mem_sdiff.mp (hS huS)).2; simp at hn
        · exact ⟨.inr (.inr (⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS⟩⟩, _)),
            Finset.mem_univ _, Sym2.eq_swap⟩
      · exact False.elim hadj
      · exact False.elim hadj
      · exact ⟨.inr (.inl _), Finset.mem_univ _, Sym2.eq_swap⟩
      · exact False.elim hadj
      · exact False.elim hadj
      · exact False.elim hadj
  · let g : (I × (Unit ⊕ Fin s)) → Sym2 (TreeRootedVertex r s s')
      | (i, .inl ()) => s(.center, .mid i.1)
      | (i, .inr j) => s(.mid i.1, .leaf i.1 j)
    have hcard : Fintype.card (I × (Unit ⊕ Fin s)) = #I * (s + 1) := by
      simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_sum, Fintype.card_unit,
        Fintype.card_fin]
      ring
    rw [← hcard, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun x _ ↦ g x) ?_ ?_ ?_
    · intro x _
      rcases x with ⟨i, ⟨⟩ | j⟩
      · exact mem_incidentEdgeFinset.mpr
          ⟨mem_edgeFinset.mpr (treeRootedGraph_adj_center_mid (s := s) (s' := s') i.1),
            .mid i.1, (Finset.mem_filter.mp i.2).2, Sym2.mem_mk_right _ _⟩
      · exact mem_incidentEdgeFinset.mpr
          ⟨mem_edgeFinset.mpr ((treeRootedGraph_adj_mid_leaf (s' := s') i.1 i.1 j).mpr rfl),
            .mid i.1, (Finset.mem_filter.mp i.2).2, Sym2.mem_mk_left _ _⟩
    · intro x₁ _ x₂ _ h
      rcases x₁ with ⟨⟨i₁, hi₁⟩, ⟨⟩ | j₁⟩ <;> rcases x₂ with ⟨⟨i₂, hi₂⟩, ⟨⟩ | j₂⟩
      · simpa [g] using h
      · simp [g] at h
      · simp [g] at h
      · simp only [g, Prod.mk.injEq, Subtype.mk.injEq, Sum.inr.injEq,
          Sym2.eq_iff, TreeRootedVertex.mid.injEq, TreeRootedVertex.leaf.injEq] at h ⊢
        rcases h with ⟨rfl, _, rfl⟩ | ⟨h1, _⟩
        · exact ⟨rfl, rfl⟩
        · cases h1
    · intro e he
      obtain ⟨heE, u, huS, hue⟩ := mem_incidentEdgeFinset.mp he
      induction e using Sym2.ind with | _ a b =>
      have hadj : (treeRootedGraph r s s').Adj a b := mem_edgeFinset.mp heE
      cases a <;> cases b
      · exact False.elim hadj
      · rcases Sym2.mem_iff.mp hue with rfl | rfl
        · exact False.elim (hc huS)
        · exact ⟨(⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS⟩⟩, .inl ()),
            Finset.mem_univ _, rfl⟩
      · exact False.elim hadj
      · rcases Sym2.mem_iff.mp hue with rfl | rfl
        · exact False.elim (hc huS)
        · have hn := (Finset.mem_sdiff.mp (hS huS)).2; simp at hn
      · rcases Sym2.mem_iff.mp hue with rfl | rfl
        · exact ⟨(⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS⟩⟩, .inl ()),
            Finset.mem_univ _, Sym2.eq_swap⟩
        · exact False.elim (hc huS)
      · exact False.elim hadj
      · change _ = _ at hadj
        subst hadj
        rcases Sym2.mem_iff.mp hue with rfl | rfl
        · exact ⟨(⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS⟩⟩, .inr _),
            Finset.mem_univ _, rfl⟩
        · have hn := (Finset.mem_sdiff.mp (hS huS)).2; simp at hn
      · exact False.elim hadj
      · exact False.elim hadj
      · change _ = _ at hadj
        subst hadj
        rcases Sym2.mem_iff.mp hue with rfl | rfl
        · have hn := (Finset.mem_sdiff.mp (hS huS)).2; simp at hn
        · exact ⟨(⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS⟩⟩, .inr _),
            Finset.mem_univ _, Sym2.eq_swap⟩
      · exact False.elim hadj
      · exact False.elim hadj
      · rcases Sym2.mem_iff.mp hue with rfl | rfl
        · have hn := (Finset.mem_sdiff.mp (hS huS)).2; simp at hn
        · exact False.elim (hc huS)
      · exact False.elim hadj
      · exact False.elim hadj
      · exact False.elim hadj

/-- **Balancedness characterization for $T_{r,s,s'}$** (Section 3): for `r ≥ 1` and nonempty
root set (`1 ≤ r * s + s'`), `treeRootedGraph r s s'` rooted at `treeRootSet r s s'` is balanced
if and only if `s' ≤ s + 1` and `s ≤ r + s'`. -/
theorem isBalancedRooted_treeRootedGraph_iff {r s s' : ℕ} (hr : 1 ≤ r) (hroot : 1 ≤ r * s + s') :
    (treeRootedGraph r s s').IsBalancedRooted (treeRootSet r s s') ↔
      s' ≤ s + 1 ∧ s ≤ r + s' := by
  rw [isBalancedRooted_iff_mul_le]
  have hR_ne : (treeRootSet r s s').Nonempty := by
    rw [← Finset.card_pos, card_treeRootSet]
    exact hroot
  have hU_ne : (Finset.univ \ treeRootSet r s s').Nonempty := by
    rw [← Finset.card_pos, card_univ_sdiff_treeRootSet]
    omega
  rw [incidentEdgeFinset_univ_sdiff_treeRootSet, card_edgeFinset_treeRootedGraph,
    card_univ_sdiff_treeRootSet]
  refine ⟨fun ⟨_, _, hbal⟩ ↦ ⟨?_, ?_⟩, fun ⟨hs1, hs2⟩ ↦ ⟨hR_ne, hU_ne, fun S hS ↦ ?_⟩⟩
  · have hmid : ({TreeRootedVertex.mid ⟨0, hr⟩} : Finset (TreeRootedVertex r s s')) ⊆
        Finset.univ \ treeRootSet r s s' := by simp [univ_sdiff_treeRootSet_eq]
    have hle := hbal _ hmid
    rw [card_incidentEdgeFinset_treeRootedGraph_nonroot hmid] at hle
    have hnot : (TreeRootedVertex.center : TreeRootedVertex r s s') ∉
        ({TreeRootedVertex.mid ⟨0, hr⟩} : Finset (TreeRootedVertex r s s')) := by simp
    have hfilt : (({TreeRootedVertex.mid ⟨0, hr⟩} : Finset (TreeRootedVertex r s s')).filter
        fun x ↦ ∃ i, x = .mid i).card = 1 := by
      simp [Finset.filter_singleton]
    simp only [hnot, ↓reduceIte, hfilt, Finset.card_singleton] at hle
    nlinarith
  · have hcen : ({TreeRootedVertex.center} : Finset (TreeRootedVertex r s s')) ⊆
        Finset.univ \ treeRootSet r s s' := by simp [univ_sdiff_treeRootSet_eq]
    have hle := hbal _ hcen
    rw [card_incidentEdgeFinset_treeRootedGraph_nonroot hcen] at hle
    have hmem : (TreeRootedVertex.center : TreeRootedVertex r s s') ∈
        ({TreeRootedVertex.center} : Finset (TreeRootedVertex r s s')) := by simp
    have hfilt : (({TreeRootedVertex.center} : Finset (TreeRootedVertex r s s')).filter
        fun x ↦ ∃ i, x = .mid i).card = 0 := by simp
    simp only [hmem, ↓reduceIte, hfilt, Finset.card_singleton] at hle
    nlinarith
  · rw [card_incidentEdgeFinset_treeRootedGraph_nonroot hS]
    let M := S.filter fun x ↦ ∃ i, x = .mid i
    have hM_le_r : #M ≤ r := by
      have hsub : M ⊆ Finset.univ.image TreeRootedVertex.mid := by
        intro x hx
        obtain ⟨_, i, rfl⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_image_le).trans (by simp))
    split_ifs with hc
    · have hS_card : #S = #M + 1 := by
        have hpart : S = insert TreeRootedVertex.center M := by
          ext x
          have hxU := fun hx : x ∈ S ↦ hS hx
          rw [univ_sdiff_treeRootSet_eq] at hxU
          simp only [Finset.mem_insert, Finset.mem_filter, M]
          constructor
          · intro hxS
            rcases Finset.mem_insert.mp (hxU hxS) with rfl | hmid
            · exact Or.inl rfl
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmid
              exact Or.inr ⟨hxS, i, rfl⟩
          · rintro (rfl | ⟨hxS, _⟩)
            · exact hc
            · exact hxS
        rw [hpart, Finset.card_insert_of_notMem (by simp [M])]
      rw [hS_card]
      nlinarith
    · have hS_card : #S = #M := by
        congr 1
        ext x
        simp only [Finset.mem_filter, M]
        refine ⟨fun hxS ↦ ⟨hxS, ?_⟩, fun h ↦ h.1⟩
        have hxU := hS hxS
        rw [univ_sdiff_treeRootSet_eq, Finset.mem_insert, Finset.mem_image] at hxU
        rcases hxU with rfl | ⟨i, _, rfl⟩
        · exact False.elim (hc hxS)
        · exact ⟨i, rfl⟩
      rw [hS_card]
      nlinarith

/-- For `1 ≤ s ≤ r`, the rooted graph $F_{r,s}$ is balanced. -/
theorem isBalancedRooted_fGraph {r s : ℕ} (hs1 : 1 ≤ s) (hsr : s ≤ r) :
    (fGraph r s).IsBalancedRooted (fRootSet r s) := by
  have hr1 : 1 ≤ r := hs1.trans hsr
  exact (isBalancedRooted_treeRootedGraph_iff hr1 (by nlinarith)).mpr ⟨by omega, by omega⟩

/-- **Bukh–Conlon lower bound for $F_{r,s}^t$** ( specialized to $F_{r,s}$):
for `1 ≤ s ≤ r`, there exists `t₀ ≥ 1` such that for all `t ≥ t₀`,
$\mathrm{ex}(n, F_{r,s}^t) = \Omega(n^{2 - \frac{r+1}{rs+r}})$. -/
theorem exists_le_extremalNumber_fPower {r s : ℕ} (hs1 : 1 ≤ s) (hsr : s ≤ r) :
    ∃ t₀ ≥ 1, ∀ t ≥ t₀, ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ n ≥ N₀,
      c * (n : ℝ) ^ ((2 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ))) ≤
        (extremalNumber n (fPower r s t) : ℝ) := by
  have hr1 : 1 ≤ r := hs1.trans hsr
  have hbal := isBalancedRooted_fGraph hs1 hsr
  have hρ : 1 ≤ (fGraph r s).rootedDensity (fRootSet r s) := by
    rw [rootedDensity_fGraph]
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨t₀, ht₀, hbound⟩ := exists_le_extremalNumber_rootedPower hbal hρ
  refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
  obtain ⟨c, hc, N₀, hN₀⟩ := hbound t ht
  refine ⟨c, hc, N₀, fun n hn ↦ ?_⟩
  have h := hN₀ n hn
  rw [rootedDensity_fGraph, one_div_div] at h
  exact h

/-- Asymptotic Big-O lower bound form for `fPower r s t`. -/
theorem rpow_isBigO_extremalNumber_fPower {r s : ℕ} (hs1 : 1 ≤ s) (hsr : s ≤ r) :
    ∃ t₀ ≥ 1, ∀ t ≥ t₀,
      (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ)))) =O[atTop]
        fun n : ℕ ↦ (extremalNumber n (fPower r s t) : ℝ) := by
  obtain ⟨t₀, ht₀, hbound⟩ := exists_le_extremalNumber_fPower hs1 hsr
  refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
  obtain ⟨c, hc, N₀, hN₀⟩ := hbound t ht
  refine IsBigO.of_bound c⁻¹ (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _),
    le_inv_mul_iff₀ hc]
  exact hN₀ n hn

/-- **Bukh–Conlon lower bound for $T_{r,s,s'}^t$**: for `1 ≤ r`, `1 ≤ s + s'`, `s' ≤ s + 1`, and
`s ≤ r + s'`, there exists `t₀ ≥ 1` such that for all `t ≥ t₀`,
$\mathrm{ex}(n, T_{r,s,s'}^t) = \Omega(n^{2 - \frac{r+1}{rs+r+s'}})$. -/
theorem exists_le_extremalNumber_tPower {r s s' : ℕ} (hr : 1 ≤ r) (hss' : 1 ≤ s + s')
    (hs1 : s' ≤ s + 1) (hs2 : s ≤ r + s') :
    ∃ t₀ ≥ 1, ∀ t ≥ t₀, ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ n ≥ N₀,
      c * (n : ℝ) ^ ((2 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ) + (s' : ℝ))) ≤
        (extremalNumber n (tPower r s s' t) : ℝ) := by
  have hroot : 1 ≤ r * s + s' := by nlinarith
  have hbal := (isBalancedRooted_treeRootedGraph_iff hr hroot).mpr ⟨hs1, hs2⟩
  have hρ : 1 ≤ (treeRootedGraph r s s').rootedDensity (treeRootSet r s s') := by
    rw [rootedDensity_treeRootedGraph]
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hsR : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have hs'R : (0 : ℝ) ≤ (s' : ℝ) := Nat.cast_nonneg s'
    have hss'R : (1 : ℝ) ≤ (s : ℝ) + (s' : ℝ) := by exact_mod_cast hss'
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨t₀, ht₀, hbound⟩ := exists_le_extremalNumber_rootedPower hbal hρ
  refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
  obtain ⟨c, hc, N₀, hN₀⟩ := hbound t ht
  refine ⟨c, hc, N₀, fun n hn ↦ ?_⟩
  have h := hN₀ n hn
  rw [rootedDensity_treeRootedGraph, one_div_div] at h
  exact h

/-! ### 4. Heavy/Light Stars, Labelled Copies, Branch Loci, and Richness -/

section GraphPredicates

/-- A **labelled copy of $T_{r,s,s'}$** in `G` is a (not necessarily induced) subgraph copy
`(treeRootedGraph r s s').Copy G`. -/
abbrev LabelledTCopy {V : Type*} (G : SimpleGraph V) (r s s' : ℕ) : Type _ :=
  (treeRootedGraph r s s').Copy G

/-- A **labelled copy of $F_{r,s}$** in `G` is a (not necessarily induced) subgraph copy
`(fGraph r s).Copy G`. -/
abbrev LabelledFCopy {V : Type*} (G : SimpleGraph V) (r s : ℕ) : Type _ :=
  (fGraph r s).Copy G

/-- The `(s + 1)`-element leaf set `{φ .center, φ (.leaf i 0), ..., φ (.leaf i (s - 1))}` of the
`i`-th star in a labelled copy `φ` of $T_{r,s,s'}$. -/
def branchLeafSetT {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r s s' : ℕ}
    (φ : LabelledTCopy G r s s') (i : Fin r) : Finset V :=
  insert (φ .center) (Finset.univ.image fun j : Fin s ↦ φ (.leaf i j))

/-- The `(s + 1)`-element leaf set of the `i`-th star in a labelled copy `φ` of $F_{r,s}$. -/
def branchLeafSet {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r s : ℕ}
    (φ : LabelledFCopy G r s) (i : Fin r) : Finset V :=
  branchLeafSetT φ i

@[simp, grind =]
lemma branchLeafSet_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r s : ℕ}
    (φ : LabelledFCopy G r s) (i : Fin r) :
    branchLeafSet φ i = branchLeafSetT φ i := rfl

/-- For any labelled copy `φ` of $T_{r,s,s'}$ and `i : Fin r`, `branchLeafSetT φ i` has
cardinality `s + 1`. -/
theorem card_branchLeafSetT {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r s s' : ℕ}
    (φ : LabelledTCopy G r s s') (i : Fin r) :
    #(branchLeafSetT φ i) = s + 1 := by
  have hinj : Function.Injective (fun j : Fin s ↦ φ (.leaf i j)) :=
    fun j₁ j₂ h ↦ (TreeRootedVertex.leaf.inj (φ.injective h)).2
  rw [branchLeafSetT, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro j hj
  exact absurd (φ.injective hj) (by simp)

/-- For any labelled copy `φ` of $F_{r,s}$ and `i : Fin r`, `branchLeafSet φ i` has cardinality
`s + 1`. -/
theorem card_branchLeafSet {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r s : ℕ}
    (φ : LabelledFCopy G r s) (i : Fin r) :
    #(branchLeafSet φ i) = s + 1 :=
  card_branchLeafSetT φ i

/-- All leaves of the `i`-th branch of `φ` lie in the neighborhood of `φ (.mid i)`. -/
theorem branchLeafSetT_subset_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r s s' : ℕ}
    (φ : LabelledTCopy G r s s') (i : Fin r) :
    branchLeafSetT φ i ⊆ G.neighborFinset (φ (.mid i)) := by
  intro v hv
  rw [mem_neighborFinset]
  rcases Finset.mem_insert.mp hv with rfl | himg
  · exact φ.toHom.map_adj (treeRootedGraph_adj_mid_center i)
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp himg
    exact φ.toHom.map_adj ((treeRootedGraph_adj_mid_leaf i i j).mpr rfl)

/-- All leaves of the `i`-th branch of `φ : LabelledFCopy G r s` lie in the neighborhood of
`φ (.mid i)`. -/
theorem branchLeafSet_subset_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r s : ℕ} (φ : LabelledFCopy G r s) (i : Fin r) :
    branchLeafSet φ i ⊆ G.neighborFinset (φ (.mid i)) :=
  branchLeafSetT_subset_neighborFinset φ i

/-- The order-preserving injection `Fin (r - 1) → Fin r` omitting `k : Fin r`. -/
def skipBranch {r : ℕ} (k : Fin r) (j : Fin (r - 1)) : Fin r :=
  ⟨if j.1 < k.1 then j.1 else j.1 + 1, by have := j.isLt; have := k.isLt; split_ifs <;> omega⟩

/-- `skipBranch k` is injective on `Fin (r - 1)`. -/
theorem skipBranch_injective {r : ℕ} (k : Fin r) : Function.Injective (skipBranch k) := by
  intro j₁ j₂ h
  have hv := congrArg Fin.val h
  dsimp only [skipBranch] at hv
  split_ifs at hv <;> ext <;> omega

/-- Every value of `skipBranch k` is distinct from `k`. -/
theorem skipBranch_ne {r : ℕ} (k : Fin r) (j : Fin (r - 1)) : skipBranch k j ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [skipBranch] at hv
  split_ifs at hv <;> omega

/-- Restriction of a labelled copy `φ` of $T_{r,s,s'}$ to all non-extra leaves except the `k`-th
branch, indexed by `Fin (r - 1) × Fin s`. -/
def omitBranchLeavesT {V : Type*} {G : SimpleGraph V} {r s s' : ℕ}
    (φ : LabelledTCopy G r s s') (k : Fin r) : Fin (r - 1) × Fin s → V :=
  fun p ↦ φ (.leaf (skipBranch k p.1) p.2)

@[simp, grind =]
lemma omitBranchLeavesT_apply {V : Type*} {G : SimpleGraph V} {r s s' : ℕ}
    (φ : LabelledTCopy G r s s') (k : Fin r) (p : Fin (r - 1) × Fin s) :
    omitBranchLeavesT φ k p = φ (.leaf (skipBranch k p.1) p.2) := rfl

/-- Restriction of a labelled copy `φ` of $F_{r,s}$ to all leaves except the `k`-th branch,
indexed by `Fin (r - 1) × Fin s`. -/
def omitBranchLeaves {V : Type*} {G : SimpleGraph V} {r s : ℕ}
    (φ : LabelledFCopy G r s) (k : Fin r) : Fin (r - 1) × Fin s → V :=
  omitBranchLeavesT φ k

@[simp, grind =]
lemma omitBranchLeaves_apply {V : Type*} {G : SimpleGraph V} {r s : ℕ}
    (φ : LabelledFCopy G r s) (k : Fin r) (p : Fin (r - 1) × Fin s) :
    omitBranchLeaves φ k p = φ (.leaf (skipBranch k p.1) p.2) := rfl

/-- The extra leaf assignment `m ↦ φ (.extra m)` of a labelled copy `φ` of $T_{r,s,s'}$. -/
def extraLeaves {V : Type*} {G : SimpleGraph V} {r s s' : ℕ}
    (φ : LabelledTCopy G r s s') : Fin s' → V :=
  fun m ↦ φ (.extra m)

@[simp, grind =]
lemma extraLeaves_apply {V : Type*} {G : SimpleGraph V} {r s s' : ℕ}
    (φ : LabelledTCopy G r s s') (m : Fin s') :
    extraLeaves φ m = φ (.extra m) := rfl

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The common neighborhood in `G` of a finite vertex set `S : Finset V`. -/
def commonNeighbors (S : Finset V) : Finset V :=
  Finset.univ.filter fun v : V ↦ ∀ x ∈ S, G.Adj v x

lemma commonNeighbors_def (S : Finset V) :
    commonNeighbors G S = Finset.univ.filter fun v : V ↦ ∀ x ∈ S, G.Adj v x := rfl

@[simp, grind =]
lemma mem_commonNeighbors_iff {S : Finset V} {v : V} :
    v ∈ commonNeighbors G S ↔ ∀ x ∈ S, G.Adj v x := by
  simp [commonNeighbors_def]

/-- An `(s + 1)`-star centred at `u` with leaf set `S ⊆ G.neighborFinset u` (`#S = s + 1`) is
**heavy** (with threshold `M`) if `#(commonNeighbors G S) ≥ M`. -/
def IsHeavyStar (s M : ℕ) (u : V) (S : Finset V) : Prop :=
  S ⊆ G.neighborFinset u ∧ #S = s + 1 ∧ M ≤ #(commonNeighbors G S)

lemma isHeavyStar_def (s M : ℕ) (u : V) (S : Finset V) :
    IsHeavyStar G s M u S =
      (S ⊆ G.neighborFinset u ∧ #S = s + 1 ∧ M ≤ #(commonNeighbors G S)) := rfl

@[simp, grind =]
lemma isHeavyStar_iff {s M : ℕ} {u : V} {S : Finset V} :
    IsHeavyStar G s M u S ↔
      S ⊆ G.neighborFinset u ∧ #S = s + 1 ∧ M ≤ #(commonNeighbors G S) := Iff.rfl

/-- An `(s + 1)`-star centred at `u` with leaf set `S` is **light** (with threshold `M`) if
`#(commonNeighbors G S) < M`. -/
def IsLightStar (s M : ℕ) (u : V) (S : Finset V) : Prop :=
  S ⊆ G.neighborFinset u ∧ #S = s + 1 ∧ #(commonNeighbors G S) < M

lemma isLightStar_def (s M : ℕ) (u : V) (S : Finset V) :
    IsLightStar G s M u S =
      (S ⊆ G.neighborFinset u ∧ #S = s + 1 ∧ #(commonNeighbors G S) < M) := rfl

@[simp, grind =]
lemma isLightStar_iff {s M : ℕ} {u : V} {S : Finset V} :
    IsLightStar G s M u S ↔
      S ⊆ G.neighborFinset u ∧ #S = s + 1 ∧ #(commonNeighbors G S) < M := Iff.rfl

/-- A labelled copy `φ` of $T_{r,s,s'}$ in `G` is **nice** (with threshold `M`) if for every
`i : Fin r`, the `(s + 1)`-star centred at `φ (.mid i)` with leaves `branchLeafSetT φ i` is
light. -/
def IsNiceTCopy {r s s' : ℕ} (M : ℕ) (φ : LabelledTCopy G r s s') : Prop :=
  ∀ i : Fin r, IsLightStar G s M (φ (.mid i)) (branchLeafSetT φ i)

lemma isNiceTCopy_def {r s s' : ℕ} (M : ℕ) (φ : LabelledTCopy G r s s') :
    IsNiceTCopy G M φ = ∀ i : Fin r, IsLightStar G s M (φ (.mid i)) (branchLeafSetT φ i) := rfl

lemma isNiceTCopy_iff {r s s' : ℕ} {M : ℕ} {φ : LabelledTCopy G r s s'} :
    IsNiceTCopy G M φ ↔ ∀ i : Fin r, IsLightStar G s M (φ (.mid i)) (branchLeafSetT φ i) :=
  Iff.rfl

/-- A labelled copy `φ` of $F_{r,s}$ in `G` is **nice** (with threshold `M`) if for every
`i : Fin r`, the `(s + 1)`-star centred at `φ (.mid i)` with leaves `branchLeafSet φ i` is
light. -/
def IsNiceCopy {r s : ℕ} (M : ℕ) (φ : LabelledFCopy G r s) : Prop :=
  IsNiceTCopy G M φ

lemma isNiceCopy_def {r s : ℕ} (M : ℕ) (φ : LabelledFCopy G r s) :
    IsNiceCopy G M φ = IsNiceTCopy G M φ := rfl

lemma isNiceCopy_iff {r s : ℕ} {M : ℕ} {φ : LabelledFCopy G r s} :
    IsNiceCopy G M φ ↔ ∀ i : Fin r, IsLightStar G s M (φ (.mid i)) (branchLeafSet φ i) := Iff.rfl

/-- The **branch locus** $S(x_{1,1}, \dots, x_{r-1,s})$: given
`(r - 1) * s` vertices `x : Fin (r - 1) × Fin s → V`, `commonBranchLocus G x` is the set of
vertices `u : V` for which there exist `v : Fin (r - 1) → V` such that `u`, the `v i`, and all
`x (i, j)` are pairwise distinct, `G.Adj u (v i)` for all `i`, and `G.Adj (v i) (x (i, j))` for
all `i, j`. -/
def commonBranchLocus {r s : ℕ} (x : Fin (r - 1) × Fin s → V) : Finset V :=
  Finset.univ.filter fun u : V ↦
    ∃ v : Fin (r - 1) → V,
      Function.Injective v ∧
      (∀ i, u ≠ v i) ∧
      (∀ p, u ≠ x p) ∧
      (∀ i p, v i ≠ x p) ∧
      (∀ i, G.Adj u (v i)) ∧
      (∀ i j, G.Adj (v i) (x (i, j)))

lemma commonBranchLocus_def {r s : ℕ} (x : Fin (r - 1) × Fin s → V) :
    commonBranchLocus G x =
      Finset.univ.filter fun u : V ↦
        ∃ v : Fin (r - 1) → V,
          Function.Injective v ∧
          (∀ i, u ≠ v i) ∧
          (∀ p, u ≠ x p) ∧
          (∀ i p, v i ≠ x p) ∧
          (∀ i, G.Adj u (v i)) ∧
          (∀ i j, G.Adj (v i) (x (i, j))) := rfl

lemma mem_commonBranchLocus_iff {r s : ℕ} {x : Fin (r - 1) × Fin s → V} {u : V} :
    u ∈ commonBranchLocus G x ↔
      ∃ v : Fin (r - 1) → V,
        Function.Injective v ∧
        (∀ i, u ≠ v i) ∧
        (∀ p, u ≠ x p) ∧
        (∀ i p, v i ≠ x p) ∧
        (∀ i, G.Adj u (v i)) ∧
        (∀ i j, G.Adj (v i) (x (i, j))) := by
  simp [commonBranchLocus_def]

/-- Generalized branch locus for Section 3 (`T_{r,s,s'}`): vertices `u : V` for which there exist
`v : Fin (r - 1) → V` witnessing `commonBranchLocus G x` with `v i ≠ w m` for all `i, m`, and
`u` is distinct from and adjacent to all `w m`. -/
def commonBranchLocusWithExtra {r s s' : ℕ}
    (x : Fin (r - 1) × Fin s → V) (w : Fin s' → V) : Finset V :=
  Finset.univ.filter fun u : V ↦
    (∀ m : Fin s', u ≠ w m ∧ G.Adj u (w m)) ∧
    ∃ v : Fin (r - 1) → V,
      Function.Injective v ∧
      (∀ i, u ≠ v i) ∧
      (∀ p, u ≠ x p) ∧
      (∀ i p, v i ≠ x p) ∧
      (∀ i m, v i ≠ w m) ∧
      (∀ i, G.Adj u (v i)) ∧
      (∀ i j, G.Adj (v i) (x (i, j)))

lemma commonBranchLocusWithExtra_def {r s s' : ℕ}
    (x : Fin (r - 1) × Fin s → V) (w : Fin s' → V) :
    commonBranchLocusWithExtra G x w =
      Finset.univ.filter fun u : V ↦
        (∀ m : Fin s', u ≠ w m ∧ G.Adj u (w m)) ∧
        ∃ v : Fin (r - 1) → V,
          Function.Injective v ∧
          (∀ i, u ≠ v i) ∧
          (∀ p, u ≠ x p) ∧
          (∀ i p, v i ≠ x p) ∧
          (∀ i m, v i ≠ w m) ∧
          (∀ i, G.Adj u (v i)) ∧
          (∀ i j, G.Adj (v i) (x (i, j))) := rfl

lemma mem_commonBranchLocusWithExtra_iff {r s s' : ℕ}
    {x : Fin (r - 1) × Fin s → V} {w : Fin s' → V} {u : V} :
    u ∈ commonBranchLocusWithExtra G x w ↔
      (∀ m : Fin s', u ≠ w m ∧ G.Adj u (w m)) ∧
      ∃ v : Fin (r - 1) → V,
        Function.Injective v ∧
        (∀ i, u ≠ v i) ∧
        (∀ p, u ≠ x p) ∧
        (∀ i p, v i ≠ x p) ∧
        (∀ i m, v i ≠ w m) ∧
        (∀ i, G.Adj u (v i)) ∧
        (∀ i j, G.Adj (v i) (x (i, j))) := by
  simp [commonBranchLocusWithExtra_def]

/-- Any vertex in `commonBranchLocusWithExtra G x w` lies in `commonBranchLocus G x`. -/
lemma commonBranchLocusWithExtra_subset {r s s' : ℕ}
    (x : Fin (r - 1) × Fin s → V) (w : Fin s' → V) :
    commonBranchLocusWithExtra G x w ⊆ commonBranchLocus G x := by
  intro u hu
  rw [mem_commonBranchLocusWithExtra_iff] at hu
  rw [mem_commonBranchLocus_iff]
  rcases hu.2 with ⟨v, hv1, hv2, hv3, hv4, _, hv5, hv6⟩
  exact ⟨v, hv1, hv2, hv3, hv4, hv5, hv6⟩

/-- The `Finset` of all nice labelled copies of $T_{r,s,s'}$ in `G` having the same leaf
assignment (`leaf i j` and `extra m`) as `ψ`. -/
noncomputable def niceTCopiesWithSameLeaves {r s s' : ℕ} (M : ℕ)
    (ψ : LabelledTCopy G r s s') : Finset (LabelledTCopy G r s s') := by
  classical
  let _ := Fintype.ofFinite (LabelledTCopy G r s s')
  exact Finset.univ.filter fun φ : LabelledTCopy G r s s' ↦
    IsNiceTCopy G M φ ∧
      (∀ (i : Fin r) (j : Fin s), φ (.leaf i j) = ψ (.leaf i j)) ∧
      (∀ m : Fin s', φ (.extra m) = ψ (.extra m))

lemma mem_niceTCopiesWithSameLeaves_iff {r s s' : ℕ} {M : ℕ}
    {ψ φ : LabelledTCopy G r s s'} :
    φ ∈ niceTCopiesWithSameLeaves G M ψ ↔
      IsNiceTCopy G M φ ∧
        (∀ (i : Fin r) (j : Fin s), φ (.leaf i j) = ψ (.leaf i j)) ∧
        (∀ m : Fin s', φ (.extra m) = ψ (.extra m)) := by
  classical
  simp [niceTCopiesWithSameLeaves]

/-- The `Finset` of all nice labelled copies of $F_{r,s}$ in `G` having the same labelled leaf
assignment `(i, j) ↦ ψ (.leaf i j)` as `ψ`. -/
noncomputable def niceCopiesWithSameLeaves {r s : ℕ} (M : ℕ) (ψ : LabelledFCopy G r s) :
    Finset (LabelledFCopy G r s) := by
  classical
  let _ := Fintype.ofFinite (LabelledFCopy G r s)
  exact Finset.univ.filter fun φ : LabelledFCopy G r s ↦
    IsNiceCopy G M φ ∧ ∀ (i : Fin r) (j : Fin s), φ (.leaf i j) = ψ (.leaf i j)

lemma mem_niceCopiesWithSameLeaves_iff {r s : ℕ} {M : ℕ} {ψ φ : LabelledFCopy G r s} :
    φ ∈ niceCopiesWithSameLeaves G M ψ ↔
      IsNiceCopy G M φ ∧ ∀ (i : Fin r) (j : Fin s), φ (.leaf i j) = ψ (.leaf i j) := by
  classical
  simp [niceCopiesWithSameLeaves]

/-- A labelled copy `φ` of $F_{r,s}$ in `G` is **$(c, k)$-rich** (with threshold `M`) if `φ` is
nice and `φ (.mid k)` has at least `c * q` neighbors in
`commonBranchLocus G (omitBranchLeaves φ k)`, where `q = #(niceCopiesWithSameLeaves G M φ)`. -/
def IsRichCopy {r s : ℕ} (M : ℕ) (c : ℝ) (k : Fin r) (φ : LabelledFCopy G r s) : Prop :=
  IsNiceCopy G M φ ∧
    c * (#(niceCopiesWithSameLeaves G M φ) : ℝ) ≤
      (#((commonBranchLocus G (omitBranchLeaves φ k)).filter fun u ↦
        G.Adj (φ (.mid k)) u) : ℝ)

lemma isRichCopy_def {r s : ℕ} (M : ℕ) (c : ℝ) (k : Fin r) (φ : LabelledFCopy G r s) :
    IsRichCopy G M c k φ =
      (IsNiceCopy G M φ ∧
        c * (#(niceCopiesWithSameLeaves G M φ) : ℝ) ≤
          (#((commonBranchLocus G (omitBranchLeaves φ k)).filter fun u ↦
            G.Adj (φ (.mid k)) u) : ℝ)) := rfl

lemma isRichCopy_iff {r s : ℕ} {M : ℕ} {c : ℝ} {k : Fin r} {φ : LabelledFCopy G r s} :
    IsRichCopy G M c k φ ↔
      IsNiceCopy G M φ ∧
        c * (#(niceCopiesWithSameLeaves G M φ) : ℝ) ≤
          (#((commonBranchLocus G (omitBranchLeaves φ k)).filter fun u ↦
            G.Adj (φ (.mid k)) u) : ℝ) := Iff.rfl

/-- Generalized `(c, k)`-richness for $T_{r,s,s'}$ (Section 3), where `φ` is a labelled copy of
$T_{r,s,s'}$ and `commonBranchLocusWithExtra` is used in place of `commonBranchLocus`. -/
def IsRichCopyWithExtra {r s s' : ℕ} (M : ℕ) (c : ℝ) (k : Fin r)
    (φ : LabelledTCopy G r s s') : Prop :=
  IsNiceTCopy G M φ ∧
    c * (#(niceTCopiesWithSameLeaves G M φ) : ℝ) ≤
      (#((commonBranchLocusWithExtra G (omitBranchLeavesT φ k) (extraLeaves φ)).filter fun u ↦
        G.Adj (φ (.mid k)) u) : ℝ)

lemma isRichCopyWithExtra_def {r s s' : ℕ} (M : ℕ) (c : ℝ) (k : Fin r)
    (φ : LabelledTCopy G r s s') :
    IsRichCopyWithExtra G M c k φ =
      (IsNiceTCopy G M φ ∧
        c * (#(niceTCopiesWithSameLeaves G M φ) : ℝ) ≤
          (#((commonBranchLocusWithExtra G (omitBranchLeavesT φ k) (extraLeaves φ)).filter
            fun u ↦ G.Adj (φ (.mid k)) u) : ℝ)) := rfl

lemma isRichCopyWithExtra_iff {r s s' : ℕ} {M : ℕ} {c : ℝ} {k : Fin r}
    {φ : LabelledTCopy G r s s'} :
    IsRichCopyWithExtra G M c k φ ↔
      IsNiceTCopy G M φ ∧
        c * (#(niceTCopiesWithSameLeaves G M φ) : ℝ) ≤
          (#((commonBranchLocusWithExtra G (omitBranchLeavesT φ k) (extraLeaves φ)).filter
            fun u ↦ G.Adj (φ (.mid k)) u) : ℝ) := Iff.rfl

end GraphPredicates

end Papers.arxiv_2203_03375
