module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory J. Clark, Felipe Thomaz, Andrew
   Stephen, "On the Effect of Data Dimensionality on Eigenvector Centrality", arXiv:2201.12034,
   https://arxiv.org/abs/2201.12034. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.CliqueShadow

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modified Octahedron, Co-Umbral Mates, and Opacity

Formalizes Section 5 of Clark, Thomaz, and Stephen, *"On the Effect of Data Dimensionality on
Eigenvector Centrality"* (`arXiv:2201.12034v1`), under standard Lean axioms.

## Main declarations

- **Vertices and hypergraphs on `Fin 7`**: `vP`, `vQ`, `vR`, `vS`, `vT`, `vB`, `vU`, `octaRed`,
  `octaBlueLiteral`, `octaBlueSwapped`, with `IsUniform 3` and `IsConnected` proofs.
- **Co-umbral mates & Erratum 4**: `not_areCoUmbralMates_octaRed_octaBlueLiteral`,
  `areCoUmbralMates_octaRed_octaBlueSwapped`.
- **Exact spectral rankings & umbral indices**: complete algebraic eigenvector orderings, exact
  `Hypergraph.spectralRankSet` decompositions for `octaRed`, `octaBlueSwapped`, and their common
  clique-shadow `∂* octaRed`, `umbralIndex_octaRed`, `isOpaque_octaRed`,
  `umbralIndex_octaBlueSwapped`, `isOpaque_octaBlueSwapped`, and `isOpaque_octaBlueLiteral`.

## Source correspondence

- Section 5: `octaRed`, `octaBlueLiteral`, `octaBlueSwapped`,
  `not_areCoUmbralMates_octaRed_octaBlueLiteral`, `areCoUmbralMates_octaRed_octaBlueSwapped`,
  `umbralIndex_octaRed`, `isOpaque_octaRed`, `umbralIndex_octaBlueSwapped`,
  `isOpaque_octaBlueSwapped`, `isOpaque_octaBlueLiteral`.

## Formalization Notes

- **Erratum 4 (Section 5, Equation (5) and Table 1)**: The literal edge list
  `O_B^{\mathrm{lit}} = {[t,p,r], [t,p,s], [b,p,q], [b,r,s], [u,p,q]}` (`octaBlueLiteral`) is
  not a co-umbral mate of `O_R` (`octaRed`): `p` and `r` co-occur in `1` edge of
  `octaBlueLiteral` versus `0` edges of `octaRed`
  (`not_areCoUmbralMates_octaRed_octaBlueLiteral`). Swapping `t ↔ b` in `O_R` (replacing
  `[t,p,r]` with `[t,q,r]`) gives `O_B^*` (`octaBlueSwapped`), which is a true co-umbral mate of
  `O_R` (`areCoUmbralMates_octaRed_octaBlueSwapped`) and matches the `t ↔ b` swapped eigenvector
  values and spectral rankings in Tables 1 and 2. Both `octaBlueSwapped` and `octaBlueLiteral`
  are nevertheless opaque (`isOpaque_octaBlueSwapped`, `isOpaque_octaBlueLiteral`).
-/

@[expose] public section

open scoped Finset Matrix Hypergraph

namespace Papers.arxiv_2201_12034

/-! ### Section 5.1: Modified octahedron hypergraphs and co-umbral mates -/

section OctaDefs

/-- Vertex `p` of the modified octahedron (`0 : Fin 7`). -/
abbrev vP : Fin 7 := 0
/-- Vertex `q` of the modified octahedron (`1 : Fin 7`). -/
abbrev vQ : Fin 7 := 1
/-- Vertex `r` of the modified octahedron (`2 : Fin 7`). -/
abbrev vR : Fin 7 := 2
/-- Vertex `s` of the modified octahedron (`3 : Fin 7`). -/
abbrev vS : Fin 7 := 3
/-- Top vertex `t` of the modified octahedron (`4 : Fin 7`). -/
abbrev vT : Fin 7 := 4
/-- Bottom vertex `b` of the modified octahedron (`5 : Fin 7`). -/
abbrev vB : Fin 7 := 5
/-- Pendant vertex `u` of the modified octahedron (`6 : Fin 7`). -/
abbrev vU : Fin 7 := 6

/-- The red modified octahedron `3`-graph `O_R` on `Fin 7`. -/
def octaRed : Hypergraph (Fin 7) where
  vertexSet := Set.univ
  edgeSet := {{vT, vP, vQ}, {vT, vR, vS}, {vB, vQ, vR}, {vB, vP, vS}, {vU, vP, vQ}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma octaRed_def :
    octaRed =
      { vertexSet := Set.univ
        edgeSet := {{vT, vP, vQ}, {vT, vR, vS}, {vB, vQ, vR}, {vB, vP, vS}, {vU, vP, vQ}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

@[simp] theorem octaRed_vertexSet : V(octaRed) = Set.univ := rfl

/-- The literal blue modified octahedron `3`-graph `O_B^{\mathrm{lit}}`. -/
def octaBlueLiteral : Hypergraph (Fin 7) where
  vertexSet := Set.univ
  edgeSet := {{vT, vP, vR}, {vT, vP, vS}, {vB, vP, vQ}, {vB, vR, vS}, {vU, vP, vQ}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma octaBlueLiteral_def :
    octaBlueLiteral =
      { vertexSet := Set.univ
        edgeSet := {{vT, vP, vR}, {vT, vP, vS}, {vB, vP, vQ}, {vB, vR, vS}, {vU, vP, vQ}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

@[simp] theorem octaBlueLiteral_vertexSet : V(octaBlueLiteral) = Set.univ := rfl

/-- The `t ↔ b`-swapped blue modified octahedron `3`-graph `O_B^*` on `Fin 7`. -/
def octaBlueSwapped : Hypergraph (Fin 7) where
  vertexSet := Set.univ
  edgeSet := {{vT, vQ, vR}, {vT, vP, vS}, {vB, vP, vQ}, {vB, vR, vS}, {vU, vP, vQ}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma octaBlueSwapped_def :
    octaBlueSwapped =
      { vertexSet := Set.univ
        edgeSet := {{vT, vQ, vR}, {vT, vP, vS}, {vB, vP, vQ}, {vB, vR, vS}, {vU, vP, vQ}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

@[simp] theorem octaBlueSwapped_vertexSet : V(octaBlueSwapped) = Set.univ := rfl

private lemma ncard_triple_eq_three {a b c : Fin 7} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set (Fin 7)).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]

/-- `octaRed` is a `3`-uniform hypergraph. -/
theorem octaRed_isUniform : octaRed.IsUniform 3 := by
  rintro e (rfl | rfl | rfl | rfl | rfl) <;>
    exact ⟨Set.toFinite _, ncard_triple_eq_three (by decide) (by decide) (by decide)⟩

/-- `octaBlueLiteral` is a `3`-uniform hypergraph. -/
theorem octaBlueLiteral_isUniform : octaBlueLiteral.IsUniform 3 := by
  rintro e (rfl | rfl | rfl | rfl | rfl) <;>
    exact ⟨Set.toFinite _, ncard_triple_eq_three (by decide) (by decide) (by decide)⟩

/-- `octaBlueSwapped` is a `3`-uniform hypergraph. -/
theorem octaBlueSwapped_isUniform : octaBlueSwapped.IsUniform 3 := by
  rintro e (rfl | rfl | rfl | rfl | rfl) <;>
    exact ⟨Set.toFinite _, ncard_triple_eq_three (by decide) (by decide) (by decide)⟩

private lemma isConnected_of_walk_to_vP {H : Hypergraph (Fin 7)} (hV : V(H) = Set.univ)
    (hto : ∀ x : Fin 7, Nonempty (H.Walk x vP)) : H.IsConnected := by
  rw [Hypergraph.isConnected_iff_exists_walk]
  refine ⟨hV ▸ Set.univ_nonempty, fun u _ v _ ↦ ?_⟩
  obtain ⟨w1⟩ := hto u
  obtain ⟨w2⟩ := hto v
  exact ⟨w1.append w2.reverse⟩

private lemma walk_single_vP {H : Hypergraph (Fin 7)} (e : Set (Fin 7)) (he : e ∈ E(H))
    (x : Fin 7) (hx : x ∈ e) (hp : vP ∈ e) (hne : x ≠ vP) : Nonempty (H.Walk x vP) :=
  ⟨Hypergraph.Walk.single e he hx hp hne⟩

/-- `octaRed` is connected. -/
theorem octaRed_isConnected : octaRed.IsConnected := by
  refine isConnected_of_walk_to_vP rfl fun x ↦ ?_
  fin_cases x
  · exact ⟨Hypergraph.Walk.nil (Set.mem_univ vP)⟩
  · exact walk_single_vP {vT, vP, vQ} (Or.inl rfl) vQ (by simp) (by simp) (by decide)
  · have h1 : octaRed.Walk vR vQ :=
      Hypergraph.Walk.single {vB, vQ, vR} (Or.inr (Or.inr (Or.inl rfl)))
        (by simp) (by simp) (by decide)
    have h2 : octaRed.Walk vQ vP :=
      Hypergraph.Walk.single {vT, vP, vQ} (Or.inl rfl) (by simp) (by simp) (by decide)
    exact ⟨h1.append h2⟩
  · exact walk_single_vP {vB, vP, vS} (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      vS (by simp) (by simp) (by decide)
  · exact walk_single_vP {vT, vP, vQ} (Or.inl rfl) vT (by simp) (by simp) (by decide)
  · exact walk_single_vP {vB, vP, vS} (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      vB (by simp) (by simp) (by decide)
  · exact walk_single_vP {vU, vP, vQ} (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      vU (by simp) (by simp) (by decide)

/-- `octaBlueLiteral` is connected. -/
theorem octaBlueLiteral_isConnected : octaBlueLiteral.IsConnected := by
  refine isConnected_of_walk_to_vP rfl fun x ↦ ?_
  fin_cases x
  · exact ⟨Hypergraph.Walk.nil (Set.mem_univ vP)⟩
  · exact walk_single_vP {vB, vP, vQ} (Or.inr (Or.inr (Or.inl rfl)))
      vQ (by simp) (by simp) (by decide)
  · exact walk_single_vP {vT, vP, vR} (Or.inl rfl) vR (by simp) (by simp) (by decide)
  · exact walk_single_vP {vT, vP, vS} (Or.inr (Or.inl rfl)) vS (by simp) (by simp) (by decide)
  · exact walk_single_vP {vT, vP, vR} (Or.inl rfl) vT (by simp) (by simp) (by decide)
  · exact walk_single_vP {vB, vP, vQ} (Or.inr (Or.inr (Or.inl rfl)))
      vB (by simp) (by simp) (by decide)
  · exact walk_single_vP {vU, vP, vQ} (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      vU (by simp) (by simp) (by decide)

/-- `octaBlueSwapped` is connected. -/
theorem octaBlueSwapped_isConnected : octaBlueSwapped.IsConnected := by
  refine isConnected_of_walk_to_vP rfl fun x ↦ ?_
  fin_cases x
  · exact ⟨Hypergraph.Walk.nil (Set.mem_univ vP)⟩
  · exact walk_single_vP {vB, vP, vQ} (Or.inr (Or.inr (Or.inl rfl)))
      vQ (by simp) (by simp) (by decide)
  · have h1 : octaBlueSwapped.Walk vR vQ :=
      Hypergraph.Walk.single {vT, vQ, vR} (Or.inl rfl) (by simp) (by simp) (by decide)
    have h2 : octaBlueSwapped.Walk vQ vP :=
      Hypergraph.Walk.single {vB, vP, vQ} (Or.inr (Or.inr (Or.inl rfl)))
        (by simp) (by simp) (by decide)
    exact ⟨h1.append h2⟩
  · exact walk_single_vP {vT, vP, vS} (Or.inr (Or.inl rfl)) vS (by simp) (by simp) (by decide)
  · exact walk_single_vP {vT, vP, vS} (Or.inr (Or.inl rfl)) vT (by simp) (by simp) (by decide)
  · exact walk_single_vP {vB, vP, vQ} (Or.inr (Or.inr (Or.inl rfl)))
      vB (by simp) (by simp) (by decide)
  · exact walk_single_vP {vU, vP, vQ} (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      vU (by simp) (by simp) (by decide)

private lemma octaRed_edgeFinset :
    octaRed.edgeFinset =
      {{vT, vP, vQ}, {vT, vR, vS}, {vB, vQ, vR}, {vB, vP, vS}, {vU, vP, vQ}} := by
  ext e
  simp only [Hypergraph.mem_edgeFinset, octaRed, Set.mem_insert_iff,
    Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  simp only [← Finset.coe_insert, ← Finset.coe_singleton, Finset.coe_inj]

private lemma octaBlueLiteral_edgeFinset :
    octaBlueLiteral.edgeFinset =
      {{vT, vP, vR}, {vT, vP, vS}, {vB, vP, vQ}, {vB, vR, vS}, {vU, vP, vQ}} := by
  ext e
  simp only [Hypergraph.mem_edgeFinset, octaBlueLiteral, Set.mem_insert_iff,
    Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  simp only [← Finset.coe_insert, ← Finset.coe_singleton, Finset.coe_inj]

private lemma octaBlueSwapped_edgeFinset :
    octaBlueSwapped.edgeFinset =
      {{vT, vQ, vR}, {vT, vP, vS}, {vB, vP, vQ}, {vB, vR, vS}, {vU, vP, vQ}} := by
  ext e
  simp only [Hypergraph.mem_edgeFinset, octaBlueSwapped, Set.mem_insert_iff,
    Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  simp only [← Finset.coe_insert, ← Finset.coe_singleton, Finset.coe_inj]

/-- The literal hypergraph `octaBlueLiteral` is not a co-umbral mate of `octaRed`, because
`octaRed.cooccurrenceMatrix vP vR = 0` whereas `octaBlueLiteral.cooccurrenceMatrix vP vR = 1`. -/
theorem not_areCoUmbralMates_octaRed_octaBlueLiteral :
    ¬ Hypergraph.AreCoUmbralMates octaRed octaBlueLiteral := by
  intro h
  have hcooc := congrFun (congrFun h.cooccurrenceMatrix_eq vP) vR
  rw [octaRed.cooccurrenceMatrix_apply_of_ne_card (by decide : vP ≠ vR),
    octaBlueLiteral.cooccurrenceMatrix_apply_of_ne_card (by decide : vP ≠ vR),
    octaRed_edgeFinset, octaBlueLiteral_edgeFinset] at hcooc
  exact absurd (Nat.cast_injective hcooc) (by decide)

private lemma pair_encard_eq_card_filter (H : Hypergraph (Fin 7)) (u v : Fin 7) :
    {e ∈ E(H) | u ∈ e ∧ v ∈ e}.encard =
      ((H.edgeFinset.filter fun e ↦ u ∈ e ∧ v ∈ e).card : ℕ∞) := by
  have hfin : {e ∈ E(H) | u ∈ e ∧ v ∈ e}.Finite :=
    (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).subset fun _ h ↦ h.1
  rw [← hfin.cast_ncard_eq, Set.ncard_eq_toFinset_card _ hfin]
  congr 1
  refine Finset.card_bij (fun e _ ↦ (Set.toFinite e).toFinset)
    (fun e he ↦ by
      obtain ⟨heE, hu, hv⟩ := (Set.Finite.mem_toFinset hfin).mp he
      exact Finset.mem_filter.mpr ⟨Hypergraph.mem_edgeFinset.mpr (by simpa using heE),
        by simpa using hu, by simpa using hv⟩)
    (fun _ _ _ _ h ↦ by simpa using congrArg (fun s : Finset (Fin 7) ↦ (s : Set (Fin 7))) h)
    (fun e he ↦ by
      simp only [Finset.mem_filter, Hypergraph.mem_edgeFinset] at he
      exact ⟨(e : Set (Fin 7)), (Set.Finite.mem_toFinset hfin).mpr ⟨he.1, he.2.1, he.2.2⟩,
        by simp⟩)

/-- `octaRed` (`O_R`) and `octaBlueSwapped` (`O_B^*`) are distinct hypergraphs with identical
clique-shadows `∂* octaRed = ∂* octaBlueSwapped`, hence co-umbral mates. -/
theorem areCoUmbralMates_octaRed_octaBlueSwapped :
    Hypergraph.AreCoUmbralMates octaRed octaBlueSwapped := by
  refine ⟨?_, ?_⟩
  · intro heq
    have hmem : ({vT, vP, vQ} : Set (Fin 7)) ∈ E(octaBlueSwapped) :=
      heq ▸ (Or.inl rfl : ({vT, vP, vQ} : Set (Fin 7)) ∈ E(octaRed))
    have hmem' : ({vT, vP, vQ} : Finset (Fin 7)) ∈ octaBlueSwapped.edgeFinset :=
      Hypergraph.mem_edgeFinset.mpr (by simpa using hmem)
    rw [octaBlueSwapped_edgeFinset] at hmem'
    exact absurd hmem' (by decide)
  · refine Graph.ext rfl fun ep u v ↦ ?_
    simp only [Hypergraph.cliqueShadow_isLink, pair_encard_eq_card_filter,
      octaRed_edgeFinset, octaBlueSwapped_edgeFinset]
    have hcard :
        Finset.card (({{vT, vP, vQ}, {vT, vR, vS}, {vB, vQ, vR}, {vB, vP, vS}, {vU, vP, vQ}} :
            Finset (Finset (Fin 7))).filter fun e ↦ u ∈ e ∧ v ∈ e) =
          Finset.card (({{vT, vQ, vR}, {vT, vP, vS}, {vB, vP, vQ}, {vB, vR, vS}, {vU, vP, vQ}} :
            Finset (Finset (Fin 7))).filter fun e ↦ u ∈ e ∧ v ∈ e) := by
      fin_cases u <;> fin_cases v <;> decide
    rw [hcard]

end OctaDefs

/-! ### Section 5.2: Spectral rankings and umbral indices of `O_R`, `O_B^*`, and `∂* O_R` -/

section OctaRedAndSwapped

private lemma incEdgeFinset_eq_filter {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (i : V) :
    H.incEdgeFinset i = H.edgeFinset.filter (i ∈ ·) := by
  classical ext e; simp

private lemma prod_erase_eq (f : Fin 7 → ℝ) (e : Finset (Fin 7)) (i a b : Fin 7)
    {inst : DecidableEq (Fin 7)}
    (hmem : ∀ x : Fin 7, x ∈ e ↔ x = i ∨ x = a ∨ x = b)
    (hia : i ≠ a := by decide) (hib : i ≠ b := by decide) (hab : a ≠ b := by decide) :
    (∏ v ∈ @Finset.erase (Fin 7) inst e i, f v) = f a * f b := by
  have he : @Finset.erase (Fin 7) inst e i = {a, b} := by
    ext x
    simp only [@Finset.mem_erase _ inst, hmem, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl⟩
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hia.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hib.symm, Or.inr (Or.inr rfl)⟩
  rw [he, Finset.prod_pair hab]

private lemma eigeneq_one (H : Hypergraph (Fin 7)) (hU : H.IsUniform 3) (i : Fin 7)
    (e₁ : Finset (Fin 7)) (hinc : H.incEdgeFinset i = {e₁}) (a₁ b₁ : Fin 7)
    (hm1 : ∀ x : Fin 7, x ∈ e₁ ↔ x = i ∨ x = a₁ ∨ x = b₁)
    (h1a : i ≠ a₁ := by decide) (h1b : i ≠ b₁ := by decide) (h1ab : a₁ ≠ b₁ := by decide) :
    H.spectralRadius 3 * H.principalEigenvec 3 i ^ 2 =
      H.principalEigenvec 3 a₁ * H.principalEigenvec 3 b₁ := by
  have h := H.spectralRadius_mul_principalEigenvec_pow (by decide : 2 ≤ 3) hU i
  rw [hinc, Finset.sum_singleton, prod_erase_eq _ e₁ i a₁ b₁ hm1 h1a h1b h1ab] at h
  simpa using h

private lemma eigeneq_two (H : Hypergraph (Fin 7)) (hU : H.IsUniform 3) (i : Fin 7)
    (e₁ e₂ : Finset (Fin 7)) (hne : e₁ ≠ e₂) (hinc : H.incEdgeFinset i = {e₁, e₂})
    (a₁ b₁ a₂ b₂ : Fin 7)
    (hm1 : ∀ x : Fin 7, x ∈ e₁ ↔ x = i ∨ x = a₁ ∨ x = b₁)
    (hm2 : ∀ x : Fin 7, x ∈ e₂ ↔ x = i ∨ x = a₂ ∨ x = b₂)
    (h1a : i ≠ a₁ := by decide) (h1b : i ≠ b₁ := by decide) (h1ab : a₁ ≠ b₁ := by decide)
    (h2a : i ≠ a₂ := by decide) (h2b : i ≠ b₂ := by decide) (h2ab : a₂ ≠ b₂ := by decide) :
    H.spectralRadius 3 * H.principalEigenvec 3 i ^ 2 =
      H.principalEigenvec 3 a₁ * H.principalEigenvec 3 b₁ +
      H.principalEigenvec 3 a₂ * H.principalEigenvec 3 b₂ := by
  have h := H.spectralRadius_mul_principalEigenvec_pow (by decide : 2 ≤ 3) hU i
  rw [hinc, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton,
    prod_erase_eq _ e₁ i a₁ b₁ hm1 h1a h1b h1ab,
    prod_erase_eq _ e₂ i a₂ b₂ hm2 h2a h2b h2ab] at h
  simpa using h

private lemma cooccurrenceMatrix_apply_eq_card (H : Hypergraph (Fin 7)) (u v : Fin 7) :
    H.cooccurrenceMatrix u v =
      if u = v then 0 else ((H.edgeFinset.filter fun e ↦ u ∈ e ∧ v ∈ e).card : ℝ) := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [H.cooccurrenceMatrix_apply_of_ne_card huv, ite_eq_right huv]

private lemma cooc_val_of_card (H : Hypergraph (Fin 7)) (E₀ : Finset (Finset (Fin 7)))
    (hE : H.edgeFinset = E₀) (u v : Fin 7) (n : ℕ)
    (hn : (if u = v then 0 else (E₀.filter fun e ↦ u ∈ e ∧ v ∈ e).card) = n) :
    H.cooccurrenceMatrix u v = (n : ℝ) := by
  rw [cooccurrenceMatrix_apply_eq_card, hE, ← hn]
  split_ifs <;> simp

private lemma shadow_row_eq (H : Hypergraph (Fin 7)) (hV : V(H) = Set.univ)
    (hConn : H.IsConnected) (E₀ : Finset (Finset (Fin 7))) (hE : H.edgeFinset = E₀)
    (u : Fin 7) (c0 c1 c2 c3 c4 c5 c6 : ℕ)
    (hc : ∀ v : Fin 7, (if u = v then 0 else (E₀.filter fun e ↦ u ∈ e ∧ v ∈ e).card) =
      ![c0, c1, c2, c3, c4, c5, c6] v) :
    H.shadowSpectralRadius * H.shadowPrincipalVec u =
      c0 * H.shadowPrincipalVec 0 + c1 * H.shadowPrincipalVec 1 +
      c2 * H.shadowPrincipalVec 2 + c3 * H.shadowPrincipalVec 3 +
      c4 * H.shadowPrincipalVec 4 + c5 * H.shadowPrincipalVec 5 +
      c6 * H.shadowPrincipalVec 6 := by
  have heig := H.cooccurrenceMatrix_mulVec_shadowPrincipalVec hV hConn
  have hrow : (∑ v : Fin 7, H.cooccurrenceMatrix u v * H.shadowPrincipalVec v) =
      H.shadowSpectralRadius * H.shadowPrincipalVec u := by
    simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun heig u
  have hv : ∀ v : Fin 7, H.cooccurrenceMatrix u v = (![c0, c1, c2, c3, c4, c5, c6] v : ℝ) :=
    fun v ↦ cooc_val_of_card H E₀ hE u v (![c0, c1, c2, c3, c4, c5, c6] v) (hc v)
  rw [Fin.sum_univ_seven, hv 0, hv 1, hv 2, hv 3, hv 4, hv 5, hv 6] at hrow
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hrow
  linarith

private abbrev sigmaRed : Equiv.Perm (Fin 7) :=
  Equiv.swap vP vQ * Equiv.swap vR vS

private lemma set_image_perm_triple (σ : Equiv.Perm (Fin 7)) (a b c d e f : Fin 7)
    (h : ({a, b, c} : Finset (Fin 7)).image σ = {d, e, f}) :
    σ '' ({a, b, c} : Set (Fin 7)) = {d, e, f} := by
  have h1 : (({a, b, c} : Finset (Fin 7)) : Set (Fin 7)) = {a, b, c} := by simp
  have h2 : (({d, e, f} : Finset (Fin 7)) : Set (Fin 7)) = {d, e, f} := by simp
  rw [← h1, ← Finset.coe_image, h, h2]

private lemma perm_invol_set (σ : Equiv.Perm (Fin 7)) (hinv : ∀ x : Fin 7, σ (σ x) = x)
    (e : Set (Fin 7)) : σ '' (σ '' e) = e := by
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [hinv z]
    exact hz
  · intro hx
    exact ⟨σ x, ⟨x, hx, rfl⟩, hinv x⟩

private lemma perm_mem_edgeSet_of_invol (σ : Equiv.Perm (Fin 7))
    (H₁ H₂ : Hypergraph (Fin 7)) (hinv : ∀ x : Fin 7, σ (σ x) = x)
    (h12 : ∀ s ∈ E(H₁), σ '' s ∈ E(H₂)) (h21 : ∀ s ∈ E(H₂), σ '' s ∈ E(H₁))
    (e : Set (Fin 7)) : σ '' e ∈ E(H₂) ↔ e ∈ E(H₁) :=
  ⟨fun h ↦ by rw [← perm_invol_set σ hinv e]; exact h21 _ h, h12 e⟩

private lemma sigmaRed_mem_edgeSet (e : Set (Fin 7)) :
    sigmaRed '' e ∈ E(octaRed) ↔ e ∈ E(octaRed) := by
  have hfwd : ∀ s ∈ E(octaRed), sigmaRed '' s ∈ E(octaRed) := by
    rintro s (rfl | rfl | rfl | rfl | rfl)
    · rw [set_image_perm_triple sigmaRed vT vP vQ vT vP vQ (by decide)]; exact Or.inl rfl
    · rw [set_image_perm_triple sigmaRed vT vR vS vT vR vS (by decide)]; exact Or.inr (Or.inl rfl)
    · rw [set_image_perm_triple sigmaRed vB vQ vR vB vP vS (by decide)]
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rw [set_image_perm_triple sigmaRed vB vP vS vB vQ vR (by decide)]
      exact Or.inr (Or.inr (Or.inl rfl))
    · rw [set_image_perm_triple sigmaRed vU vP vQ vU vP vQ (by decide)]
      exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  exact perm_mem_edgeSet_of_invol sigmaRed octaRed octaRed (by decide) hfwd hfwd e

/-- Automorphism symmetry of `octaRed.principalEigenvec 3`: `y vQ = y vP`. -/
theorem octaRed_principalEigenvec_vQ :
    octaRed.principalEigenvec 3 vQ = octaRed.principalEigenvec 3 vP := by
  have h := octaRed.principalEigenvec_comp_perm (by decide : 2 ≤ 3) rfl
    octaRed_isUniform octaRed_isConnected sigmaRed sigmaRed_mem_edgeSet vP
  have hsig : sigmaRed vP = vQ := by decide
  rwa [hsig] at h

/-- Automorphism symmetry of `octaRed.principalEigenvec 3`: `y vS = y vR`. -/
theorem octaRed_principalEigenvec_vS :
    octaRed.principalEigenvec 3 vS = octaRed.principalEigenvec 3 vR := by
  have h := octaRed.principalEigenvec_comp_perm (by decide : 2 ≤ 3) rfl
    octaRed_isUniform octaRed_isConnected sigmaRed sigmaRed_mem_edgeSet vR
  have hsig : sigmaRed vR = vS := by decide
  rwa [hsig] at h

/-- Exact hypergraph eigenequations for `octaRed.principalEigenvec 3`. -/
theorem octaRed_eigenequations :
    let y := octaRed.principalEigenvec 3
    let ρ := octaRed.spectralRadius 3
    ρ * y vP ^ 2 = y vP * (y vT + y vU) + y vB * y vR ∧
    ρ * y vT ^ 2 = y vP ^ 2 + y vR ^ 2 ∧
    ρ * y vB ^ 2 = 2 * y vP * y vR ∧
    ρ * y vR ^ 2 = y vT * y vR + y vB * y vP ∧
    ρ * y vU ^ 2 = y vP ^ 2 := by
  intro y ρ
  have hq : y vQ = y vP := octaRed_principalEigenvec_vQ
  have hs : y vS = y vR := octaRed_principalEigenvec_vS
  have hP := octaRed.spectralRadius_mul_principalEigenvec_pow
    (by decide : 2 ≤ 3) octaRed_isUniform vP
  have hincP : octaRed.incEdgeFinset vP = {{vT, vP, vQ}, {vB, vP, vS}, {vU, vP, vQ}} := by
    rw [incEdgeFinset_eq_filter, octaRed_edgeFinset]; decide
  rw [hincP, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    prod_erase_eq y {vT, vP, vQ} vP vT vQ (fun x ↦ by fin_cases x <;> decide),
    prod_erase_eq y {vB, vP, vS} vP vB vS (fun x ↦ by fin_cases x <;> decide),
    prod_erase_eq y {vU, vP, vQ} vP vU vQ (fun x ↦ by fin_cases x <;> decide)] at hP
  change ρ * y vP ^ 2 = y vT * y vQ + (y vB * y vS + y vU * y vQ) at hP
  have hT := eigeneq_two octaRed octaRed_isUniform vT {vT, vP, vQ} {vT, vR, vS} (by decide)
    (by rw [incEdgeFinset_eq_filter, octaRed_edgeFinset]; decide) vP vQ vR vS
    (fun x ↦ by fin_cases x <;> decide) (fun x ↦ by fin_cases x <;> decide)
  have hB := eigeneq_two octaRed octaRed_isUniform vB {vB, vQ, vR} {vB, vP, vS} (by decide)
    (by rw [incEdgeFinset_eq_filter, octaRed_edgeFinset]; decide) vQ vR vP vS
    (fun x ↦ by fin_cases x <;> decide) (fun x ↦ by fin_cases x <;> decide)
  have hR := eigeneq_two octaRed octaRed_isUniform vR {vT, vR, vS} {vB, vQ, vR} (by decide)
    (by rw [incEdgeFinset_eq_filter, octaRed_edgeFinset]; decide) vT vS vB vQ
    (fun x ↦ by fin_cases x <;> decide) (fun x ↦ by fin_cases x <;> decide)
  have hU := eigeneq_one octaRed octaRed_isUniform vU {vU, vP, vQ}
    (by rw [incEdgeFinset_eq_filter, octaRed_edgeFinset]; decide) vP vQ
    (fun x ↦ by fin_cases x <;> decide)
  have hq' := octaRed_principalEigenvec_vQ
  have hs' := octaRed_principalEigenvec_vS
  rw [hq, hs] at hP
  rw [hq', hs'] at hT hB hR
  rw [hq'] at hU
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Strict ordering of the principal eigenvector entries of `octaRed`:
`y vU < y vR < y vB < y vT < y vP`. -/
theorem octaRed_principalEigenvec_chain :
    let y := octaRed.principalEigenvec 3
    y vU < y vR ∧ y vR < y vB ∧ y vB < y vT ∧ y vT < y vP := by
  intro y
  set ρ := octaRed.spectralRadius 3
  have hy_pos : ∀ v : Fin 7, 0 < y v :=
    octaRed.principalEigenvec_pos (by decide : 2 ≤ 3) rfl octaRed_isUniform octaRed_isConnected
  have hρ_pos : 0 < ρ :=
    octaRed.spectralRadius_pos_of_isConnected (by decide : 2 ≤ 3) rfl octaRed_isUniform
      octaRed_isConnected
  have hp := hy_pos vP
  have hr := hy_pos vR
  have ht := hy_pos vT
  have hb := hy_pos vB
  have hu := hy_pos vU
  obtain ⟨eP, eT, eB, eR, eU⟩ := octaRed_eigenequations
  change ρ * y vP ^ 2 = y vP * (y vT + y vU) + y vB * y vR at eP
  change ρ * y vT ^ 2 = y vP ^ 2 + y vR ^ 2 at eT
  change ρ * y vB ^ 2 = 2 * y vP * y vR at eB
  change ρ * y vR ^ 2 = y vT * y vR + y vB * y vP at eR
  change ρ * y vU ^ 2 = y vP ^ 2 at eU
  have hpr_ne : y vP ≠ y vR := by
    intro hpr
    have h0 : ρ * (y vP ^ 2 - y vR ^ 2) =
        (y vP - y vR) * (y vT - y vB) + y vP * y vU := by linarith
    rw [hpr] at h0
    have hru : 0 < y vR * y vU := mul_pos hr hu
    linarith
  have hbt : y vB < y vT := by
    have hdiff : ρ * (y vT ^ 2 - y vB ^ 2) = (y vP - y vR) ^ 2 := by linarith
    have hsq : 0 < (y vP - y vR) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hpr_ne)
    have htb2 : y vB ^ 2 < y vT ^ 2 := by nlinarith only [hdiff, hsq, hρ_pos]
    exact lt_of_pow_lt_pow_left₀ 2 ht.le htb2
  have hρ_gt_one : 1 < ρ := by
    by_contra hle; push Not at hle
    have hpu : y vP ≤ y vU :=
      le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hu.le (by nlinarith only [eU, hle, hu])
    have hstrict : y vP * y vU < ρ * y vP ^ 2 := by
      nlinarith only [eP, mul_pos hp ht, mul_pos hb hr]
    nlinarith only [hstrict, hle, hpu, hp]
  have hrp : y vR < y vP := by
    by_contra hle; push Not at hle
    have hrp_lt : y vP < y vR := lt_of_le_of_ne hle hpr_ne
    have h1 : ρ * (y vR ^ 2 - y vP ^ 2) < (y vR - y vP) * y vT := by
      have hid : ρ * (y vR ^ 2 - y vP ^ 2) =
          (y vR - y vP) * y vT - (y vR - y vP) * y vB - y vP * y vU := by linarith
      nlinarith only [hid, mul_pos (sub_pos.mpr hrp_lt) hb, mul_pos hp hu]
    have h2 : ρ * (y vR + y vP) < y vT := by
      have hid : ρ * (y vR ^ 2 - y vP ^ 2) = (y vR - y vP) * (ρ * (y vR + y vP)) := by ring
      rw [hid] at h1
      exact lt_of_mul_lt_mul_left h1 (sub_pos.mpr hrp_lt).le
    have h3 : (y vR + y vP) ^ 2 < (ρ * (y vR + y vP)) ^ 2 :=
      sq_lt_sq' (by nlinarith only [hr, hp, hρ_pos])
        (lt_mul_of_one_lt_left (add_pos hr hp) hρ_gt_one)
    have h4 : (ρ * (y vR + y vP)) ^ 2 < y vT ^ 2 :=
      sq_lt_sq' (by nlinarith only [hρ_pos, hr, hp, ht]) h2
    have h5 : y vT ^ 2 < ρ * y vT ^ 2 := lt_mul_of_one_lt_left (sq_pos_of_pos ht) hρ_gt_one
    nlinarith only [eT, h3, h4, h5, mul_pos hp hr]
  have hrb : y vR < y vB := by
    by_contra hle; push Not at hle
    have hρ_gt_two : 2 < ρ :=
      lt_of_mul_lt_mul_right (by nlinarith only [eB, hrp, hle, hb]) (sq_pos_of_pos hb).le
    have h2p : 2 * y vP ≤ ρ * y vB :=
      le_of_mul_le_mul_right (by nlinarith only [eB, hle, hp]) hb
    have htp : ρ * y vR ≤ y vT + y vP :=
      le_of_mul_le_mul_right (by nlinarith only [eR, hle, hp]) hr
    have hpt : y vP ≤ y vT := by nlinarith only [h2p, htp, hle, hρ_pos]
    have hrt2 : y vR ^ 2 < y vT ^ 2 := sq_lt_sq' (by linarith) (hrp.trans_le hpt)
    have hpt2 : y vP ^ 2 ≤ y vT ^ 2 := sq_le_sq' (by linarith) hpt
    have hlt2 : ρ < 2 := lt_of_mul_lt_mul_right (by linarith) (sq_pos_of_pos ht).le
    linarith
  have htp : y vT < y vP := by
    by_contra hle; push Not at hle
    have hid : ρ * (y vP ^ 2 - y vT ^ 2) =
        y vP * (y vT - y vP) + y vR * (y vB - y vR) + y vP * y vU := by linarith
    have hpos : 0 < ρ * (y vP ^ 2 - y vT ^ 2) := by
      nlinarith only [hid, mul_nonneg hp.le (sub_nonneg.mpr hle),
        mul_pos hr (sub_pos.mpr hrb), mul_pos hp hu]
    have hlt2 : y vT ^ 2 < y vP ^ 2 := by nlinarith only [hpos, hρ_pos]
    exact absurd (lt_of_pow_lt_pow_left₀ 2 hp.le hlt2) (not_lt_of_ge hle)
  have hur : y vU < y vR := by
    have hρ_gt_two : 2 < ρ := by
      have h1 : 2 * y vR ^ 2 < ρ * y vR ^ 2 := by
        nlinarith only [eR, hbt, hrb, hrp, hr]
      exact lt_of_mul_lt_mul_right h1 (sq_pos_of_pos hr).le
    suffices h2r : y vP ^ 2 < 2 * y vR ^ 2 by
      have hlt : ρ * y vU ^ 2 < ρ * y vR ^ 2 := by nlinarith only [eU, h2r, hρ_gt_two, hr]
      have hlt2 : y vU ^ 2 < y vR ^ 2 := lt_of_mul_lt_mul_left hlt hρ_pos.le
      exact lt_of_pow_lt_pow_left₀ 2 hr.le hlt2
    by_contra hle
    push Not at hle
    set s := y vR / y vP
    have hs_pos : 0 < s := div_pos hr hp
    have hs_sq : 2 * s ^ 2 ≤ 1 := by
      dsimp only [s]
      rw [div_pow, mul_div_assoc', div_le_one (sq_pos_of_pos hp)]
      exact hle
    have hs_lt : s < 3 / 4 := by
      have hlt : s ^ 2 < (3 / 4) ^ 2 := by linarith
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hlt
    set A := Real.sqrt (1 + s ^ 2)
    set B := Real.sqrt (2 * s)
    set R := Real.sqrt ρ
    have hR_pos : 0 < R := Real.sqrt_pos.mpr hρ_pos
    have hR_sq : R ^ 2 = ρ := Real.sq_sqrt hρ_pos.le
    have hA_sq : A ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
    have hB_sq : B ^ 2 = 2 * s := Real.sq_sqrt (by positivity)
    have hA_gt : 1 < A := by
      have hsq : 1 ^ 2 < A ^ 2 := by rw [hA_sq]; nlinarith only [hs_pos]
      exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq
    have hA_lt : A < 4 / 3 := by
      have hsq : A ^ 2 < (4 / 3) ^ 2 := by rw [hA_sq]; linarith
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    have hsB_lt : s * B < 1 := by
      have hsB_nn : 0 ≤ s * B := mul_nonneg hs_pos.le (Real.sqrt_nonneg _)
      have hsq : (s * B) ^ 2 < 1 ^ 2 := by
        calc (s * B) ^ 2 = s ^ 2 * B ^ 2 := by ring
          _ = s * (2 * s ^ 2) := by rw [hB_sq]; ring
          _ ≤ s * 1 := by nlinarith only [hs_sq, hs_pos]
          _ < 1 ^ 2 := by linarith
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    have hRt : R * y vT = y vP * A := by
      have h1 : (R * y vT) ^ 2 = (y vP * A) ^ 2 := by
        calc (R * y vT) ^ 2 = ρ * y vT ^ 2 := by rw [← hR_sq]; ring
          _ = y vP ^ 2 * (1 + s ^ 2) := by rw [eT]; dsimp only [s]; field_simp [hp.ne']
          _ = (y vP * A) ^ 2 := by rw [← hA_sq]; ring
      nlinarith only [h1, mul_nonneg hR_pos.le ht.le,
        mul_nonneg hp.le (Real.sqrt_nonneg (1 + s ^ 2))]
    have hRb : R * y vB = y vP * B := by
      have h1 : (R * y vB) ^ 2 = (y vP * B) ^ 2 := by
        calc (R * y vB) ^ 2 = ρ * y vB ^ 2 := by rw [← hR_sq]; ring
          _ = y vP ^ 2 * (2 * s) := by rw [eB]; dsimp only [s]; field_simp [hp.ne']
          _ = (y vP * B) ^ 2 := by rw [← hB_sq]; ring
      nlinarith only [h1, mul_nonneg hR_pos.le hb.le,
        mul_nonneg hp.le (Real.sqrt_nonneg (2 * s))]
    have hRu : R * y vU = y vP := by
      have h1 : (R * y vU) ^ 2 = y vP ^ 2 := by rw [mul_pow, hR_sq, eU]
      nlinarith only [h1, mul_nonneg hR_pos.le hu.le, hp]
    have hyR_eq : y vR = s * y vP := by dsimp only [s]; field_simp [hp.ne']
    have hP_cub : ρ * R * y vP ^ 2 = y vP ^ 2 * (A + 1 + s * B) := by
      calc ρ * R * y vP ^ 2 = R * (ρ * y vP ^ 2) := by ring
        _ = y vP * (R * y vT) + y vP * (R * y vU) + y vR * (R * y vB) := by rw [eP]; ring
        _ = y vP ^ 2 * (A + 1 + s * B) := by rw [hRt, hRu, hRb, hyR_eq]; ring
    have hR_cub : ρ * R * y vR ^ 2 = y vP ^ 2 * (s * A + B) := by
      calc ρ * R * y vR ^ 2 = R * (ρ * y vR ^ 2) := by ring
        _ = y vR * (R * y vT) + y vP * (R * y vB) := by rw [eR]; ring
        _ = y vP ^ 2 * (s * A + B) := by rw [hRt, hRb, hyR_eq]; ring
    have hrel : s ^ 2 * (A + 1 + s * B) = s * A + B := by
      have h1 : y vP ^ 2 * (s ^ 2 * (A + 1 + s * B)) = y vP ^ 2 * (s * A + B) := by
        calc y vP ^ 2 * (s ^ 2 * (A + 1 + s * B))
            = s ^ 2 * (y vP ^ 2 * (A + 1 + s * B)) := by ring
          _ = ρ * R * (s * y vP) ^ 2 := by rw [← hP_cub]; ring
          _ = ρ * R * y vR ^ 2 := by rw [hyR_eq]
          _ = y vP ^ 2 * (s * A + B) := hR_cub
      exact mul_left_cancel₀ (sq_pos_of_pos hp).ne' h1
    have hineq : s + B < (10 / 3) * s ^ 2 := by
      have h1 : s + B < s * A + B := by nlinarith only [hA_gt, hs_pos]
      have hA1 : A + 1 + s * B < 10 / 3 := by linarith
      have h2 : s ^ 2 * (A + 1 + s * B) < s ^ 2 * (10 / 3) :=
        mul_lt_mul_of_pos_left hA1 (sq_pos_of_pos hs_pos)
      linarith
    have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
    have hsub_pos : 0 < (10 / 3) * s ^ 2 - s := by linarith
    have hsq_lt : B ^ 2 < ((10 / 3) * s ^ 2 - s) ^ 2 :=
      sq_lt_sq' (by linarith) (by linarith)
    rw [hB_sq] at hsq_lt
    have hpoly : 2 < s * ((10 / 3) * s - 1) ^ 2 := by
      have hid : ((10 / 3) * s ^ 2 - s) ^ 2 = s * (s * ((10 / 3) * s - 1) ^ 2) := by ring
      rw [hid, mul_comm 2 s] at hsq_lt
      exact lt_of_mul_lt_mul_left hsq_lt hs_pos.le
    have hbound : s * ((10 / 3) * s - 1) ^ 2 < 27 / 16 := by
      have hfac : 0 < (10 / 3) * s - 1 := by nlinarith only [hsub_pos, hs_pos]
      have hfac_lt : (10 / 3) * s - 1 < 3 / 2 := by linarith
      have hsq_fac : ((10 / 3) * s - 1) ^ 2 < (3 / 2) ^ 2 :=
        sq_lt_sq' (by linarith) hfac_lt
      nlinarith only [hsq_fac, hs_pos, hs_lt]
    linarith
  exact ⟨hur, hrb, hbt, htp⟩

private lemma spectralRank_of_strictAnti {V : Type*} [Fintype V] (w : V → ℝ)
    {n : ℕ} (f : Fin n → ℝ) (hf : StrictAnti f)
    (hmem : ∀ c : ℝ, (∃ u : V, w u = c) ↔ ∃ j : Fin n, f j = c)
    (i : Fin n) (u : V) (hu : w u = f i) :
    Hypergraph.spectralRank w u = i.val + 1 := by
  classical
  rw [Hypergraph.spectralRank_def, hu]
  have him : Finset.univ.image w = Finset.univ.image f := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact hmem c
  rw [him, Finset.filter_image, Finset.card_image_of_injective _ hf.injective]
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ f i < f j) =
      Finset.univ.filter fun j : Fin n ↦ j.val < i.val := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf.lt_iff_gt, Fin.lt_def]
  rw [hfilt]
  have hrange : (Finset.univ.filter fun j : Fin n ↦ j.val < i.val).map
      ⟨Fin.val, Fin.val_injective⟩ = Finset.range i.val := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hm
      exact ⟨⟨m, hm.trans i.isLt⟩, hm, rfl⟩
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hrange, Finset.card_range]

private lemma spectralRank_of_five_levels {V : Type*} [Fintype V] (w : V → ℝ)
    {c₁ c₂ c₃ c₄ c₅ : ℝ} (h54 : c₅ < c₄) (h43 : c₄ < c₃) (h32 : c₃ < c₂) (h21 : c₂ < c₁)
    (hmem : ∀ c : ℝ, (∃ u : V, w u = c) ↔ c = c₁ ∨ c = c₂ ∨ c = c₃ ∨ c = c₄ ∨ c = c₅) :
    (∀ u, w u = c₁ → Hypergraph.spectralRank w u = 1) ∧
    (∀ u, w u = c₂ → Hypergraph.spectralRank w u = 2) ∧
    (∀ u, w u = c₃ → Hypergraph.spectralRank w u = 3) ∧
    (∀ u, w u = c₄ → Hypergraph.spectralRank w u = 4) ∧
    (∀ u, w u = c₅ → Hypergraph.spectralRank w u = 5) := by
  let f : Fin 5 → ℝ := ![c₁, c₂, c₃, c₄, c₅]
  have hf : StrictAnti f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢ <;> linarith
  have hmem' : ∀ c : ℝ, (∃ u : V, w u = c) ↔ ∃ j : Fin 5, f j = c := fun c ↦ by
    rw [hmem c]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
    · rintro ⟨j, rfl⟩
      fin_cases j <;> simp [f]
  exact ⟨fun u hu ↦ spectralRank_of_strictAnti w f hf hmem' 0 u hu,
    fun u hu ↦ spectralRank_of_strictAnti w f hf hmem' 1 u hu,
    fun u hu ↦ spectralRank_of_strictAnti w f hf hmem' 2 u hu,
    fun u hu ↦ spectralRank_of_strictAnti w f hf hmem' 3 u hu,
    fun u hu ↦ spectralRank_of_strictAnti w f hf hmem' 4 u hu⟩

private lemma spectralRank_of_four_levels {V : Type*} [Fintype V] (w : V → ℝ)
    {d₁ d₂ d₃ d₄ : ℝ} (h43 : d₄ < d₃) (h32 : d₃ < d₂) (h21 : d₂ < d₁)
    (hmem : ∀ c : ℝ, (∃ u : V, w u = c) ↔ c = d₁ ∨ c = d₂ ∨ c = d₃ ∨ c = d₄) :
    (∀ u, w u = d₁ → Hypergraph.spectralRank w u = 1) ∧
    (∀ u, w u = d₂ → Hypergraph.spectralRank w u = 2) ∧
    (∀ u, w u = d₃ → Hypergraph.spectralRank w u = 3) ∧
    (∀ u, w u = d₄ → Hypergraph.spectralRank w u = 4) := by
  let f : Fin 4 → ℝ := ![d₁, d₂, d₃, d₄]
  have hf : StrictAnti f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢ <;> linarith
  have hmem' : ∀ c : ℝ, (∃ u : V, w u = c) ↔ ∃ j : Fin 4, f j = c := fun c ↦ by
    rw [hmem c]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · rintro ⟨j, rfl⟩
      fin_cases j <;> simp [f]
  exact ⟨fun u hu ↦ spectralRank_of_strictAnti w f hf hmem' 0 u hu,
    fun u hu ↦ spectralRank_of_strictAnti w f hf hmem' 1 u hu,
    fun u hu ↦ spectralRank_of_strictAnti w f hf hmem' 2 u hu,
    fun u hu ↦ spectralRank_of_strictAnti w f hf hmem' 3 u hu⟩

/-- Exact spectral rank sets of `octaRed.principalEigenvec 3`. -/
theorem octaRed_spectralRankSets :
    let y := octaRed.principalEigenvec 3
    Hypergraph.spectralRankSet y 1 = {vP, vQ} ∧
    Hypergraph.spectralRankSet y 2 = {vT} ∧
    Hypergraph.spectralRankSet y 3 = {vB} ∧
    Hypergraph.spectralRankSet y 4 = {vR, vS} ∧
    Hypergraph.spectralRankSet y 5 = {vU} := by
  intro y
  obtain ⟨hur, hrb, hbt, htp⟩ := octaRed_principalEigenvec_chain
  have hq : y vQ = y vP := octaRed_principalEigenvec_vQ
  have hs : y vS = y vR := octaRed_principalEigenvec_vS
  have him : ∀ c : ℝ, (∃ x : Fin 7, y x = c) ↔
      c = y vP ∨ c = y vT ∨ c = y vB ∨ c = y vR ∨ c = y vU := by
    intro c
    constructor
    · rintro ⟨x, rfl⟩
      fin_cases x <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hq, hs] <;> tauto
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨vP, rfl⟩
      · exact ⟨vT, rfl⟩
      · exact ⟨vB, rfl⟩
      · exact ⟨vR, rfl⟩
      · exact ⟨vU, rfl⟩
  obtain ⟨r1, r2, r3, r4, r5⟩ := spectralRank_of_five_levels y hur hrb hbt htp him
  have hrP : Hypergraph.spectralRank y vP = 1 := r1 vP rfl
  have hrQ : Hypergraph.spectralRank y vQ = 1 := r1 vQ hq
  have hrT : Hypergraph.spectralRank y vT = 2 := r2 vT rfl
  have hrB : Hypergraph.spectralRank y vB = 3 := r3 vB rfl
  have hrR : Hypergraph.spectralRank y vR = 4 := r4 vR rfl
  have hrS : Hypergraph.spectralRank y vS = 4 := r4 vS hs
  have hrU : Hypergraph.spectralRank y vU = 5 := r5 vU rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext u
    simp only [Hypergraph.mem_spectralRankSet_iff, Finset.mem_insert, Finset.mem_singleton]
    fin_cases u <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hrP, hrQ, hrR, hrS, hrT, hrB, hrU] <;>
      decide

private abbrev tauSwapTB : Equiv.Perm (Fin 7) :=
  Equiv.swap vT vB

private lemma cooccurrenceMatrix_eq_iff_card (H : Hypergraph (Fin 7)) (u₁ v₁ u₂ v₂ : Fin 7) :
    H.cooccurrenceMatrix u₁ v₁ = H.cooccurrenceMatrix u₂ v₂ ↔
      (if u₁ = v₁ then 0 else (H.edgeFinset.filter fun e ↦ u₁ ∈ e ∧ v₁ ∈ e).card) =
      (if u₂ = v₂ then 0 else (H.edgeFinset.filter fun e ↦ u₂ ∈ e ∧ v₂ ∈ e).card) := by
  rw [cooccurrenceMatrix_apply_eq_card, cooccurrenceMatrix_apply_eq_card]
  by_cases h1 : u₁ = v₁ <;> by_cases h2 : u₂ = v₂
  · simp [h1, h2]
  · simp only [h1, ↓reduceIte, h2]
    rw [eq_comm (a := (0 : ℝ)), eq_comm (a := 0), Nat.cast_eq_zero]
  · simp [h1, h2]
  · simp [h1, h2]

private lemma octaRed_cooc_sigmaRed (u v : Fin 7) :
    octaRed.cooccurrenceMatrix (sigmaRed u) (sigmaRed v) = octaRed.cooccurrenceMatrix u v := by
  rw [cooccurrenceMatrix_eq_iff_card, octaRed_edgeFinset]
  fin_cases u <;> fin_cases v <;> decide

private lemma octaRed_cooc_tauSwapTB (u v : Fin 7) :
    octaRed.cooccurrenceMatrix (tauSwapTB u) (tauSwapTB v) = octaRed.cooccurrenceMatrix u v := by
  rw [cooccurrenceMatrix_eq_iff_card, octaRed_edgeFinset]
  fin_cases u <;> fin_cases v <;> decide

/-- Automorphism symmetries of `octaRed.shadowPrincipalVec`:
`x vQ = x vP`, `x vS = x vR`, and `x vB = x vT`. -/
theorem octaRed_shadowPrincipalVec_symm :
    let x := octaRed.shadowPrincipalVec
    x vQ = x vP ∧ x vS = x vR ∧ x vB = x vT := by
  intro x
  refine ⟨?_, ?_, ?_⟩
  · have h := octaRed.shadowPrincipalVec_comp_perm rfl octaRed_isConnected
      sigmaRed octaRed_cooc_sigmaRed vP
    have hsig : sigmaRed vP = vQ := by decide
    rwa [hsig] at h
  · have h := octaRed.shadowPrincipalVec_comp_perm rfl octaRed_isConnected
      sigmaRed octaRed_cooc_sigmaRed vR
    have hsig : sigmaRed vR = vS := by decide
    rwa [hsig] at h
  · have h := octaRed.shadowPrincipalVec_comp_perm rfl octaRed_isConnected
      tauSwapTB octaRed_cooc_tauSwapTB vT
    have htau : tauSwapTB vT = vB := by decide
    rwa [htau] at h

/-- Exact Perron eigenequations for `∂* octaRed`. -/
theorem octaRed_shadow_eigenequations :
    let x := octaRed.shadowPrincipalVec
    let lam := octaRed.shadowSpectralRadius
    lam * x vU = 2 * x vP ∧
    lam * x vT = 2 * x vP + 2 * x vR ∧
    lam * x vR = x vR + 2 * x vT + x vP ∧
    lam * x vP = 2 * x vP + 2 * x vT + x vR + x vU := by
  intro x lam
  obtain ⟨hxQ, hxS, hxB⟩ := octaRed_shadowPrincipalVec_symm
  have hU := shadow_row_eq octaRed rfl octaRed_isConnected _ octaRed_edgeFinset
    vU 1 1 0 0 0 0 0 fun v ↦ by fin_cases v <;> decide
  have hT := shadow_row_eq octaRed rfl octaRed_isConnected _ octaRed_edgeFinset
    vT 1 1 1 1 0 0 0 fun v ↦ by fin_cases v <;> decide
  have hR := shadow_row_eq octaRed rfl octaRed_isConnected _ octaRed_edgeFinset
    vR 0 1 0 1 1 1 0 fun v ↦ by fin_cases v <;> decide
  have hP := shadow_row_eq octaRed rfl octaRed_isConnected _ octaRed_edgeFinset
    vP 0 2 0 1 1 1 1 fun v ↦ by fin_cases v <;> decide
  dsimp only [vP, vQ, vR, vS, vT, vB, vU] at hxQ hxS hxB hU hT hR hP ⊢
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul,
    zero_add, add_zero] at hU hT hR hP
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Strict ordering of the clique-shadow Perron eigenvector entries of `∂* octaRed`:
`x vU < x vR < x vT < x vP`. -/
theorem octaRed_shadowPrincipalVec_chain :
    let x := octaRed.shadowPrincipalVec
    x vU < x vR ∧ x vR < x vT ∧ x vT < x vP := by
  intro x
  set lam := octaRed.shadowSpectralRadius
  have hx_pos : ∀ v : Fin 7, 0 < x v :=
    octaRed.shadowPrincipalVec_pos rfl octaRed_isConnected
  have hp := hx_pos vP; have hr := hx_pos vR
  have ht := hx_pos vT; have hu := hx_pos vU
  obtain ⟨eU, eT, eR, eP⟩ := octaRed_shadow_eigenequations
  change lam * x vU = 2 * x vP at eU
  change lam * x vT = 2 * x vP + 2 * x vR at eT
  change lam * x vR = x vR + 2 * x vT + x vP at eR
  change lam * x vP = 2 * x vP + 2 * x vT + x vR + x vU at eP
  have hlam_gt_two : 2 < lam := by
    have hsq : 4 * x vT < lam ^ 2 * x vT := by
      calc 4 * x vT < 2 * (lam * x vP) + 2 * (lam * x vR) := by linarith
        _ = lam * (2 * x vP + 2 * x vR) := by ring
        _ = lam ^ 2 * x vT := by rw [← eT]; ring
    have hlt2 : (2 : ℝ) ^ 2 < lam ^ 2 := by linarith [lt_of_mul_lt_mul_right hsq ht.le]
    exact lt_of_pow_lt_pow_left₀ 2
      (octaRed.shadowSpectralRadius_pos rfl octaRed_isConnected).le hlt2
  have hrelTR : (lam + 1) * (x vT - x vR) = x vP - x vT := by linarith
  have htp : x vT < x vP := by
    have hsub : lam * x vP - lam * x vT = (x vT - x vR) + x vT + x vU := by linarith
    have hmul : (lam * (lam + 1) - 1) * (x vP - x vT) = (lam + 1) * (x vT + x vU) := by
      calc (lam * (lam + 1) - 1) * (x vP - x vT)
          = (lam + 1) * (lam * x vP - lam * x vT) - (x vP - x vT) := by ring
        _ = (lam + 1) * (x vT - x vR) - (x vP - x vT) + (lam + 1) * (x vT + x vU) := by
          rw [hsub]; ring
        _ = (lam + 1) * (x vT + x vU) := by rw [hrelTR]; ring
    nlinarith only [hmul, show 0 < lam * (lam + 1) - 1 by nlinarith only [hlam_gt_two],
      show 0 < (lam + 1) * (x vT + x vU) by nlinarith only [hlam_gt_two, ht, hu]]
  have hrt : x vR < x vT := by
    nlinarith only [show 0 < (lam + 1) * (x vT - x vR) by linarith, hlam_gt_two]
  have hlam_lt_six : lam < 6 := by
    by_contra hle; push Not at hle
    have h1 : lam ^ 2 * x vP < (5 * lam + 2) * x vP := by
      calc lam ^ 2 * x vP = lam * (lam * x vP) := by ring
        _ = 2 * lam * x vP + 2 * lam * x vT + lam * x vR + lam * x vU := by rw [eP]; ring
        _ < 2 * lam * x vP + 2 * lam * x vP + lam * x vP + 2 * x vP := by
          nlinarith only [htp, hrt, eU, hlam_gt_two]
        _ = (5 * lam + 2) * x vP := by ring
    nlinarith only [show lam ^ 2 < 5 * lam + 2 by nlinarith only [h1, hp], hle]
  have hur : x vU < x vR := by
    have hR_eq : (lam ^ 2 - lam - 4) * x vR = (lam + 4) * x vP := by
      calc (lam ^ 2 - lam - 4) * x vR = lam * (lam * x vR) - lam * x vR - 4 * x vR := by ring
        _ = lam * (x vR + 2 * x vT + x vP) - lam * x vR - 4 * x vR := by rw [eR]
        _ = 2 * (lam * x vT) + lam * x vP - 4 * x vR := by ring
        _ = (lam + 4) * x vP := by rw [eT]; ring
    have hcoeff_pos : 0 < lam ^ 2 - lam - 4 :=
      by nlinarith only [hR_eq, show 0 < (lam + 4) * x vP by nlinarith only [hlam_gt_two, hp], hr]
    have hdiff : 2 * (lam ^ 2 - lam - 4) * (x vR - x vU) = (8 + 6 * lam - lam ^ 2) * x vU := by
      calc 2 * (lam ^ 2 - lam - 4) * (x vR - x vU)
          = 2 * ((lam ^ 2 - lam - 4) * x vR) - 2 * (lam ^ 2 - lam - 4) * x vU := by ring
        _ = (lam + 4) * (2 * x vP) - 2 * (lam ^ 2 - lam - 4) * x vU := by rw [hR_eq]; ring
        _ = (lam + 4) * (lam * x vU) - 2 * (lam ^ 2 - lam - 4) * x vU := by rw [eU]
        _ = (8 + 6 * lam - lam ^ 2) * x vU := by ring
    have hquad_pos : 0 < 8 + 6 * lam - lam ^ 2 := by
      have hid : 8 + 6 * lam - lam ^ 2 = (lam + 1) * (6 - lam) + lam + 2 := by ring
      nlinarith only [hid, hlam_gt_two, hlam_lt_six]
    nlinarith only [hdiff, hcoeff_pos, hquad_pos, hu]
  exact ⟨hur, hrt, htp⟩

/-- Exact spectral rank sets of `∂* octaRed = ∂* octaBlueSwapped`. -/
theorem octaRed_shadowSpectralRankSets :
    let x := octaRed.shadowPrincipalVec
    Hypergraph.spectralRankSet x 1 = {vP, vQ} ∧
    Hypergraph.spectralRankSet x 2 = {vT, vB} ∧
    Hypergraph.spectralRankSet x 3 = {vR, vS} ∧
    Hypergraph.spectralRankSet x 4 = {vU} ∧
    Hypergraph.spectralRankSet x 5 = ∅ := by
  intro x
  obtain ⟨hur, hrt, htp⟩ := octaRed_shadowPrincipalVec_chain
  obtain ⟨hxQ, hxS, hxB⟩ := octaRed_shadowPrincipalVec_symm
  change x vQ = x vP at hxQ; change x vS = x vR at hxS; change x vB = x vT at hxB
  have him : ∀ c : ℝ, (∃ u : Fin 7, x u = c) ↔
      c = x vP ∨ c = x vT ∨ c = x vR ∨ c = x vU := by
    intro c
    constructor
    · rintro ⟨u, rfl⟩
      fin_cases u <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hxQ, hxS, hxB] <;> tauto
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨vP, rfl⟩, ⟨vT, rfl⟩, ⟨vR, rfl⟩, ⟨vU, rfl⟩]
  obtain ⟨r1, r2, r3, r4⟩ := spectralRank_of_four_levels x hur hrt htp him
  have hrP : Hypergraph.spectralRank x vP = 1 := r1 vP rfl
  have hrQ : Hypergraph.spectralRank x vQ = 1 := r1 vQ hxQ
  have hrT : Hypergraph.spectralRank x vT = 2 := r2 vT rfl
  have hrB : Hypergraph.spectralRank x vB = 2 := r2 vB hxB
  have hrR : Hypergraph.spectralRank x vR = 3 := r3 vR rfl
  have hrS : Hypergraph.spectralRank x vS = 3 := r3 vS hxS
  have hrU : Hypergraph.spectralRank x vU = 4 := r4 vU rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext u
    simp only [Hypergraph.mem_spectralRankSet_iff, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty]
    fin_cases u <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hrP, hrQ, hrR, hrS, hrT, hrB, hrU] <;>
      decide

/-- The umbral index of `octaRed` is `2`: rank-1 vertices `{vP, vQ}` agree with `∂* octaRed`,
while rank-2 vertices differ (`{vT}` vs `{vT, vB}`). -/
theorem umbralIndex_octaRed : octaRed.umbralIndex 3 = 2 := by
  rw [octaRed.umbralIndex_eq_iff 3 (by decide : 1 ≤ 2)]
  obtain ⟨hy1, hy2, -, -, -⟩ := octaRed_spectralRankSets
  obtain ⟨hx1, hx2, -, -, -⟩ := octaRed_shadowSpectralRankSets
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl
    · simp
    · exact hy1.trans hx1.symm
  · rw [hy2, hx2]
    intro heq
    have hmem : vB ∈ ({vT} : Finset (Fin 7)) := heq ▸ (by simp)
    exact absurd hmem (by decide)

/-- `octaRed` (`O_R`) is opaque. -/
theorem isOpaque_octaRed : octaRed.IsOpaque 3 := by
  rw [octaRed.isOpaque_iff_umbralIndex_pos 3, umbralIndex_octaRed]
  decide

private lemma tauSwapTB_mem_edgeSet (e : Set (Fin 7)) :
    tauSwapTB '' e ∈ E(octaBlueSwapped) ↔ e ∈ E(octaRed) := by
  have hfwd : ∀ s ∈ E(octaRed), tauSwapTB '' s ∈ E(octaBlueSwapped) := by
    rintro s (rfl | rfl | rfl | rfl | rfl)
    · rw [set_image_perm_triple tauSwapTB vT vP vQ vB vP vQ (by decide)]
      exact Or.inr (Or.inr (Or.inl rfl))
    · rw [set_image_perm_triple tauSwapTB vT vR vS vB vR vS (by decide)]
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rw [set_image_perm_triple tauSwapTB vB vQ vR vT vQ vR (by decide)]; exact Or.inl rfl
    · rw [set_image_perm_triple tauSwapTB vB vP vS vT vP vS (by decide)]; exact Or.inr (Or.inl rfl)
    · rw [set_image_perm_triple tauSwapTB vU vP vQ vU vP vQ (by decide)]
      exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hrev : ∀ s ∈ E(octaBlueSwapped), tauSwapTB '' s ∈ E(octaRed) := by
    rintro s (rfl | rfl | rfl | rfl | rfl)
    · rw [set_image_perm_triple tauSwapTB vT vQ vR vB vQ vR (by decide)]
      exact Or.inr (Or.inr (Or.inl rfl))
    · rw [set_image_perm_triple tauSwapTB vT vP vS vB vP vS (by decide)]
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rw [set_image_perm_triple tauSwapTB vB vP vQ vT vP vQ (by decide)]; exact Or.inl rfl
    · rw [set_image_perm_triple tauSwapTB vB vR vS vT vR vS (by decide)]; exact Or.inr (Or.inl rfl)
    · rw [set_image_perm_triple tauSwapTB vU vP vQ vU vP vQ (by decide)]
      exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  exact perm_mem_edgeSet_of_invol tauSwapTB octaRed octaBlueSwapped (by decide) hfwd hrev e

/-- Principal eigenvector transport between `octaRed` and `octaBlueSwapped` under `vT ↔ vB`. -/
theorem octaBlueSwapped_principalEigenvec_eq (v : Fin 7) :
    octaBlueSwapped.principalEigenvec 3 v =
      octaRed.principalEigenvec 3 (Equiv.swap vT vB v) := by
  let y := octaRed.principalEigenvec 3
  let z : Fin 7 → ℝ := fun u ↦ y (tauSwapTB u)
  have hy_sph := octaRed.principalEigenvec_mem_unitSphereNonneg (by decide : 2 ≤ 3)
  have hz_sph : z ∈ Hypermatrix.unitSphereNonneg 3 (Fin 7) :=
    ⟨fun u ↦ hy_sph.1 (tauSwapTB u),
      (Fintype.sum_equiv tauSwapTB (fun u ↦ y (tauSwapTB u) ^ 3) (fun u ↦ y u ^ 3)
        fun _ ↦ rfl).trans hy_sph.2⟩
  have hz_pos : z ∈ Hypermatrix.posOrthant (Fin 7) := fun u ↦
    octaRed.principalEigenvec_pos (by decide : 2 ≤ 3) rfl octaRed_isUniform octaRed_isConnected
      (tauSwapTB u)
  have hadj : ∀ m : Fin 3 → Fin 7,
      octaBlueSwapped.adjTensor 3 m = octaRed.adjTensor 3 (tauSwapTB ∘ m) := fun m ↦ by
    classical
    rw [Hypergraph.adjTensor_apply, Hypergraph.adjTensor_apply, Set.range_comp,
      ← tauSwapTB_mem_edgeSet (tauSwapTB '' Set.range m),
      perm_invol_set tauSwapTB (by decide)]
  have hz_eig : (octaBlueSwapped.adjTensor 3).IsEigenvector (octaRed.spectralRadius 3) z := by
    have hy0 := (octaRed.isEigenvector_principalEigenvec (by decide : 2 ≤ 3)).1
    change y ≠ 0 at hy0
    refine ⟨fun hz0 ↦ hy0 (funext fun u ↦ by simpa [z] using congrFun hz0 (tauSwapTB.symm u)),
      funext fun u ↦ ?_⟩
    have hcon := congrFun
      (octaRed.isEigenvector_principalEigenvec (by decide : 2 ≤ 3)).2 (tauSwapTB u)
    simp only [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply,
      Hypermatrix.contract_apply_succ] at hcon ⊢
    refine (Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ tauSwapTB)
      (fun t ↦ octaBlueSwapped.adjTensor 3 (Fin.cons u t) * ∏ j : Fin 2, z (t j))
      (fun t ↦ octaRed.adjTensor 3 (Fin.cons (tauSwapTB u) t) * ∏ j : Fin 2, y (t j))
      fun t ↦ ?_).trans hcon
    have hcons : Fin.cons (tauSwapTB u) ((Equiv.piCongrRight fun _ ↦ tauSwapTB) t) =
        tauSwapTB ∘ Fin.cons u t := by
      ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
    rw [hcons, hadj]
    rfl
  exact (congrFun (octaBlueSwapped.eq_principalEigenvec_of_isEigenvector (by decide : 2 ≤ 3) rfl
    octaBlueSwapped_isUniform octaBlueSwapped_isConnected hz_sph hz_pos hz_eig) v).symm

/-- Exact spectral rank sets of `octaBlueSwapped.principalEigenvec 3`. -/
theorem octaBlueSwapped_spectralRankSets :
    let y := octaBlueSwapped.principalEigenvec 3
    Hypergraph.spectralRankSet y 1 = {vP, vQ} ∧
    Hypergraph.spectralRankSet y 2 = {vB} ∧
    Hypergraph.spectralRankSet y 3 = {vT} ∧
    Hypergraph.spectralRankSet y 4 = {vR, vS} ∧
    Hypergraph.spectralRankSet y 5 = {vU} := by
  intro y
  have htr : ∀ v : Fin 7, y v = octaRed.principalEigenvec 3 (Equiv.swap vT vB v) :=
    octaBlueSwapped_principalEigenvec_eq
  obtain ⟨hur, hrb, hbt, htp⟩ := octaRed_principalEigenvec_chain
  have hsP : Equiv.swap vT vB vP = vP := by decide
  have hsQ : Equiv.swap vT vB vQ = vQ := by decide
  have hsR : Equiv.swap vT vB vR = vR := by decide
  have hsS : Equiv.swap vT vB vS = vS := by decide
  have hsT : Equiv.swap vT vB vT = vB := by decide
  have hsB : Equiv.swap vT vB vB = vT := by decide
  have hsU : Equiv.swap vT vB vU = vU := by decide
  have hq : y vQ = y vP := by
    rw [htr vQ, htr vP, hsQ, hsP, octaRed_principalEigenvec_vQ]
  have hs : y vS = y vR := by
    rw [htr vS, htr vR, hsS, hsR, octaRed_principalEigenvec_vS]
  have hchain : y vU < y vR ∧ y vR < y vT ∧ y vT < y vB ∧ y vB < y vP := by
    rw [htr vU, htr vR, htr vT, htr vB, htr vP, hsU, hsR, hsT, hsB, hsP]
    exact ⟨hur, hrb, hbt, htp⟩
  have him : ∀ c : ℝ, (∃ x : Fin 7, y x = c) ↔
      c = y vP ∨ c = y vB ∨ c = y vT ∨ c = y vR ∨ c = y vU := by
    intro c
    constructor
    · rintro ⟨x, rfl⟩
      fin_cases x <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hq, hs] <;> tauto
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨vP, rfl⟩
      · exact ⟨vB, rfl⟩
      · exact ⟨vT, rfl⟩
      · exact ⟨vR, rfl⟩
      · exact ⟨vU, rfl⟩
  obtain ⟨r1, r2, r3, r4, r5⟩ :=
    spectralRank_of_five_levels y hchain.1 hchain.2.1 hchain.2.2.1 hchain.2.2.2 him
  have hrP : Hypergraph.spectralRank y vP = 1 := r1 vP rfl
  have hrQ : Hypergraph.spectralRank y vQ = 1 := r1 vQ hq
  have hrB : Hypergraph.spectralRank y vB = 2 := r2 vB rfl
  have hrT : Hypergraph.spectralRank y vT = 3 := r3 vT rfl
  have hrR : Hypergraph.spectralRank y vR = 4 := r4 vR rfl
  have hrS : Hypergraph.spectralRank y vS = 4 := r4 vS hs
  have hrU : Hypergraph.spectralRank y vU = 5 := r5 vU rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext u
    simp only [Hypergraph.mem_spectralRankSet_iff, Finset.mem_insert, Finset.mem_singleton]
    fin_cases u <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hrP, hrQ, hrR, hrS, hrT, hrB, hrU] <;>
      decide

/-- The umbral index of `octaBlueSwapped` (`O_B^*`) is `2`. -/
theorem umbralIndex_octaBlueSwapped : octaBlueSwapped.umbralIndex 3 = 2 := by
  have hsh : octaBlueSwapped.shadowPrincipalVec = octaRed.shadowPrincipalVec := by
    rw [Hypergraph.shadowPrincipalVec_def, Hypergraph.shadowPrincipalVec_def,
      areCoUmbralMates_octaRed_octaBlueSwapped.cooccurrenceMatrix_eq]
  rw [octaBlueSwapped.umbralIndex_eq_iff 3 (by decide : 1 ≤ 2), hsh]
  obtain ⟨hy1, hy2, -, -, -⟩ := octaBlueSwapped_spectralRankSets
  obtain ⟨hx1, hx2, -, -, -⟩ := octaRed_shadowSpectralRankSets
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl
    · simp
    · exact hy1.trans hx1.symm
  · rw [hy2, hx2]
    intro heq
    have hmem : vT ∈ ({vB} : Finset (Fin 7)) := heq ▸ (by simp)
    exact absurd hmem (by decide)

/-- `octaBlueSwapped` (`O_B^*`) is opaque. -/
theorem isOpaque_octaBlueSwapped : octaBlueSwapped.IsOpaque 3 := by
  rw [octaBlueSwapped.isOpaque_iff_umbralIndex_pos 3, umbralIndex_octaBlueSwapped]
  decide

end OctaRedAndSwapped

/-! ### Section 5.3: Opacity of `O_B^{\mathrm{lit}}` -/

section OctaBlueLiteral

private abbrev sigmaBlue : Equiv.Perm (Fin 7) :=
  Equiv.swap vR vS

private lemma sigmaBlue_mem_edgeSet (e : Set (Fin 7)) :
    sigmaBlue '' e ∈ E(octaBlueLiteral) ↔ e ∈ E(octaBlueLiteral) := by
  have hfwd : ∀ s ∈ E(octaBlueLiteral), sigmaBlue '' s ∈ E(octaBlueLiteral) := by
    rintro s (rfl | rfl | rfl | rfl | rfl)
    · rw [set_image_perm_triple sigmaBlue vT vP vR vT vP vS (by decide)]; exact Or.inr (Or.inl rfl)
    · rw [set_image_perm_triple sigmaBlue vT vP vS vT vP vR (by decide)]; exact Or.inl rfl
    · rw [set_image_perm_triple sigmaBlue vB vP vQ vB vP vQ (by decide)]
      exact Or.inr (Or.inr (Or.inl rfl))
    · rw [set_image_perm_triple sigmaBlue vB vR vS vB vR vS (by decide)]
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rw [set_image_perm_triple sigmaBlue vU vP vQ vU vP vQ (by decide)]
      exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  exact perm_mem_edgeSet_of_invol sigmaBlue octaBlueLiteral octaBlueLiteral (by decide) hfwd hfwd e

/-- Automorphism symmetry of `octaBlueLiteral.principalEigenvec 3`: `y vS = y vR`. -/
theorem octaBlueLiteral_principalEigenvec_vS :
    octaBlueLiteral.principalEigenvec 3 vS = octaBlueLiteral.principalEigenvec 3 vR := by
  have h := octaBlueLiteral.principalEigenvec_comp_perm (by decide : 2 ≤ 3) rfl
    octaBlueLiteral_isUniform octaBlueLiteral_isConnected sigmaBlue sigmaBlue_mem_edgeSet vR
  have hsig : sigmaBlue vR = vS := by decide
  rwa [hsig] at h

/-- Hypergraph eigenequations for `octaBlueLiteral.principalEigenvec 3`. -/
theorem octaBlueLiteral_eigenequations :
    let y := octaBlueLiteral.principalEigenvec 3
    let ρ := octaBlueLiteral.spectralRadius 3
    ρ * y vP ^ 2 = 2 * y vT * y vR + (y vB + y vU) * y vQ ∧
    ρ * y vQ ^ 2 = (y vB + y vU) * y vP ∧
    ρ * y vR ^ 2 = y vT * y vP + y vB * y vR ∧
    ρ * y vT ^ 2 = 2 * y vP * y vR ∧
    ρ * y vB ^ 2 = y vP * y vQ + y vR ^ 2 ∧
    ρ * y vU ^ 2 = y vP * y vQ := by
  intro y ρ
  have hs : y vS = y vR := octaBlueLiteral_principalEigenvec_vS
  have hP := octaBlueLiteral.spectralRadius_mul_principalEigenvec_pow
    (by decide : 2 ≤ 3) octaBlueLiteral_isUniform vP
  have hincP : octaBlueLiteral.incEdgeFinset vP =
      {{vT, vP, vR}, {vT, vP, vS}, {vB, vP, vQ}, {vU, vP, vQ}} := by
    rw [incEdgeFinset_eq_filter, octaBlueLiteral_edgeFinset]; decide
  rw [hincP, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    prod_erase_eq y {vT, vP, vR} vP vT vR (fun x ↦ by fin_cases x <;> decide),
    prod_erase_eq y {vT, vP, vS} vP vT vS (fun x ↦ by fin_cases x <;> decide),
    prod_erase_eq y {vB, vP, vQ} vP vB vQ (fun x ↦ by fin_cases x <;> decide),
    prod_erase_eq y {vU, vP, vQ} vP vU vQ (fun x ↦ by fin_cases x <;> decide)] at hP
  change ρ * y vP ^ 2 = y vT * y vR + (y vT * y vS + (y vB * y vQ + y vU * y vQ)) at hP
  have hQ := eigeneq_two octaBlueLiteral octaBlueLiteral_isUniform vQ {vB, vP, vQ} {vU, vP, vQ}
    (by decide) (by rw [incEdgeFinset_eq_filter, octaBlueLiteral_edgeFinset]; decide)
    vB vP vU vP (fun x ↦ by fin_cases x <;> decide) (fun x ↦ by fin_cases x <;> decide)
  have hR := eigeneq_two octaBlueLiteral octaBlueLiteral_isUniform vR {vT, vP, vR} {vB, vR, vS}
    (by decide) (by rw [incEdgeFinset_eq_filter, octaBlueLiteral_edgeFinset]; decide)
    vT vP vB vS (fun x ↦ by fin_cases x <;> decide) (fun x ↦ by fin_cases x <;> decide)
  have hT := eigeneq_two octaBlueLiteral octaBlueLiteral_isUniform vT {vT, vP, vR} {vT, vP, vS}
    (by decide) (by rw [incEdgeFinset_eq_filter, octaBlueLiteral_edgeFinset]; decide)
    vP vR vP vS (fun x ↦ by fin_cases x <;> decide) (fun x ↦ by fin_cases x <;> decide)
  have hB := eigeneq_two octaBlueLiteral octaBlueLiteral_isUniform vB {vB, vP, vQ} {vB, vR, vS}
    (by decide) (by rw [incEdgeFinset_eq_filter, octaBlueLiteral_edgeFinset]; decide)
    vP vQ vR vS (fun x ↦ by fin_cases x <;> decide) (fun x ↦ by fin_cases x <;> decide)
  have hU := eigeneq_one octaBlueLiteral octaBlueLiteral_isUniform vU {vU, vP, vQ}
    (by rw [incEdgeFinset_eq_filter, octaBlueLiteral_edgeFinset]; decide) vP vQ
    (fun x ↦ by fin_cases x <;> decide)
  have hs' := octaBlueLiteral_principalEigenvec_vS
  rw [hs] at hP
  rw [hs'] at hR hT hB
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma octaBlueLiteral_yQ_lt_yR :
    octaBlueLiteral.principalEigenvec 3 vQ < octaBlueLiteral.principalEigenvec 3 vR := by
  set y := octaBlueLiteral.principalEigenvec 3
  set ρ := octaBlueLiteral.spectralRadius 3
  have hy_pos : ∀ v : Fin 7, 0 < y v :=
    octaBlueLiteral.principalEigenvec_pos (by decide : 2 ≤ 3) rfl
      octaBlueLiteral_isUniform octaBlueLiteral_isConnected
  have hρ_pos : 0 < ρ :=
    octaBlueLiteral.spectralRadius_pos_of_isConnected (by decide : 2 ≤ 3) rfl
      octaBlueLiteral_isUniform octaBlueLiteral_isConnected
  have hp := hy_pos vP
  obtain ⟨eP, eQ, eR, eT, eB, eU⟩ := octaBlueLiteral_eigenequations
  set q := y vQ / y vP
  set r := y vR / y vP
  set t := y vT / y vP
  set b := y vB / y vP
  set u := y vU / y vP
  have hq : 0 < q := div_pos (hy_pos vQ) hp
  have hr : 0 < r := div_pos (hy_pos vR) hp
  have ht : 0 < t := div_pos (hy_pos vT) hp
  have hb : 0 < b := div_pos (hy_pos vB) hp
  have hu : 0 < u := div_pos (hy_pos vU) hp
  have h1 : ρ = 2 * t * r + (b + u) * q := by
    dsimp only [q, r, t, b, u]; field_simp [hp.ne']; linarith [eP]
  have h2 : ρ * q ^ 2 = b + u := by dsimp only [q, b, u]; field_simp [hp.ne']; linarith [eQ]
  have h3 : ρ * r ^ 2 = t + b * r := by dsimp only [r, t, b]; field_simp [hp.ne']; linarith [eR]
  have h4 : ρ * t ^ 2 = 2 * r := by dsimp only [t, r]; field_simp [hp.ne']; linarith [eT]
  have h5 : ρ * b ^ 2 = q + r ^ 2 := by dsimp only [b, q, r]; field_simp [hp.ne']; linarith [eB]
  have h6 : ρ * u ^ 2 = q := by dsimp only [u, q]; field_simp [hp.ne']; linarith [eU]
  have hq_lt_one : q < 1 := by
    by_contra hle; push Not at hle
    have hlt2 : ρ * q ^ 2 < ρ := by
      calc ρ * q ^ 2 = (b + u) * 1 := by rw [h2]; ring
        _ ≤ (b + u) * q := mul_le_mul_of_nonneg_left hle (by positivity)
        _ < 2 * t * r + (b + u) * q := by
          linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) ht) hr]
        _ = ρ := h1.symm
    have hq2 : q ^ 2 < 1 := by nlinarith only [hlt2, hρ_pos]
    nlinarith only [hq2, hle]
  have hρ_gt_two : 2 < ρ := by
    by_contra hle; push Not at hle
    have hr3 : 1 < 4 * r ^ 3 := by
      have ht_lt : t < 2 * r ^ 2 := by nlinarith only [h3, hle, hb, hr]
      have hgt : t ^ 2 < 4 * r ^ 4 := by nlinarith only [ht_lt, ht, hr]
      have hmul : 2 * r < 8 * r ^ 4 := by nlinarith only [h4, hle, hgt]
      have hpos : 0 < 2 * r * (4 * r ^ 3 - 1) := by linarith
      nlinarith only [hpos, hr]
    have htr_gt : 1 < 2 * t * r := by
      have hsq : r ≤ t ^ 2 := by nlinarith only [h4, hle]
      have hpow : (1 : ℝ) ^ 6 < (2 * t * r) ^ 6 := by
        calc (1 : ℝ) ^ 6 = 1 := by norm_num
          _ < (4 * r ^ 3) ^ 3 := one_lt_pow₀ hr3 (by decide)
          _ = 64 * r ^ 3 * r ^ 6 := by ring
          _ ≤ 64 * (t ^ 2) ^ 3 * r ^ 6 := by gcongr
          _ = (2 * t * r) ^ 6 := by ring
      exact lt_of_pow_lt_pow_left₀ 6 (by positivity) hpow
    have hu_lt_b : u < b :=
      lt_of_pow_lt_pow_left₀ 2 hb.le (by nlinarith only [h5, h6, hρ_pos, hr])
    have hq3 : 1 < 2 * q ^ 3 := by
      have huq : 2 * u < 2 * q ^ 2 := by nlinarith only [h2, hle, hu_lt_b]
      have hsq : 4 * u ^ 2 < 4 * q ^ 4 := by nlinarith only [huq, hu, hq]
      have hmul : 2 * q < 4 * q ^ 4 := by nlinarith only [h6, hle, hsq]
      have hpos : 0 < 2 * q * (2 * q ^ 3 - 1) := by linarith
      nlinarith only [hpos, hq]
    have huq_gt : 1 < 2 * u * q := by
      have hq_le : q ≤ 2 * u ^ 2 := by nlinarith only [h6, hle]
      have hpow : (1 : ℝ) ^ 6 < (2 * u * q) ^ 6 := by
        calc (1 : ℝ) ^ 6 = 1 := by norm_num
          _ < (2 * q ^ 3) ^ 3 := one_lt_pow₀ hq3 (by decide)
          _ = 8 * q ^ 3 * q ^ 6 := by ring
          _ ≤ 8 * (2 * u ^ 2) ^ 3 * q ^ 6 := by gcongr
          _ = (2 * u * q) ^ 6 := by ring
      exact lt_of_pow_lt_pow_left₀ 6 (by positivity) hpow
    have hbuq : 1 < (b + u) * q := by nlinarith only [hu_lt_b, huq_gt, hq]
    linarith
  suffices hrq : q < r by rw [div_lt_div_iff_of_pos_right hp] at hrq; exact hrq
  by_contra hle; push Not at hle
  have hcub : ρ ^ 3 * (1 - q ^ 3) ^ 2 = 8 * r ^ 3 := by
    have h1q : ρ * (1 - q ^ 3) = 2 * t * r := by
      calc ρ * (1 - q ^ 3) = ρ - (ρ * q ^ 2) * q := by ring
        _ = 2 * t * r := by rw [h2, h1]; ring
    calc ρ ^ 3 * (1 - q ^ 3) ^ 2 = ρ * (ρ * (1 - q ^ 3)) ^ 2 := by ring
      _ = 4 * (ρ * t ^ 2) * r ^ 2 := by rw [h1q]; ring
      _ = 8 * r ^ 3 := by rw [h4]; ring
  have h_upper : ρ ^ 3 * q ^ 3 ≤ 2 + q + 2 * Real.sqrt (1 + q) := by
    have hub_b : ρ * b ^ 2 ≤ q * (1 + q) := by nlinarith only [h5, hle, hr]
    have hub_prod2 : (ρ * b * u) ^ 2 ≤ (q * Real.sqrt (1 + q)) ^ 2 := by
      calc (ρ * b * u) ^ 2 = (ρ * b ^ 2) * (ρ * u ^ 2) := by ring
        _ ≤ q * (1 + q) * q := by rw [h6]; exact mul_le_mul_of_nonneg_right hub_b (by positivity)
        _ = (q * Real.sqrt (1 + q)) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hub_prod : ρ * b * u ≤ q * Real.sqrt (1 + q) :=
      le_of_pow_le_pow_left₀ (by decide) (by positivity) hub_prod2
    have hmul : q * (ρ ^ 3 * q ^ 3) = ρ * b ^ 2 + 2 * (ρ * b * u) + ρ * u ^ 2 := by
      calc q * (ρ ^ 3 * q ^ 3) = ρ * (ρ * q ^ 2) ^ 2 := by ring
        _ = ρ * b ^ 2 + 2 * (ρ * b * u) + ρ * u ^ 2 := by rw [h2]; ring
    exact le_of_mul_le_mul_left (by linarith) hq
  have h_lower : 2 + q ^ 2 * (1 + q) + 2 * q * Real.sqrt (2 * (1 + q)) ≤ ρ ^ 3 * q ^ 3 := by
    have hmul : r ^ 4 * (ρ ^ 3 * q ^ 3) =
        q ^ 3 * (2 * r + 2 * (ρ * t * b * r) + (q + r ^ 2) * r ^ 2) := by
      calc r ^ 4 * (ρ ^ 3 * q ^ 3) = q ^ 3 * (ρ * (ρ * r ^ 2) ^ 2) := by ring
        _ = q ^ 3 * (ρ * t ^ 2 + 2 * (ρ * t * b * r) + (ρ * b ^ 2) * r ^ 2) := by rw [h3]; ring
        _ = q ^ 3 * (2 * r + 2 * (ρ * t * b * r) + (q + r ^ 2) * r ^ 2) := by rw [h4, h5]
    have ht1 : 2 * r ^ 4 ≤ 2 * q ^ 3 * r := by
      have hqr3 : r ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ hr.le hle 3
      nlinarith only [hqr3, hr]
    have ht2 : r ^ 4 * (q ^ 2 * (1 + q)) ≤ q ^ 3 * ((q + r ^ 2) * r ^ 2) := by
      have hdiff : q ^ 3 * ((q + r ^ 2) * r ^ 2) - r ^ 4 * (q ^ 2 * (1 + q)) =
          q ^ 2 * r ^ 2 * (q ^ 2 - r ^ 2) := by ring
      have hnn : 0 ≤ q ^ 2 * r ^ 2 * (q ^ 2 - r ^ 2) :=
        mul_nonneg (mul_nonneg (sq_nonneg q) (sq_nonneg r))
          (sub_nonneg.mpr (pow_le_pow_left₀ hr.le hle 2))
      linarith
    have ht3 : r ^ 4 * (2 * q * Real.sqrt (2 * (1 + q))) ≤ 2 * q ^ 3 * (ρ * t * b * r) := by
      have htb2 : (ρ * t * b * r) ^ 2 = 2 * r ^ 3 * (q + r ^ 2) := by
        calc (ρ * t * b * r) ^ 2 = (ρ * t ^ 2) * (ρ * b ^ 2) * r ^ 2 := by ring
          _ = 2 * r ^ 3 * (q + r ^ 2) := by rw [h4, h5]; ring
      have hsq_r : (r ^ 4 * (2 * q * Real.sqrt (2 * (1 + q)))) ^ 2 =
          8 * q ^ 2 * r ^ 8 * (1 + q) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hsq_l : (2 * q ^ 3 * (ρ * t * b * r)) ^ 2 = 8 * q ^ 6 * r ^ 3 * (q + r ^ 2) := by
        rw [mul_pow, htb2]; ring
      have hid : q ^ 4 * (q + r ^ 2) - r ^ 5 * (1 + q) =
          (q ^ 5 - r ^ 5) + q * r ^ 2 * (q ^ 3 - r ^ 3) := by ring
      have hpoly : r ^ 5 * (1 + q) ≤ q ^ 4 * (q + r ^ 2) := by
        have hnn : 0 ≤ (q ^ 5 - r ^ 5) + q * r ^ 2 * (q ^ 3 - r ^ 3) :=
          add_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hr.le hle 5))
            (mul_nonneg (mul_nonneg hq.le (sq_nonneg r))
              (sub_nonneg.mpr (pow_le_pow_left₀ hr.le hle 3)))
        linarith
      have hdiff8 : 8 * q ^ 6 * r ^ 3 * (q + r ^ 2) - 8 * q ^ 2 * r ^ 8 * (1 + q) =
          8 * q ^ 2 * r ^ 3 * (q ^ 4 * (q + r ^ 2) - r ^ 5 * (1 + q)) := by ring
      have hnn8 : 0 ≤ 8 * q ^ 2 * r ^ 3 * (q ^ 4 * (q + r ^ 2) - r ^ 5 * (1 + q)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg q)) (pow_nonneg hr.le 3))
          (sub_nonneg.mpr hpoly)
      exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) (by linarith)
    have hr4 : r ^ 4 * (2 + q ^ 2 * (1 + q) + 2 * q * Real.sqrt (2 * (1 + q))) =
        2 * r ^ 4 + r ^ 4 * (q ^ 2 * (1 + q)) + r ^ 4 * (2 * q * Real.sqrt (2 * (1 + q))) := by
      ring
    have hq3 : q ^ 3 * (2 * r + 2 * (ρ * t * b * r) + (q + r ^ 2) * r ^ 2) =
        2 * q ^ 3 * r + q ^ 3 * ((q + r ^ 2) * r ^ 2) + 2 * q ^ 3 * (ρ * t * b * r) := by ring
    exact le_of_mul_le_mul_left (by linarith) (pow_pos hr 4)
  rcases le_or_gt (3 / 4 : ℝ) q with hq34 | hq34
  · have hqpoly : q < q ^ 2 * (1 + q) := by
      have hid : q ^ 2 * (1 + q) - q = q * ((q - 3 / 4) * (q + 7 / 4) + 5 / 16) := by ring
      have hpos : 0 < (q - 3 / 4) * (q + 7 / 4) + 5 / 16 := by nlinarith only [hq34]
      nlinarith only [hid, hpos, hq]
    have hsqrt_gt : 2 < (3 / 2 : ℝ) * Real.sqrt 2 :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity)
        (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    have hsqrt_prod : 2 * Real.sqrt (1 + q) < 2 * q * Real.sqrt (2 * (1 + q)) := by
      rw [Real.sqrt_mul (by norm_num) (1 + q)]
      have h1 : (2 : ℝ) < 2 * q * Real.sqrt 2 := by nlinarith only [hsqrt_gt, hq34]
      have h2 : (2 : ℝ) * Real.sqrt (1 + q) < (2 * q * Real.sqrt 2) * Real.sqrt (1 + q) :=
        mul_lt_mul_of_pos_right h1 (Real.sqrt_pos.mpr (by positivity))
      linarith
    linarith
  · rcases le_or_gt q (5 / 8 : ℝ) with hq58 | hq58
    · have hq3_le : q ^ 3 ≤ (5 / 8 : ℝ) ^ 3 := pow_le_pow_left₀ hq.le hq58 3
      have hr3_le : r ^ 3 ≤ (5 / 8 : ℝ) ^ 3 := pow_le_pow_left₀ hr.le (hle.trans hq58) 3
      have h1q2 : (387 / 512 : ℝ) ^ 2 ≤ (1 - q ^ 3) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 2
      have hρ8 : (8 : ℝ) < ρ ^ 3 := by
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ < ρ ^ 3 := pow_lt_pow_left₀ hρ_gt_two (by norm_num) (by decide : 3 ≠ 0)
      have hmul : (8 : ℝ) * (387 / 512) ^ 2 < ρ ^ 3 * (1 - q ^ 3) ^ 2 := by
        calc (8 : ℝ) * (387 / 512) ^ 2 ≤ 8 * (1 - q ^ 3) ^ 2 :=
              mul_le_mul_of_nonneg_left h1q2 (by norm_num)
          _ < ρ ^ 3 * (1 - q ^ 3) ^ 2 :=
              mul_lt_mul_of_pos_right hρ8 (sq_pos_of_pos (by linarith))
      linarith
    · have hq3_lt : q ^ 3 < (3 / 4 : ℝ) ^ 3 := pow_lt_pow_left₀ hq34 hq.le (by decide : 3 ≠ 0)
      have hr3_lt : r ^ 3 < (3 / 4 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ (hle.trans_lt hq34) hr.le (by decide : 3 ≠ 0)
      have h1q2 : (37 / 64 : ℝ) ^ 2 < (1 - q ^ 3) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide : 2 ≠ 0)
      have hρ_ub : ρ ^ 3 * (37 / 64 : ℝ) ^ 2 < 8 * (3 / 4 : ℝ) ^ 3 := by
        have h1 : ρ ^ 3 * (37 / 64 : ℝ) ^ 2 < ρ ^ 3 * (1 - q ^ 3) ^ 2 :=
          mul_lt_mul_of_pos_left h1q2 (pow_pos hρ_pos 3)
        linarith
      have hq2_gt : (5 / 8 : ℝ) ^ 2 < q ^ 2 :=
        pow_lt_pow_left₀ hq58 (by norm_num) (by decide : 2 ≠ 0)
      have hq2_prod : (325 / 512 : ℝ) < q ^ 2 * (1 + q) := by nlinarith only [hq2_gt, hq58]
      have hsqrt_lb : (7 / 4 : ℝ) < Real.sqrt (2 * (1 + q)) :=
        lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
          (by rw [Real.sq_sqrt (by positivity)]; linarith)
      have hsqrt_term : (35 / 16 : ℝ) < 2 * q * Real.sqrt (2 * (1 + q)) := by
        nlinarith only [hq58, hsqrt_lb]
      have hρ_lb : (2469 / 512 : ℝ) < ρ ^ 3 * (27 / 64 : ℝ) := by
        have h1 : ρ ^ 3 * q ^ 3 < ρ ^ 3 * (27 / 64 : ℝ) :=
          mul_lt_mul_of_pos_left (by linarith) (pow_pos hρ_pos 3)
        linarith
      linarith

private lemma octaBlueLiteral_cooc_sigmaBlue (u v : Fin 7) :
    octaBlueLiteral.cooccurrenceMatrix (sigmaBlue u) (sigmaBlue v) =
      octaBlueLiteral.cooccurrenceMatrix u v := by
  rw [cooccurrenceMatrix_eq_iff_card, octaBlueLiteral_edgeFinset]
  fin_cases u <;> fin_cases v <;> decide

private theorem octaBlueLiteral_shadowPrincipalVec_vS :
    octaBlueLiteral.shadowPrincipalVec vS = octaBlueLiteral.shadowPrincipalVec vR := by
  have h := octaBlueLiteral.shadowPrincipalVec_comp_perm rfl octaBlueLiteral_isConnected
    sigmaBlue octaBlueLiteral_cooc_sigmaBlue vR
  have hsig : sigmaBlue vR = vS := by decide
  rwa [hsig] at h

private theorem octaBlueLiteral_shadow_eigenequations :
    let x := octaBlueLiteral.shadowPrincipalVec
    let lam := octaBlueLiteral.shadowSpectralRadius
    lam * x vP = 2 * x vQ + 2 * x vR + 2 * x vT + x vB + x vU ∧
    lam * x vQ = 2 * x vP + x vB + x vU ∧
    lam * x vR = x vP + x vR + x vT + x vB ∧
    lam * x vT = 2 * x vP + 2 * x vR ∧
    lam * x vB = x vP + x vQ + 2 * x vR ∧
    lam * x vU = x vP + x vQ := by
  intro x lam
  have hs : x vS = x vR := octaBlueLiteral_shadowPrincipalVec_vS
  have hP := shadow_row_eq octaBlueLiteral rfl octaBlueLiteral_isConnected _
    octaBlueLiteral_edgeFinset vP 0 2 1 1 2 1 1 fun v ↦ by fin_cases v <;> decide
  have hQ := shadow_row_eq octaBlueLiteral rfl octaBlueLiteral_isConnected _
    octaBlueLiteral_edgeFinset vQ 2 0 0 0 0 1 1 fun v ↦ by fin_cases v <;> decide
  have hR := shadow_row_eq octaBlueLiteral rfl octaBlueLiteral_isConnected _
    octaBlueLiteral_edgeFinset vR 1 0 0 1 1 1 0 fun v ↦ by fin_cases v <;> decide
  have hT := shadow_row_eq octaBlueLiteral rfl octaBlueLiteral_isConnected _
    octaBlueLiteral_edgeFinset vT 2 0 1 1 0 0 0 fun v ↦ by fin_cases v <;> decide
  have hB := shadow_row_eq octaBlueLiteral rfl octaBlueLiteral_isConnected _
    octaBlueLiteral_edgeFinset vB 1 1 1 1 0 0 0 fun v ↦ by fin_cases v <;> decide
  have hU := shadow_row_eq octaBlueLiteral rfl octaBlueLiteral_isConnected _
    octaBlueLiteral_edgeFinset vU 1 1 0 0 0 0 0 fun v ↦ by fin_cases v <;> decide
  dsimp only [vP, vQ, vR, vS, vT, vB, vU] at hs hP hQ hR hT hB hU ⊢
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul,
    zero_add, add_zero] at hP hQ hR hT hB hU
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma octaBlueLiteral_shadow_xR_lt_xQ :
    octaBlueLiteral.shadowPrincipalVec vR < octaBlueLiteral.shadowPrincipalVec vQ := by
  set x := octaBlueLiteral.shadowPrincipalVec
  set lam := octaBlueLiteral.shadowSpectralRadius
  have hx_pos : ∀ v : Fin 7, 0 < x v :=
    octaBlueLiteral.shadowPrincipalVec_pos rfl octaBlueLiteral_isConnected
  have hlam_pos : 0 < lam :=
    octaBlueLiteral.shadowSpectralRadius_pos rfl octaBlueLiteral_isConnected
  have hp := hx_pos vP
  obtain ⟨eP, eQ, eR, eT, eB, eU⟩ := octaBlueLiteral_shadow_eigenequations
  have hxQ_lt_xP : x vQ < x vP := by
    have hdiff : (lam + 2) * (x vP - x vQ) = 2 * x vR + 2 * x vT := by linarith
    nlinarith only [hdiff, mul_pos (by norm_num : (0 : ℝ) < 2)
      (add_pos (hx_pos vR) (hx_pos vT)), hlam_pos]
  have hlam_gt : 471 / 100 < lam := by
    have hq := hx_pos vQ; have hr := hx_pos vR; have ht := hx_pos vT
    have hb := hx_pos vB; have hu := hx_pos vU
    set S := 100 * x vP + 62 * x vQ + 121 * x vR + 67 * x vT + 59 * x vB + 34 * x vU
    have hS_pos : 0 < S := by positivity
    have hmul : 100 * lam * S = 47200 * x vP + 29300 * x vQ + 57300 * x vR +
        32100 * x vT + 28300 * x vB + 16200 * x vU := by
      calc 100 * lam * S
          = 10000 * (lam * x vP) + 6200 * (lam * x vQ) + 12100 * (lam * x vR) +
            6700 * (lam * x vT) + 5900 * (lam * x vB) + 3400 * (lam * x vU) := by ring
        _ = 47200 * x vP + 29300 * x vQ + 57300 * x vR +
            32100 * x vT + 28300 * x vB + 16200 * x vU := by rw [eP, eQ, eR, eT, eB, eU]; ring
    have hstrict : 471 * S < 100 * lam * S := by linarith
    nlinarith only [hstrict, hS_pos]
  have hR_ub : (lam ^ 2 - lam - 4) * x vR < (lam + 4) * x vP := by
    have hmul : lam * (lam - 1) * x vR = lam * x vP + lam * x vT + lam * x vB := by
      calc lam * (lam - 1) * x vR = lam * (lam * x vR - x vR) := by ring
        _ = lam * x vP + lam * x vT + lam * x vB := by rw [eR]; ring
    have hB_lt : lam * x vB < 2 * x vP + 2 * x vR := by linarith
    linarith
  have hid : (lam ^ 2 - 1) * (x vQ - x vR) = (lam - 1) * x vP - (lam + 1) * x vR := by
    have hsub : lam * x vQ - lam * x vR = x vP - x vR - x vT + x vU := by linarith
    calc (lam ^ 2 - 1) * (x vQ - x vR)
        = lam * (lam * x vQ - lam * x vR) - (x vQ - x vR) := by ring
      _ = lam * x vP - lam * x vR - lam * x vT + lam * x vU - x vQ + x vR := by rw [hsub]; ring
      _ = (lam - 1) * x vP - (lam + 1) * x vR := by rw [eT, eU]; ring
  have hpoly : 0 < lam ^ 2 - 3 * lam - 8 := by nlinarith only [hlam_gt]
  have hcoeff1 : 0 < lam ^ 2 - lam - 4 := by nlinarith only [hlam_gt]
  have hcoeff2 : 0 < lam ^ 2 - 1 := by nlinarith only [hlam_gt]
  have hmul : (lam ^ 2 - lam - 4) * (lam ^ 2 - 1) * (x vQ - x vR) =
      (lam ^ 2 - lam - 4) * ((lam - 1) * x vP - (lam + 1) * x vR) := by rw [mul_assoc, hid]
  have hrhs : lam * (lam ^ 2 - 3 * lam - 8) * x vP <
      (lam ^ 2 - lam - 4) * ((lam - 1) * x vP - (lam + 1) * x vR) := by
    have hdiff : (lam ^ 2 - lam - 4) * ((lam - 1) * x vP - (lam + 1) * x vR) -
        lam * (lam ^ 2 - 3 * lam - 8) * x vP =
        (lam + 1) * ((lam + 4) * x vP - (lam ^ 2 - lam - 4) * x vR) := by ring
    have hpos_sub : 0 < (lam + 4) * x vP - (lam ^ 2 - lam - 4) * x vR := by linarith
    nlinarith only [hdiff, hpos_sub, hlam_pos]
  have hpos1 : 0 < lam * (lam ^ 2 - 3 * lam - 8) * x vP :=
    mul_pos (mul_pos hlam_pos hpoly) hp
  have hpos : 0 < (lam ^ 2 - lam - 4) * (lam ^ 2 - 1) * (x vQ - x vR) := by linarith
  have hsub : 0 < x vQ - x vR := pos_of_mul_pos_right hpos (mul_pos hcoeff1 hcoeff2).le
  linarith

/-- `octaBlueLiteral` (`O_B^{\mathrm{lit}}`) is also opaque. -/
theorem isOpaque_octaBlueLiteral : octaBlueLiteral.IsOpaque 3 := by
  rw [Hypergraph.isOpaque_def, Hypergraph.sameSpectralRanking_iff_le_iff_le]
  push Not
  exact ⟨vQ, vR, Or.inl ⟨octaBlueLiteral_yQ_lt_yR.le, octaBlueLiteral_shadow_xR_lt_xQ⟩⟩

end OctaBlueLiteral

end Papers.arxiv_2201_12034
