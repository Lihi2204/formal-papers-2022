module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Bahmanian, "Ryser's Theorem for
   $\rho$-latin Rectangles", arXiv:2201.04793, https://arxiv.org/abs/2201.04793. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphFactor.BipartiteFactor
public import Papers.arxiv_2201_04793.DetachmentReduction
public import Mathlib.Data.Rat.Defs

import Mathlib.Data.Rat.Cast.Order

/-!
# Corollaries for $\rho$-Latin Rectangle Completion under One-Sided Occurrence Bounds

Formalizes the Section 5 symbol-count bounds and simplified completion criteria from Amin
Bahmanian's "Ryser's Theorem for $\rho$-latin Rectangles" (`arXiv:2201.04793`, 2022-01-13),
proved under standard Lean axioms via the Section 4 detachment reduction
(`canCompleteRhoLatinFin_iff_hasAuxSubgraph`) and bipartite $(g, f)$-factor criteria
(`Graph.IsBipartition.hasGFFactor_iff_cymer_kano`,
`Graph.IsBipartition.hasGFFactor_of_zero_right_iff_sdiff`,
`Graph.IsBipartition.hasGFFactor_iff_heinrich_subset`).

## Main declarations

- `Papers.arxiv_2201_04793.max_lt_of_large_occ`,
  `Papers.arxiv_2201_04793.card_symbols_mul_ge_of_large_occ`,
  `Papers.arxiv_2201_04793.card_symbols_rat_ge_of_large_occ`,
  `Papers.arxiv_2201_04793.card_symbols_mul_le_of_small_rho`,
  `Papers.arxiv_2201_04793.card_symbols_rat_le_of_small_rho`: natural-number and rational
  symbol-count bounds under the large-occurrence and small-multiplicity hypotheses.
- `Papers.arxiv_2201_04793.Cor52Cond1`, `Papers.arxiv_2201_04793.Cor52Cond2` (with `_def` and
  `_iff` API lemmas) and `Papers.arxiv_2201_04793.tfae_canCompleteRhoLatinFin_of_large_occ`:
  Corollary 5.2.
- `Papers.arxiv_2201_04793.Cor53RowCond1`, `Papers.arxiv_2201_04793.Cor53RowCond2`,
  `Papers.arxiv_2201_04793.Cor53ColCond1`, `Papers.arxiv_2201_04793.Cor53ColCond2` (with
  `_def` and `_iff` API lemmas) and
  `Papers.arxiv_2201_04793.tfae_canCompleteRhoLatinFin_of_small_rho`:
  Corollary 5.3.
- `Papers.arxiv_2201_04793.canCompleteRhoLatinFin_of_two_sided_bound`: Corollary 5.4,
  unconditional completability under both occurrence bounds simultaneously.
- `Papers.arxiv_2201_04793.witness_cor52_pos_finFour`,
  `Papers.arxiv_2201_04793.witness_cor54_nonuniform_finFive`,
  `Papers.arxiv_2201_04793.witness_cor53_pos_nonuniform_finFour`,
  `Papers.arxiv_2201_04793.witness_cor52_neg_finFive`,
  `Papers.arxiv_2201_04793.witness_cor53_neg_finFive`: concrete positive and negative
  non-vacuity witnesses.

## Source correspondence

`Ryser_s_Theorem_and_Latinized_Rectangles.tex` (`arXiv:2201.04793`):
- Section 5 (lines 587–592): `max_lt_of_large_occ`, `card_symbols_mul_ge_of_large_occ`,
  `card_symbols_rat_ge_of_large_occ`.
- Section 5, Corollary  (lines 595–635): `Cor52Cond1`, `Cor52Cond2`,
  `tfae_canCompleteRhoLatinFin_of_large_occ`.
- Section 5 (lines 638–643): `card_symbols_mul_le_of_small_rho`,
  `card_symbols_rat_le_of_small_rho`.
- Section 5, Corollary  (lines 646–729): `Cor53RowCond1`, `Cor53RowCond2`,
  `Cor53ColCond1`, `Cor53ColCond2`, `tfae_canCompleteRhoLatinFin_of_small_rho`.
- Section 5, final Corollary (lines 731–744): `canCompleteRhoLatinFin_of_two_sided_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_04793

open LatinSquare Graph
open scoped Graph

/-! ### Private auxiliary-graph and transpose helpers -/

section PrivateHelpers

private lemma symbolOcc_transpose {R C κ : Type*} [Fintype R] [Fintype C] [DecidableEq κ]
    (L : R → C → κ) (ℓ : κ) :
    symbolOcc (fun j i ↦ L i j) ℓ = symbolOcc L ℓ := by
  rw [symbolOcc_def, symbolOcc_def, subrectSymbolCount_def, subrectSymbolCount_def]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ _ _ hp ↦ Prod.ext (Prod.mk.inj hp).2 (Prod.mk.inj hp).1)
    (fun q hq ↦ ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hq).2⟩, rfl⟩)

private lemma isRhoLatinRect_transpose {R C κ : Type*} [Fintype R] [Fintype C] [DecidableEq κ]
    {ρ : κ → ℕ} {L : R → C → κ} (hL : IsRhoLatinRect ρ L) :
    IsRhoLatinRect ρ (fun j i ↦ L i j) := by
  rw [isRhoLatinRect_iff]
  exact ⟨⟨hL.isLatinRectangle.2, hL.isLatinRectangle.1⟩,
    fun ℓ ↦ by rw [symbolOcc_transpose L ℓ]; exact hL.symbolOcc_le_rho ℓ⟩

private lemma auxRowAdj_transpose {r s k : ℕ} (L : Fin r → Fin s → Fin k) :
    auxRowAdj (fun j i ↦ L i j) = auxColAdj L := by
  ext j ℓ; simp [auxRowAdj_apply, auxColAdj_apply]

private lemma degree_le_of_isSpanningSubgraph_ofBiadjMatrix_inr {X Y : Type*} [Finite X]
    [Finite Y] {A : Matrix X Y ℕ} {H : Graph (X ⊕ Y) (X × Y × ℕ)}
    (hH : H ≤s Graph.ofBiadjMatrix A) (y : Y) :
    H.degree (.inr y) ≤ (Graph.ofBiadjMatrix A).degree (.inr y) := by
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  rw [degree_of_isSpanningSubgraph_ofBiadjMatrix_inr hH y, Graph.degree_ofBiadjMatrix_inr]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← Graph.edgeMultiplicity_ofBiadjMatrix_inl_inr A x y]
  exact Graph.edgeMultiplicity_mono hH.le (Graph.finite_edgeSet_ofBiadjMatrix A) (.inl x) (.inr y)

private lemma auxGraphLeft_subset {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    (I : Finset (Fin r)) (J : Finset (Fin s)) :
    auxGraphLeft L I J ⊆ Graph.ofBiadjMatrixLeftFinset (auxAdj L) := fun v hv ↦ by
  rw [← auxGraphLeft_univ, mem_auxGraphLeft_iff]
  rcases (mem_auxGraphLeft_iff L I J v).mp hv with ⟨i, _, hi⟩ | ⟨j, _, hj⟩
  · exact Or.inl ⟨i, Finset.mem_univ _, hi⟩
  · exact Or.inr ⟨j, Finset.mem_univ _, hj⟩

private lemma auxGraphRight_subset {r s k : ℕ} (L : Fin r → Fin s → Fin k) (K : Finset (Fin k)) :
    auxGraphRight L K ⊆ Graph.ofBiadjMatrixRightFinset (auxAdj L) := fun v hv ↦ by
  rw [← auxGraphRight_univ, mem_auxGraphRight_iff]
  obtain ⟨ℓ, _, hℓ⟩ := (mem_auxGraphRight_iff L K v).mp hv
  exact ⟨ℓ, Finset.mem_univ _, hℓ⟩

private lemma auxRowLeft_subset {r s k : ℕ} (L : Fin r → Fin s → Fin k) (I : Finset (Fin r)) :
    auxRowLeft L I ⊆ Graph.ofBiadjMatrixLeftFinset (auxRowAdj L) := fun v hv ↦ by
  rw [← auxRowLeft_univ, mem_auxRowLeft_iff]
  obtain ⟨i, _, hi⟩ := (mem_auxRowLeft_iff L I v).mp hv
  exact ⟨i, Finset.mem_univ _, hi⟩

private lemma auxRowRight_subset {r s k : ℕ} (L : Fin r → Fin s → Fin k) (K : Finset (Fin k)) :
    auxRowRight L K ⊆ Graph.ofBiadjMatrixRightFinset (auxRowAdj L) := fun v hv ↦ by
  rw [← auxRowRight_univ, mem_auxRowRight_iff]
  obtain ⟨ℓ, _, hℓ⟩ := (mem_auxRowRight_iff L K v).mp hv
  exact ⟨ℓ, Finset.mem_univ _, hℓ⟩

private lemma exists_eq_auxGraphLeft_of_subset {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    {A : Finset V(auxGraph L)} (hA : A ⊆ Graph.ofBiadjMatrixLeftFinset (auxAdj L)) :
    ∃ (I : Finset (Fin r)) (J : Finset (Fin s)), A = auxGraphLeft L I J := by
  classical
  refine ⟨Finset.univ.filter fun i ↦
      ⟨.inl (.inl i), (Graph.vertexSet_ofBiadjMatrix (auxAdj L)).symm ▸ Set.mem_univ _⟩ ∈ A,
    Finset.univ.filter fun j ↦
      ⟨.inl (.inr j), (Graph.vertexSet_ofBiadjMatrix (auxAdj L)).symm ▸ Set.mem_univ _⟩ ∈ A, ?_⟩
  ext v; rw [mem_auxGraphLeft_iff]
  constructor
  · intro hv
    obtain ⟨i | j, hu⟩ := (Graph.mem_ofBiadjMatrixLeftFinset_iff (auxAdj L) v).mp (hA hv)
    · refine Or.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hu⟩
      convert hv using 1; exact Subtype.ext hu.symm
    · refine Or.inr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hu⟩
      convert hv using 1; exact Subtype.ext hu.symm
  · rintro (⟨i, hi, hv⟩ | ⟨j, hj, hv⟩)
    · convert (Finset.mem_filter.mp hi).2 using 1; exact Subtype.ext hv
    · convert (Finset.mem_filter.mp hj).2 using 1; exact Subtype.ext hv

private lemma exists_eq_auxGraphRight_of_subset {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    {B : Finset V(auxGraph L)} (hB : B ⊆ Graph.ofBiadjMatrixRightFinset (auxAdj L)) :
    ∃ K : Finset (Fin k), B = auxGraphRight L K := by
  classical
  refine ⟨Finset.univ.filter fun ℓ ↦
      ⟨.inr ℓ, (Graph.vertexSet_ofBiadjMatrix (auxAdj L)).symm ▸ Set.mem_univ _⟩ ∈ B, ?_⟩
  ext v; rw [mem_auxGraphRight_iff]
  constructor
  · intro hv
    obtain ⟨ℓ, hℓ⟩ := (Graph.mem_ofBiadjMatrixRightFinset_iff (auxAdj L) v).mp (hB hv)
    refine ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hℓ⟩
    convert hv using 1; exact Subtype.ext hℓ.symm
  · rintro ⟨ℓ, hℓ, hv⟩; convert (Finset.mem_filter.mp hℓ).2 using 1; exact Subtype.ext hv

private lemma exists_eq_auxRowLeft_of_subset {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    {A : Finset V(auxRowGraph L)} (hA : A ⊆ Graph.ofBiadjMatrixLeftFinset (auxRowAdj L)) :
    ∃ I : Finset (Fin r), A = auxRowLeft L I := by
  classical
  refine ⟨Finset.univ.filter fun i ↦
      ⟨.inl i, (Graph.vertexSet_ofBiadjMatrix (auxRowAdj L)).symm ▸ Set.mem_univ _⟩ ∈ A, ?_⟩
  ext v; rw [mem_auxRowLeft_iff]
  constructor
  · intro hv
    obtain ⟨i, hi⟩ := (Graph.mem_ofBiadjMatrixLeftFinset_iff (auxRowAdj L) v).mp (hA hv)
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi⟩
    convert hv using 1; exact Subtype.ext hi.symm
  · rintro ⟨i, hi, hv⟩; convert (Finset.mem_filter.mp hi).2 using 1; exact Subtype.ext hv

private lemma exists_eq_auxRowRight_of_subset {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    {B : Finset V(auxRowGraph L)} (hB : B ⊆ Graph.ofBiadjMatrixRightFinset (auxRowAdj L)) :
    ∃ K : Finset (Fin k), B = auxRowRight L K := by
  classical
  refine ⟨Finset.univ.filter fun ℓ ↦
      ⟨.inr ℓ, (Graph.vertexSet_ofBiadjMatrix (auxRowAdj L)).symm ▸ Set.mem_univ _⟩ ∈ B, ?_⟩
  ext v; rw [mem_auxRowRight_iff]
  constructor
  · intro hv
    obtain ⟨ℓ, hℓ⟩ := (Graph.mem_ofBiadjMatrixRightFinset_iff (auxRowAdj L) v).mp (hB hv)
    refine ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hℓ⟩
    convert hv using 1; exact Subtype.ext hℓ.symm
  · rintro ⟨ℓ, hℓ, hv⟩; convert (Finset.mem_filter.mp hℓ).2 using 1; exact Subtype.ext hv

private lemma sum_auxGraphLeft {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    (I : Finset (Fin r)) (J : Finset (Fin s)) (h : (Fin r ⊕ Fin s) ⊕ Fin k → ℕ) :
    ∑ v ∈ auxGraphLeft L I J, h v.1 =
      (∑ i ∈ I, h (.inl (.inl i))) + (∑ j ∈ J, h (.inl (.inr j))) := by
  classical
  have hunion : auxGraphLeft L I J = auxGraphLeft L I ∅ ∪ auxGraphLeft L ∅ J := by
    ext v; simp [mem_auxGraphLeft_iff]
  have hdisj : Disjoint (auxGraphLeft L I ∅) (auxGraphLeft L ∅ J) :=
    Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
      rw [mem_auxGraphLeft_iff] at hv₁ hv₂
      rcases hv₁ with ⟨i, _, hi⟩ | ⟨_, h, _⟩
      · rcases hv₂ with ⟨_, h, _⟩ | ⟨j, _, hj⟩
        · exact Finset.notMem_empty _ h
        · exact Sum.inl_ne_inr (Sum.inl.inj (hi.symm.trans hj))
      · exact Finset.notMem_empty _ h
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  · symm
    refine Finset.sum_bij
      (fun i _ ↦ ⟨.inl (.inl i), (Graph.vertexSet_ofBiadjMatrix (auxAdj L)).symm ▸ Set.mem_univ _⟩)
      (fun i hi ↦ (mem_auxGraphLeft_iff L I ∅ _).mpr (Or.inl ⟨i, hi, rfl⟩))
      (fun _ _ _ _ heq ↦ Sum.inl.inj (Sum.inl.inj (congrArg Subtype.val heq)))
      (fun v hv ↦ by
        rcases (mem_auxGraphLeft_iff L I ∅ v).mp hv with ⟨i, hi, hv'⟩ | ⟨_, h, _⟩
        · exact ⟨i, hi, Subtype.ext hv'.symm⟩
        · exact False.elim (Finset.notMem_empty _ h))
      (fun _ _ ↦ rfl)
  · symm
    refine Finset.sum_bij
      (fun j _ ↦ ⟨.inl (.inr j), (Graph.vertexSet_ofBiadjMatrix (auxAdj L)).symm ▸ Set.mem_univ _⟩)
      (fun j hj ↦ (mem_auxGraphLeft_iff L ∅ J _).mpr (Or.inr ⟨j, hj, rfl⟩))
      (fun _ _ _ _ heq ↦ Sum.inr.inj (Sum.inl.inj (congrArg Subtype.val heq)))
      (fun v hv ↦ by
        rcases (mem_auxGraphLeft_iff L ∅ J v).mp hv with ⟨_, h, _⟩ | ⟨j, hj, hv'⟩
        · exact False.elim (Finset.notMem_empty _ h)
        · exact ⟨j, hj, Subtype.ext hv'.symm⟩)
      (fun _ _ ↦ rfl)

private lemma sum_auxGraphRight {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    (K : Finset (Fin k)) (h : (Fin r ⊕ Fin s) ⊕ Fin k → ℕ) :
    ∑ v ∈ auxGraphRight L K, h v.1 = ∑ ℓ ∈ K, h (.inr ℓ) := by
  symm
  refine Finset.sum_bij
    (fun ℓ _ ↦ ⟨.inr ℓ, (Graph.vertexSet_ofBiadjMatrix (auxAdj L)).symm ▸ Set.mem_univ _⟩)
    (fun ℓ hℓ ↦ (mem_auxGraphRight_iff L K _).mpr ⟨ℓ, hℓ, rfl⟩)
    (fun _ _ _ _ heq ↦ Sum.inr.inj (congrArg Subtype.val heq))
    (fun v hv ↦ let ⟨ℓ, hℓ, hv'⟩ := (mem_auxGraphRight_iff L K v).mp hv
      ⟨ℓ, hℓ, Subtype.ext hv'.symm⟩)
    (fun _ _ ↦ rfl)

private lemma sum_auxRowLeft {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    (I : Finset (Fin r)) (h : Fin r ⊕ Fin k → ℕ) :
    ∑ v ∈ auxRowLeft L I, h v.1 = ∑ i ∈ I, h (.inl i) := by
  symm
  refine Finset.sum_bij
    (fun i _ ↦ ⟨.inl i, (Graph.vertexSet_ofBiadjMatrix (auxRowAdj L)).symm ▸ Set.mem_univ _⟩)
    (fun i hi ↦ (mem_auxRowLeft_iff L I _).mpr ⟨i, hi, rfl⟩)
    (fun _ _ _ _ heq ↦ Sum.inl.inj (congrArg Subtype.val heq))
    (fun v hv ↦ let ⟨i, hi, hv'⟩ := (mem_auxRowLeft_iff L I v).mp hv
      ⟨i, hi, Subtype.ext hv'.symm⟩)
    (fun _ _ ↦ rfl)

private lemma sum_auxRowRight {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    (K : Finset (Fin k)) (h : Fin r ⊕ Fin k → ℕ) :
    ∑ v ∈ auxRowRight L K, h v.1 = ∑ ℓ ∈ K, h (.inr ℓ) := by
  symm
  refine Finset.sum_bij
    (fun ℓ _ ↦ ⟨.inr ℓ, (Graph.vertexSet_ofBiadjMatrix (auxRowAdj L)).symm ▸ Set.mem_univ _⟩)
    (fun ℓ hℓ ↦ (mem_auxRowRight_iff L K _).mpr ⟨ℓ, hℓ, rfl⟩)
    (fun _ _ _ _ heq ↦ Sum.inr.inj (congrArg Subtype.val heq))
    (fun v hv ↦ let ⟨ℓ, hℓ, hv'⟩ := (mem_auxRowRight_iff L K v).mp hv
      ⟨ℓ, hℓ, Subtype.ext hv'.symm⟩)
    (fun _ _ ↦ rfl)

private lemma sdiff_auxGraphRight_eq_compl {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    [DecidableEq V(auxGraph L)] (K : Finset (Fin k)) :
    Graph.ofBiadjMatrixRightFinset (auxAdj L) \ auxGraphRight L K = auxGraphRight L Kᶜ := by
  ext v
  rw [Finset.mem_sdiff, ← auxGraphRight_univ, mem_auxGraphRight_iff, mem_auxGraphRight_iff,
    mem_auxGraphRight_iff]
  exact ⟨fun ⟨⟨ℓ, _, hℓ⟩, hnot⟩ ↦ ⟨ℓ, Finset.mem_compl.mpr fun hℓK ↦ hnot ⟨ℓ, hℓK, hℓ⟩, hℓ⟩,
    fun ⟨ℓ, hℓc, hℓ⟩ ↦ ⟨⟨ℓ, Finset.mem_univ _, hℓ⟩, fun ⟨ℓ', hℓ'K, hℓ'⟩ ↦
      (Finset.mem_compl.mp hℓc) ((Sum.inr.inj (hℓ.symm.trans hℓ')) ▸ hℓ'K)⟩⟩

private lemma sdiff_auxRowLeft_eq_compl {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    [DecidableEq V(auxRowGraph L)] (I : Finset (Fin r)) :
    Graph.ofBiadjMatrixLeftFinset (auxRowAdj L) \ auxRowLeft L I = auxRowLeft L Iᶜ := by
  ext v
  rw [Finset.mem_sdiff, ← auxRowLeft_univ, mem_auxRowLeft_iff, mem_auxRowLeft_iff,
    mem_auxRowLeft_iff]
  exact ⟨fun ⟨⟨i, _, hi⟩, hnot⟩ ↦ ⟨i, Finset.mem_compl.mpr fun hiI ↦ hnot ⟨i, hiI, hi⟩, hi⟩,
    fun ⟨i, hic, hi⟩ ↦ ⟨⟨i, Finset.mem_univ _, hi⟩, fun ⟨i', hi'I, hi'⟩ ↦
      (Finset.mem_compl.mp hic) ((Sum.inl.inj (hi.symm.trans hi')) ▸ hi'I)⟩⟩

end PrivateHelpers

/-! ### Symbol-count bounds -/

section SymbolCountBounds

/-- Under `r ≤ n`, `s ≤ n`, `min r s < n`, `IsRhoMultiplicity n ρ`, `IsRhoLatinRect ρ L`, and
the large-occurrence bound `∀ ℓ, ρ ℓ + max r s ≤ symbolOcc L ℓ + n`, the larger dimension also
satisfies `max r s < n`. -/
theorem max_lt_of_large_occ {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n) (hmin : min r s < n)
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k}
    (hρ : IsRhoMultiplicity n ρ) (hL : IsRhoLatinRect ρ L)
    (hocc : ∀ ℓ : Fin k, ρ ℓ + max r s ≤ symbolOcc L ℓ + n) :
    max r s < n := by
  by_contra hnot
  have hmax_eq : max r s = n := le_antisymm (max_le hr hs) (Nat.not_lt.mp hnot)
  have heq_occ : ∀ ℓ : Fin k, symbolOcc L ℓ = ρ ℓ := fun ℓ ↦ by
    have := hocc ℓ; have := hL.symbolOcc_le_rho ℓ; omega
  have hmul : r * s = n ^ 2 := by
    have hsum := sum_symbolOcc_eq_mul L
    simp only [Fintype.card_fin] at hsum
    rw [← hsum, ← hρ.sum_eq]
    exact Finset.sum_congr rfl fun ℓ _ ↦ heq_occ ℓ
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hmin
  have hlt : r * s < n ^ 2 := by
    rw [sq]
    rcases min_cases r s with ⟨hmin_eq, _⟩ | ⟨hmin_eq, _⟩
    · rw [hmin_eq] at hmin
      exact (Nat.mul_le_mul_left r hs).trans_lt (Nat.mul_lt_mul_of_pos_right hmin hn_pos)
    · rw [hmin_eq] at hmin
      exact (Nat.mul_le_mul_right s hr).trans_lt (Nat.mul_lt_mul_of_pos_left hmin hn_pos)
  omega

/-- Natural-number symbol-count lower bounds under the large-occurrence hypothesis:
`n ^ 2 - r * s ≤ k * (n - max r s)` and `n + max r s ≤ k`. -/
theorem card_symbols_mul_ge_of_large_occ {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    (hmin : min r s < n) {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k}
    (hρ : IsRhoMultiplicity n ρ) (hL : IsRhoLatinRect ρ L)
    (hocc : ∀ ℓ : Fin k, ρ ℓ + max r s ≤ symbolOcc L ℓ + n) :
    n ^ 2 - r * s ≤ k * (n - max r s) ∧ n + max r s ≤ k := by
  have hmax_lt : max r s < n := max_lt_of_large_occ hr hs hmin hρ hL hocc
  have hsum_le : ∑ ℓ : Fin k, (ρ ℓ + max r s) ≤ ∑ ℓ : Fin k, (symbolOcc L ℓ + n) :=
    Finset.sum_le_sum fun ℓ _ ↦ hocc ℓ
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hρ.sum_eq, sum_symbolOcc_eq_mul] at hsum_le
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_le
  have hbd1 : n ^ 2 - r * s ≤ k * (n - max r s) := by
    rw [Nat.mul_sub]
    have hkm : k * max r s ≤ k * n := Nat.mul_le_mul_left k hmax_lt.le
    have hrs : r * s ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul hr hs
    omega
  refine ⟨hbd1, ?_⟩
  have hrs_le_max : r * s ≤ max r s * max r s := Nat.mul_le_mul (le_max_left r s) (le_max_right r s)
  have hdiff : (n + max r s) * (n - max r s) = n ^ 2 - max r s * max r s := by
    rw [Nat.mul_sub, Nat.add_mul, Nat.add_mul, sq]
    have hmn : max r s * max r s ≤ n * max r s := Nat.mul_le_mul_right _ hmax_lt.le
    have hnn : n * max r s ≤ n * n := Nat.mul_le_mul_left _ hmax_lt.le
    have hcomm : max r s * n = n * max r s := Nat.mul_comm _ _
    omega
  have hmul_le : (n + max r s) * (n - max r s) ≤ k * (n - max r s) := by
    rw [hdiff]; exact (Nat.sub_le_sub_left hrs_le_max (n ^ 2)).trans hbd1
  exact Nat.le_of_mul_le_mul_right hmul_le (Nat.sub_pos_of_lt hmax_lt)

/-- Rational symbol-count lower bound chain under the large-occurrence hypothesis:
`n + max r s ≤ (n ^ 2 - r * s) / (n - max r s) ≤ k`. -/
theorem card_symbols_rat_ge_of_large_occ {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    (hmin : min r s < n) {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k}
    (hρ : IsRhoMultiplicity n ρ) (hL : IsRhoLatinRect ρ L)
    (hocc : ∀ ℓ : Fin k, ρ ℓ + max r s ≤ symbolOcc L ℓ + n) :
    ((n : ℚ) + max r s) ≤ ((n : ℚ) ^ 2 - r * s) / (n - max r s) ∧
      ((n : ℚ) ^ 2 - r * s) / (n - max r s) ≤ k := by
  have hmax_lt : max r s < n := max_lt_of_large_occ hr hs hmin hρ hL hocc
  have hden_pos : (0 : ℚ) < (n : ℚ) - (max r s : ℕ) :=
    sub_pos.mpr (by exact_mod_cast hmax_lt)
  have hbd1 : n ^ 2 - r * s ≤ k * (n - max r s) :=
    (card_symbols_mul_ge_of_large_occ hr hs hmin hρ hL hocc).1
  have hrs_le_n : r * s ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul hr hs
  have hrs_le_m : (r : ℚ) * (s : ℚ) ≤ ((max r s : ℕ) : ℚ) ^ 2 := by
    have hnat : r * s ≤ max r s ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (le_max_left r s) (le_max_right r s)
    exact_mod_cast hnat
  have hcast_bd : ((n : ℚ) ^ 2 - (r : ℚ) * (s : ℚ)) ≤ (k : ℚ) * ((n : ℚ) - (max r s : ℕ)) := by
    have hq : ((n ^ 2 - r * s : ℕ) : ℚ) ≤ ((k * (n - max r s) : ℕ) : ℚ) := by exact_mod_cast hbd1
    rw [Nat.cast_sub hrs_le_n, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hmax_lt.le] at hq
    exact hq
  refine ⟨(le_div_iff₀ hden_pos).mpr ?_, (div_le_iff₀ hden_pos).mpr hcast_bd⟩
  rw [← sq_sub_sq]
  exact sub_le_sub_left hrs_le_m ((n : ℚ) ^ 2)

/-- Natural-number symbol-count upper bound under the small-multiplicity hypothesis:
`k * (r + s) ≤ n ^ 2 + r * s`. -/
theorem card_symbols_mul_le_of_small_rho {r s n k : ℕ}
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k}
    (hρ : IsRhoMultiplicity n ρ)
    (hocc : ∀ ℓ : Fin k, r + s ≤ symbolOcc L ℓ + ρ ℓ) :
    k * (r + s) ≤ n ^ 2 + r * s := by
  have hsum : ∑ _ℓ : Fin k, (r + s) ≤ ∑ ℓ : Fin k, (symbolOcc L ℓ + ρ ℓ) :=
    Finset.sum_le_sum fun ℓ _ ↦ hocc ℓ
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_add_distrib,
    sum_symbolOcc_eq_mul, hρ.sum_eq] at hsum
  simp only [Fintype.card_fin] at hsum
  omega

/-- Rational symbol-count upper bound under the small-multiplicity hypothesis when `0 < r + s`:
`(k : ℚ) ≤ ((n : ℚ) ^ 2 + r * s) / (r + s)`. -/
theorem card_symbols_rat_le_of_small_rho {r s n k : ℕ} (hpos : 0 < r + s)
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k}
    (hρ : IsRhoMultiplicity n ρ)
    (hocc : ∀ ℓ : Fin k, r + s ≤ symbolOcc L ℓ + ρ ℓ) :
    (k : ℚ) ≤ ((n : ℚ) ^ 2 + r * s) / (r + s) := by
  have hden_pos : (0 : ℚ) < (r : ℚ) + (s : ℚ) := by
    have hq : (0 : ℚ) < ((r + s : ℕ) : ℚ) := by exact_mod_cast hpos
    simpa [Nat.cast_add] using hq
  rw [le_div_iff₀ hden_pos]
  have hq : ((k * (r + s) : ℕ) : ℚ) ≤ ((n ^ 2 + r * s : ℕ) : ℚ) := by
    exact_mod_cast card_symbols_mul_le_of_small_rho hρ hocc
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hq

end SymbolCountBounds

/-! ### Large-occurrence completion criteria -/

section LargeOccCorollary

/-- First large-occurrence completion condition: for every row subset `I` and column subset `J`,
`I.card * (n - s) + J.card * (n - r)` is at most
`∑ ℓ, min (ρ ℓ - symbolOcc L ℓ) (missingRowsForSym L I ℓ + missingColsForSym L J ℓ)`. -/
def Cor52Cond1 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k) : Prop :=
  ∀ (I : Finset (Fin r)) (J : Finset (Fin s)),
    I.card * (n - s) + J.card * (n - r) ≤
      ∑ ℓ : Fin k,
        min (ρ ℓ - symbolOcc L ℓ) (missingRowsForSym L I ℓ + missingColsForSym L J ℓ)

/-- Definitional unfolding of `Cor52Cond1`. -/
lemma cor52Cond1_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k) :
    Cor52Cond1 r s n ρ L =
      (∀ (I : Finset (Fin r)) (J : Finset (Fin s)),
        I.card * (n - s) + J.card * (n - r) ≤
          ∑ ℓ : Fin k,
            min (ρ ℓ - symbolOcc L ℓ) (missingRowsForSym L I ℓ + missingColsForSym L J ℓ)) := by
  rfl

/-- Characterization of `Cor52Cond1`. -/
@[simp, grind =]
lemma cor52Cond1_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k) :
    Cor52Cond1 r s n ρ L ↔
      ∀ (I : Finset (Fin r)) (J : Finset (Fin s)),
        I.card * (n - s) + J.card * (n - r) ≤
          ∑ ℓ : Fin k,
            min (ρ ℓ - symbolOcc L ℓ) (missingRowsForSym L I ℓ + missingColsForSym L J ℓ) := by
  exact Iff.rfl

/-- Second large-occurrence completion condition: for every row subset `I`, column subset `J`, and
symbol subset `K`,
`(∑ i ∈ I, ((n - s) - missingSymsInRow L Kᶜ i)) + (∑ j ∈ J, ((n - r) - missingSymsInCol L Kᶜ j))`
is at most `∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ)`. -/
def Cor52Cond2 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k) : Prop :=
  ∀ (I : Finset (Fin r)) (J : Finset (Fin s)) (K : Finset (Fin k)),
    (∑ i ∈ I, ((n - s) - missingSymsInRow L Kᶜ i)) +
        (∑ j ∈ J, ((n - r) - missingSymsInCol L Kᶜ j)) ≤
      ∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ)

/-- Definitional unfolding of `Cor52Cond2`. -/
lemma cor52Cond2_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k) :
    Cor52Cond2 r s n ρ L =
      (∀ (I : Finset (Fin r)) (J : Finset (Fin s)) (K : Finset (Fin k)),
        (∑ i ∈ I, ((n - s) - missingSymsInRow L Kᶜ i)) +
            (∑ j ∈ J, ((n - r) - missingSymsInCol L Kᶜ j)) ≤
          ∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ)) := by
  rfl

/-- Characterization of `Cor52Cond2`. -/
@[simp, grind =]
lemma cor52Cond2_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k) :
    Cor52Cond2 r s n ρ L ↔
      ∀ (I : Finset (Fin r)) (J : Finset (Fin s)) (K : Finset (Fin k)),
        (∑ i ∈ I, ((n - s) - missingSymsInRow L Kᶜ i)) +
            (∑ j ∈ J, ((n - r) - missingSymsInCol L Kᶜ j)) ≤
          ∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ) := by
  exact Iff.rfl

private lemma hasAuxSubgraph_iff_hasGFFactor_large_occ {r s n k : ℕ}
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k}
    (hL : IsRhoLatinRect ρ L)
    (hocc : ∀ ℓ : Fin k, ρ ℓ + max r s ≤ symbolOcc L ℓ + n) :
    HasAuxSubgraph r s n k ρ L ↔
      (auxGraph L).HasGFFactor
        (fun v ↦ Sum.elim (Sum.elim (fun _ ↦ n - s) (fun _ ↦ n - r)) (fun _ ↦ 0) v.1)
        (fun v ↦ Sum.elim (Sum.elim (fun _ ↦ n - s) (fun _ ↦ n - r))
          (fun ℓ ↦ ρ ℓ - symbolOcc L ℓ) v.1) := by
  have hfin : Finite E(auxGraph L) := (Graph.finite_edgeSet_ofBiadjMatrix (auxAdj L)).to_subtype
  rw [hasAuxSubgraph_iff, Graph.hasGFFactor_iff]
  constructor
  · rintro ⟨Θ, hΘ, hdegI, hdegJ, hdegK, _, _⟩
    refine ⟨Θ, Graph.isGFFactor_iff_degree.mpr ⟨hΘ, fun v ↦ ?_⟩⟩
    rcases v with ⟨(i | j) | ℓ, _⟩
    · simp [hdegI i]
    · simp [hdegJ j]
    · simp [hdegK ℓ]
  · rintro ⟨Θ, hΘ⟩
    have hv : ∀ v, v ∈ V(auxGraph L) := fun v ↦
      (Graph.vertexSet_ofBiadjMatrix (auxAdj L)).symm ▸ Set.mem_univ v
    refine ⟨Θ, hΘ.isSpanningSubgraph,
      fun i ↦ le_antisymm (hΘ.degree_le ⟨.inl (.inl i), hv _⟩) (hΘ.degree_ge ⟨.inl (.inl i), hv _⟩),
      fun j ↦ le_antisymm (hΘ.degree_le ⟨.inl (.inr j), hv _⟩) (hΘ.degree_ge ⟨.inl (.inr j), hv _⟩),
      fun ℓ ↦ hΘ.degree_le ⟨.inr ℓ, hv _⟩,
      fun ℓ ↦ by
        have := hocc ℓ; have := hL.symbolOcc_le_rho ℓ; have : r ≤ max r s := le_max_left r s; omega,
      fun ℓ ↦ by
        have := hocc ℓ; have := hL.symbolOcc_le_rho ℓ; have : s ≤ max r s := le_max_right r s
        omega⟩

/-- Under the large-occurrence hypothesis `∀ ℓ, ρ ℓ + max r s ≤ symbolOcc L ℓ + n`, an `r × s`
`ρ`-latin rectangle can be completed to an `n × n` `ρ`-latin square if and only if either
`Cor52Cond1 r s n ρ L` or `Cor52Cond2 r s n ρ L` holds. -/
theorem tfae_canCompleteRhoLatinFin_of_large_occ {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k}
    (hρ : IsRhoMultiplicity n ρ) (hL : IsRhoLatinRect ρ L)
    (hocc : ∀ ℓ : Fin k, ρ ℓ + max r s ≤ symbolOcc L ℓ + n) :
    List.TFAE
      [CanCompleteRhoLatinFin hr hs ρ L,
       Cor52Cond1 r s n ρ L,
       Cor52Cond2 r s n ρ L] := by
  classical
  let gVal : (Fin r ⊕ Fin s) ⊕ Fin k → ℕ :=
    Sum.elim (Sum.elim (fun _ ↦ n - s) (fun _ ↦ n - r)) (fun _ ↦ 0)
  let fVal : (Fin r ⊕ Fin s) ⊕ Fin k → ℕ :=
    Sum.elim (Sum.elim (fun _ ↦ n - s) (fun _ ↦ n - r)) (fun ℓ ↦ ρ ℓ - symbolOcc L ℓ)
  let g : V(auxGraph L) → ℕ := fun v ↦ gVal v.1
  let f : V(auxGraph L) → ℕ := fun v ↦ fVal v.1
  have hgf : ∀ v, g v ≤ f v := by
    rintro ⟨(i | j) | ℓ, _⟩ <;> simp [g, f, gVal, fVal]
  have hbp := Graph.isBipartition_ofBiadjMatrix (auxAdj L)
  have hfin : Finite E(auxGraph L) := (Graph.finite_edgeSet_ofBiadjMatrix (auxAdj L)).to_subtype
  have hcan_gf : CanCompleteRhoLatinFin hr hs ρ L ↔ (auxGraph L).HasGFFactor g f :=
    (canCompleteRhoLatinFin_iff_hasAuxSubgraph hr hs hρ hL).trans
      (hasAuxSubgraph_iff_hasGFFactor_large_occ hL hocc)
  have hgf_c1 : (auxGraph L).HasGFFactor g f ↔ Cor52Cond1 r s n ρ L := by
    rw [hbp.hasGFFactor_iff_cymer_kano hgf, cor52Cond1_iff]
    constructor
    · rintro ⟨hleft, _⟩ I J
      have hsub := hleft (auxGraphLeft L I J) (auxGraphLeft_subset L I J)
      rw [sum_auxGraphLeft, ← auxGraphRight_univ,
        sum_auxGraphRight L Finset.univ (fun v ↦ min (fVal v)
          ((auxGraph L).betweenEdgeCount {v}
            (Subtype.val '' (auxGraphLeft L I J : Set V(auxGraph L)))))] at hsub
      simp only [Finset.sum_const, smul_eq_mul, fVal, Sum.elim_inl, Sum.elim_inr] at hsub
      exact hsub.trans_eq
        (Finset.sum_congr rfl fun ℓ _ ↦ by rw [auxGraph_betweenEdgeCount_inr])
    · intro hc1
      refine ⟨fun A hA ↦ ?_, fun B hB ↦ ?_⟩
      · obtain ⟨I, J, rfl⟩ := exists_eq_auxGraphLeft_of_subset L hA
        rw [sum_auxGraphLeft, ← auxGraphRight_univ,
          sum_auxGraphRight L Finset.univ (fun v ↦ min (fVal v)
            ((auxGraph L).betweenEdgeCount {v}
              (Subtype.val '' (auxGraphLeft L I J : Set V(auxGraph L)))))]
        simp only [Finset.sum_const, smul_eq_mul, fVal, Sum.elim_inl, Sum.elim_inr]
        exact (hc1 I J).trans_eq
          (Finset.sum_congr rfl fun ℓ _ ↦ by rw [auxGraph_betweenEdgeCount_inr])
      · obtain ⟨K, rfl⟩ := exists_eq_auxGraphRight_of_subset L hB
        rw [sum_auxGraphRight]; simp
  have hgf_c2 : (auxGraph L).HasGFFactor g f ↔ Cor52Cond2 r s n ρ L := by
    have hgR : ∀ y ∈ Graph.ofBiadjMatrixRightFinset (auxAdj L), g y = 0 := fun y hy ↦ by
      obtain ⟨ℓ, hℓ⟩ := (Graph.mem_ofBiadjMatrixRightFinset_iff (auxAdj L) y).mp hy
      simp [g, gVal, hℓ]
    rw [hbp.hasGFFactor_of_zero_right_iff_sdiff hgf hgR, cor52Cond2_iff]
    have hdeg_eq : ∀ (I : Finset (Fin r)) (J : Finset (Fin s)) (K : Finset (Fin k)),
        ∑ x ∈ auxGraphLeft L I J,
            (g x -
              (auxGraph L).betweenEdgeCount {x.1}
                (Subtype.val ''
                  ((Graph.ofBiadjMatrixRightFinset (auxAdj L) \ auxGraphRight L K :
                    Finset V(auxGraph L)) : Set V(auxGraph L)))) =
          (∑ i ∈ I, ((n - s) - missingSymsInRow L Kᶜ i)) +
            (∑ j ∈ J, ((n - r) - missingSymsInCol L Kᶜ j)) := by
      intro I J K
      rw [sdiff_auxGraphRight_eq_compl,
        sum_auxGraphLeft L I J (fun v ↦ gVal v -
          (auxGraph L).betweenEdgeCount {v}
            (Subtype.val '' (auxGraphRight L Kᶜ : Set V(auxGraph L))))]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by simp [gVal, auxGraph_betweenEdgeCount_inl_inl]
      · exact Finset.sum_congr rfl fun j _ ↦ by simp [gVal, auxGraph_betweenEdgeCount_inl_inr]
    constructor
    · intro hdel I J K
      have h := hdel (auxGraphLeft L I J) (auxGraphLeft_subset L I J)
        (auxGraphRight L K) (auxGraphRight_subset L K)
      rw [hdeg_eq I J K, sum_auxGraphRight] at h; simpa [fVal] using h
    · intro hc2 A hA B hB
      obtain ⟨I, J, rfl⟩ := exists_eq_auxGraphLeft_of_subset L hA
      obtain ⟨K, rfl⟩ := exists_eq_auxGraphRight_of_subset L hB
      rw [hdeg_eq I J K, sum_auxGraphRight]; simpa [fVal] using hc2 I J K
  tfae_have 1 ↔ 2 := hcan_gf.trans hgf_c1
  tfae_have 1 ↔ 3 := hcan_gf.trans hgf_c2
  tfae_finish

end LargeOccCorollary

/-! ### Small-multiplicity completion criteria -/

section SmallRhoCorollary

/-- First row-side completion condition under the small-multiplicity hypothesis: for every symbol
subset `K`, `∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ + r - n) ≤ ∑ i, min (n - s) (missingSymsInRow L K i)`. -/
def Cor53RowCond1 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k) : Prop :=
  ∀ K : Finset (Fin k),
    ∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ + r - n) ≤
      ∑ i : Fin r, min (n - s) (missingSymsInRow L K i)

/-- Definitional unfolding of `Cor53RowCond1`. -/
lemma cor53RowCond1_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k) :
    Cor53RowCond1 r s n ρ L =
      (∀ K : Finset (Fin k),
        ∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ + r - n) ≤
          ∑ i : Fin r, min (n - s) (missingSymsInRow L K i)) := by rfl

/-- Characterization of `Cor53RowCond1`. -/
@[simp, grind =]
lemma cor53RowCond1_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k) :
    Cor53RowCond1 r s n ρ L ↔
      ∀ K : Finset (Fin k),
        ∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ + r - n) ≤
          ∑ i : Fin r, min (n - s) (missingSymsInRow L K i) := by exact Iff.rfl

/-- Second row-side completion condition under the small-multiplicity hypothesis: for every row
subset `I`, `∑ ℓ, ((ρ ℓ - symbolOcc L ℓ + r - n) - missingRowsForSym L Iᶜ ℓ) ≤ I.card * (n - s)`. -/
def Cor53RowCond2 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k) : Prop :=
  ∀ I : Finset (Fin r),
    ∑ ℓ : Fin k, ((ρ ℓ - symbolOcc L ℓ + r - n) - missingRowsForSym L Iᶜ ℓ) ≤
      I.card * (n - s)

/-- Definitional unfolding of `Cor53RowCond2`. -/
lemma cor53RowCond2_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k) :
    Cor53RowCond2 r s n ρ L =
      (∀ I : Finset (Fin r),
        ∑ ℓ : Fin k, ((ρ ℓ - symbolOcc L ℓ + r - n) - missingRowsForSym L Iᶜ ℓ) ≤
          I.card * (n - s)) := by rfl

/-- Characterization of `Cor53RowCond2`. -/
@[simp, grind =]
lemma cor53RowCond2_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k) :
    Cor53RowCond2 r s n ρ L ↔
      ∀ I : Finset (Fin r),
        ∑ ℓ : Fin k, ((ρ ℓ - symbolOcc L ℓ + r - n) - missingRowsForSym L Iᶜ ℓ) ≤
          I.card * (n - s) := by exact Iff.rfl

/-- First column-side completion condition under the small-multiplicity hypothesis: for every symbol
subset `K`, `∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ + s - n) ≤ ∑ j, min (n - r) (missingSymsInCol L K j)`. -/
def Cor53ColCond1 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k) : Prop :=
  ∀ K : Finset (Fin k),
    ∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ + s - n) ≤
      ∑ j : Fin s, min (n - r) (missingSymsInCol L K j)

/-- Definitional unfolding of `Cor53ColCond1`. -/
lemma cor53ColCond1_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k) :
    Cor53ColCond1 r s n ρ L =
      (∀ K : Finset (Fin k),
        ∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ + s - n) ≤
          ∑ j : Fin s, min (n - r) (missingSymsInCol L K j)) := by rfl

/-- Characterization of `Cor53ColCond1`. -/
@[simp, grind =]
lemma cor53ColCond1_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k) :
    Cor53ColCond1 r s n ρ L ↔
      ∀ K : Finset (Fin k),
        ∑ ℓ ∈ K, (ρ ℓ - symbolOcc L ℓ + s - n) ≤
          ∑ j : Fin s, min (n - r) (missingSymsInCol L K j) := by exact Iff.rfl

/-- Second column-side completion condition under the small-multiplicity hypothesis: for every
column subset `J`,
`∑ ℓ, ((ρ ℓ - symbolOcc L ℓ + s - n) - missingColsForSym L Jᶜ ℓ) ≤ J.card * (n - r)`. -/
def Cor53ColCond2 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k) : Prop :=
  ∀ J : Finset (Fin s),
    ∑ ℓ : Fin k, ((ρ ℓ - symbolOcc L ℓ + s - n) - missingColsForSym L Jᶜ ℓ) ≤
      J.card * (n - r)

/-- Definitional unfolding of `Cor53ColCond2`. -/
lemma cor53ColCond2_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k) :
    Cor53ColCond2 r s n ρ L =
      (∀ J : Finset (Fin s),
        ∑ ℓ : Fin k, ((ρ ℓ - symbolOcc L ℓ + s - n) - missingColsForSym L Jᶜ ℓ) ≤
          J.card * (n - r)) := by rfl

/-- Characterization of `Cor53ColCond2`. -/
@[simp, grind =]
lemma cor53ColCond2_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k) :
    Cor53ColCond2 r s n ρ L ↔
      ∀ J : Finset (Fin s),
        ∑ ℓ : Fin k, ((ρ ℓ - symbolOcc L ℓ + s - n) - missingColsForSym L Jᶜ ℓ) ≤
          J.card * (n - r) := by exact Iff.rfl

private lemma hasAuxSubgraph_iff_rowColFactors_small_rho {r s n k : ℕ}
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k}
    (hL : IsRhoLatinRect ρ L)
    (hocc : ∀ ℓ : Fin k, r + s ≤ symbolOcc L ℓ + ρ ℓ) :
    HasAuxSubgraph r s n k ρ L ↔
      (auxRowGraph L).HasGFFactor
          (fun v ↦ Sum.elim (fun _ ↦ n - s) (fun ℓ ↦ ρ ℓ - symbolOcc L ℓ + r - n) v.1)
          (fun v ↦ Sum.elim (fun _ ↦ n - s) (fun ℓ ↦ r - symbolOcc L ℓ) v.1) ∧
        (auxColGraph L).HasGFFactor
          (fun v ↦ Sum.elim (fun _ ↦ n - r) (fun ℓ ↦ ρ ℓ - symbolOcc L ℓ + s - n) v.1)
          (fun v ↦ Sum.elim (fun _ ↦ n - r) (fun ℓ ↦ s - symbolOcc L ℓ) v.1) := by
  have hfin₁ : Finite E(auxRowGraph L) :=
    (Graph.finite_edgeSet_ofBiadjMatrix (auxRowAdj L)).to_subtype
  have hfin₂ : Finite E(auxColGraph L) :=
    (Graph.finite_edgeSet_ofBiadjMatrix (auxColAdj L)).to_subtype
  rw [hasAuxSubgraph_iff_exists_rowColSubgraphs, Graph.hasGFFactor_iff, Graph.hasGFFactor_iff]
  have hvr : ∀ v, v ∈ V(auxRowGraph L) := fun v ↦
    (Graph.vertexSet_ofBiadjMatrix (auxRowAdj L)).symm ▸ Set.mem_univ v
  have hvc : ∀ v, v ∈ V(auxColGraph L) := fun v ↦
    (Graph.vertexSet_ofBiadjMatrix (auxColAdj L)).symm ▸ Set.mem_univ v
  constructor
  · rintro ⟨Θ₁, Θ₂, hΘ₁, hΘ₂, hdegI, hlowI, hdegJ, hlowJ, _⟩
    refine ⟨⟨Θ₁, Graph.isGFFactor_iff_degree.mpr ⟨hΘ₁, fun v ↦ ?_⟩⟩,
      ⟨Θ₂, Graph.isGFFactor_iff_degree.mpr ⟨hΘ₂, fun v ↦ ?_⟩⟩⟩
    · rcases v with ⟨i | ℓ, _⟩
      · simp [hdegI i]
      · simp only [Sum.elim_inr]
        exact ⟨by have := hlowI ℓ; omega,
          (degree_le_of_isSpanningSubgraph_ofBiadjMatrix_inr hΘ₁ ℓ).trans_eq
            (auxRowGraph_degree_inr hL.isLatinRectangle ℓ)⟩
    · rcases v with ⟨j | ℓ, _⟩
      · simp [hdegJ j]
      · simp only [Sum.elim_inr]
        exact ⟨by have := hlowJ ℓ; omega,
          (degree_le_of_isSpanningSubgraph_ofBiadjMatrix_inr hΘ₂ ℓ).trans_eq
            (auxColGraph_degree_inr hL.isLatinRectangle ℓ)⟩
  · rintro ⟨⟨Θ₁, hΘ₁⟩, ⟨Θ₂, hΘ₂⟩⟩
    refine ⟨Θ₁, Θ₂, hΘ₁.isSpanningSubgraph, hΘ₂.isSpanningSubgraph,
      fun i ↦ le_antisymm (hΘ₁.degree_le ⟨.inl i, hvr _⟩) (hΘ₁.degree_ge ⟨.inl i, hvr _⟩),
      fun ℓ ↦ by have := hΘ₁.degree_ge ⟨.inr ℓ, hvr _⟩; simp only [Sum.elim_inr] at this; omega,
      fun j ↦ le_antisymm (hΘ₂.degree_le ⟨.inl j, hvc _⟩) (hΘ₂.degree_ge ⟨.inl j, hvc _⟩),
      fun ℓ ↦ by have := hΘ₂.degree_ge ⟨.inr ℓ, hvc _⟩; simp only [Sum.elim_inr] at this; omega,
      fun ℓ ↦ ?_⟩
    have hd₁ : Θ₁.degree (.inr ℓ) ≤ r - symbolOcc L ℓ := hΘ₁.degree_le ⟨.inr ℓ, hvr _⟩
    have hd₂ : Θ₂.degree (.inr ℓ) ≤ s - symbolOcc L ℓ := hΘ₂.degree_le ⟨.inr ℓ, hvc _⟩
    have he₁ : symbolOcc L ℓ ≤ r := by
      simpa [Fintype.card_fin] using symbolOcc_le_card_rows hL.isLatinRectangle ℓ
    have he₂ : symbolOcc L ℓ ≤ s := by
      simpa [Fintype.card_fin] using symbolOcc_le_card_cols hL.isLatinRectangle ℓ
    have heρ := hL.symbolOcc_le_rho ℓ
    have hlow := hocc ℓ
    omega

private lemma hasGFFactor_auxRowGraph_iff_cor53RowCond1 {r s n k : ℕ}
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k}
    (hρ : IsRhoMultiplicity n ρ) (hL : IsRhoLatinRect ρ L) :
    (auxRowGraph L).HasGFFactor
        (fun v ↦ Sum.elim (fun _ ↦ n - s) (fun ℓ ↦ ρ ℓ - symbolOcc L ℓ + r - n) v.1)
        (fun v ↦ Sum.elim (fun _ ↦ n - s) (fun ℓ ↦ r - symbolOcc L ℓ) v.1) ↔
      Cor53RowCond1 r s n ρ L := by
  classical
  let g₁Val : Fin r ⊕ Fin k → ℕ :=
    Sum.elim (fun _ ↦ n - s) (fun ℓ ↦ ρ ℓ - symbolOcc L ℓ + r - n)
  let f₁Val : Fin r ⊕ Fin k → ℕ :=
    Sum.elim (fun _ ↦ n - s) (fun ℓ ↦ r - symbolOcc L ℓ)
  let g₁ : V(auxRowGraph L) → ℕ := fun v ↦ g₁Val v.1
  let f₁ : V(auxRowGraph L) → ℕ := fun v ↦ f₁Val v.1
  have hgf₁ : ∀ v, g₁ v ≤ f₁ v := by
    rintro ⟨i | ℓ, _⟩
    · exact le_rfl
    · simp only [g₁, f₁, g₁Val, f₁Val, Sum.elim_inr]
      have := hρ.le_n ℓ; have := hL.symbolOcc_le_rho ℓ
      have : symbolOcc L ℓ ≤ r := by
        simpa [Fintype.card_fin] using symbolOcc_le_card_rows hL.isLatinRectangle ℓ
      omega
  have hbp := Graph.isBipartition_ofBiadjMatrix (auxRowAdj L)
  have hfin : Finite E(auxRowGraph L) :=
    (Graph.finite_edgeSet_ofBiadjMatrix (auxRowAdj L)).to_subtype
  have hkn : n ≤ k := by simpa [Fintype.card_fin] using hρ.le_card
  rw [hbp.hasGFFactor_iff_cymer_kano hgf₁, cor53RowCond1_iff]
  constructor
  · rintro ⟨_, hright⟩ K
    have hsub := hright (auxRowRight L K) (auxRowRight_subset L K)
    rw [sum_auxRowRight, ← auxRowLeft_univ,
      sum_auxRowLeft L Finset.univ (fun v ↦ min (f₁Val v)
        ((auxRowGraph L).betweenEdgeCount {v}
          (Subtype.val '' (auxRowRight L K : Set V(auxRowGraph L)))))] at hsub
    exact hsub.trans_eq
      (Finset.sum_congr rfl fun i _ ↦ by simp [f₁Val, auxRowGraph_betweenEdgeCount_inl])
  · intro hc1
    refine ⟨fun A hA ↦ ?_, fun B hB ↦ ?_⟩
    · obtain ⟨I, rfl⟩ := exists_eq_auxRowLeft_of_subset L hA
      rw [sum_auxRowLeft, ← auxRowRight_univ,
        sum_auxRowRight L Finset.univ (fun v ↦ min (f₁Val v)
          ((auxRowGraph L).betweenEdgeCount {v}
            (Subtype.val '' (auxRowLeft L I : Set V(auxRowGraph L)))))]
      simp only [f₁Val, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, smul_eq_mul]
      have hsum_eq :
          ∑ ℓ : Fin k, min (r - symbolOcc L ℓ)
              ((auxRowGraph L).betweenEdgeCount {.inr ℓ}
                (Subtype.val '' (auxRowLeft L I : Set V(auxRowGraph L)))) =
            ∑ ℓ : Fin k, missingRowsForSym L I ℓ :=
        Finset.sum_congr rfl fun ℓ _ ↦ by
          rw [auxRowGraph_betweenEdgeCount_inr]
          exact Nat.min_eq_right (by
            simpa [Fintype.card_fin] using
              missingRowsForSym_le_card_sub_symbolOcc hL.isLatinRectangle I ℓ)
      rw [hsum_eq, show ∑ ℓ : Fin k, missingRowsForSym L I ℓ = I.card * (k - s) by
        simpa [Fintype.card_fin] using sum_missingRowsForSym_univ_eq hL.isLatinRectangle I]
      exact Nat.mul_le_mul_left I.card (Nat.sub_le_sub_right hkn s)
    · obtain ⟨K, rfl⟩ := exists_eq_auxRowRight_of_subset L hB
      rw [sum_auxRowRight, ← auxRowLeft_univ,
        sum_auxRowLeft L Finset.univ (fun v ↦ min (f₁Val v)
          ((auxRowGraph L).betweenEdgeCount {v}
            (Subtype.val '' (auxRowRight L K : Set V(auxRowGraph L)))))]
      exact (hc1 K).trans_eq
        (Finset.sum_congr rfl fun i _ ↦ by simp [f₁Val, auxRowGraph_betweenEdgeCount_inl])

private lemma hasGFFactor_auxRowGraph_iff_cor53RowCond2 {r s n k : ℕ}
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k}
    (hρ : IsRhoMultiplicity n ρ) (hL : IsRhoLatinRect ρ L) :
    (auxRowGraph L).HasGFFactor
        (fun v ↦ Sum.elim (fun _ ↦ n - s) (fun ℓ ↦ ρ ℓ - symbolOcc L ℓ + r - n) v.1)
        (fun v ↦ Sum.elim (fun _ ↦ n - s) (fun ℓ ↦ r - symbolOcc L ℓ) v.1) ↔
      Cor53RowCond2 r s n ρ L := by
  classical
  let g₁Val : Fin r ⊕ Fin k → ℕ :=
    Sum.elim (fun _ ↦ n - s) (fun ℓ ↦ ρ ℓ - symbolOcc L ℓ + r - n)
  let f₁Val : Fin r ⊕ Fin k → ℕ :=
    Sum.elim (fun _ ↦ n - s) (fun ℓ ↦ r - symbolOcc L ℓ)
  let g₁ : V(auxRowGraph L) → ℕ := fun v ↦ g₁Val v.1
  let f₁ : V(auxRowGraph L) → ℕ := fun v ↦ f₁Val v.1
  let z : ℕ := r + r * (n - s) + ∑ ℓ : Fin k, (ρ ℓ - symbolOcc L ℓ + r - n) + 1
  let f₁'Val : Fin r ⊕ Fin k → ℕ := Sum.elim (fun _ ↦ n - s) (fun _ ↦ z)
  let f₁' : V(auxRowGraph L) → ℕ := fun v ↦ f₁'Val v.1
  have hgf₁' : ∀ v, g₁ v ≤ f₁' v := by
    rintro ⟨i | ℓ, _⟩
    · exact le_rfl
    · simp only [g₁, f₁', g₁Val, f₁'Val, Sum.elim_inr]
      have hterm : ρ ℓ - symbolOcc L ℓ + r - n ≤
          ∑ ℓ' : Fin k, (ρ ℓ' - symbolOcc L ℓ' + r - n) :=
        Finset.single_le_sum (f := fun ℓ' : Fin k ↦ ρ ℓ' - symbolOcc L ℓ' + r - n)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ℓ)
      dsimp only [z]; omega
  have hbp := Graph.isBipartition_ofBiadjMatrix (auxRowAdj L)
  have hfin : Finite E(auxRowGraph L) :=
    (Graph.finite_edgeSet_ofBiadjMatrix (auxRowAdj L)).to_subtype
  have hf_iff : (auxRowGraph L).HasGFFactor g₁ f₁ ↔ (auxRowGraph L).HasGFFactor g₁ f₁' := by
    refine ⟨fun h ↦ h.mono_bounds (fun _ ↦ le_rfl) fun v ↦ ?_, fun h ↦ ?_⟩
    · rcases v with ⟨i | ℓ, _⟩
      · exact le_rfl
      · simp only [f₁, f₁', f₁Val, f₁'Val, Sum.elim_inr, z]; omega
    · obtain ⟨Θ, hΘ⟩ := Graph.hasGFFactor_iff.mp h
      refine Graph.hasGFFactor_iff.mpr ⟨Θ, Graph.isGFFactor_iff_degree.mpr
        ⟨hΘ.isSpanningSubgraph, fun v ↦ ⟨hΘ.degree_ge v, ?_⟩⟩⟩
      rcases v with ⟨i | ℓ, _⟩
      · exact hΘ.degree_le ⟨.inl i, _⟩
      · exact (degree_le_of_isSpanningSubgraph_ofBiadjMatrix_inr hΘ.isSpanningSubgraph ℓ).trans_eq
          (auxRowGraph_degree_inr hL.isLatinRectangle ℓ)
  have hkn : n ≤ k := by simpa [Fintype.card_fin] using hρ.le_card
  rw [hf_iff, hbp.hasGFFactor_iff_heinrich_subset hgf₁', cor53RowCond2_iff]
  have hcase_empty : ∀ I : Finset (Fin r),
      ∑ u ∈ (Graph.ofBiadjMatrixLeftFinset (auxRowAdj L) ∪
          Graph.ofBiadjMatrixRightFinset (auxRowAdj L)) \ auxRowLeft L I,
          (g₁ u -
            ((auxRowGraph L).deleteVerts
              (Subtype.val '' (auxRowLeft L I : Set V(auxRowGraph L)))).degree u.1) =
        ∑ ℓ : Fin k, ((ρ ℓ - symbolOcc L ℓ + r - n) - missingRowsForSym L Iᶜ ℓ) := by
    intro I
    have hRsdiff : Graph.ofBiadjMatrixRightFinset (auxRowAdj L) \ auxRowLeft L I =
        auxRowRight L Finset.univ := by
      rw [auxRowRight_univ]
      exact Finset.sdiff_eq_self_of_disjoint
        (hbp.disjoint.symm.mono_right (auxRowLeft_subset L I))
    rw [Finset.union_sdiff_distrib,
      Finset.sum_union (hbp.disjoint.mono Finset.sdiff_subset Finset.sdiff_subset)]
    have hLzero :
        ∑ u ∈ Graph.ofBiadjMatrixLeftFinset (auxRowAdj L) \ auxRowLeft L I,
          (g₁ u -
            ((auxRowGraph L).deleteVerts
              (Subtype.val '' (auxRowLeft L I : Set V(auxRowGraph L)))).degree u.1) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have huL : u ∈ Graph.ofBiadjMatrixLeftFinset (auxRowAdj L) := (Finset.mem_sdiff.mp hu).1
      have huNot : u ∉ auxRowLeft L I := (Finset.mem_sdiff.mp hu).2
      have hdeg_eq :
          ((auxRowGraph L).deleteVerts
            (Subtype.val '' (auxRowLeft L I : Set V(auxRowGraph L)))).degree u.1 =
          (auxRowGraph L).degree u.1 := by
        have hloopG : (auxRowGraph L).Loopless := hbp.loopless
        have hloopD :
            ((auxRowGraph L).deleteVerts
              (Subtype.val '' (auxRowLeft L I : Set V(auxRowGraph L)))).Loopless :=
          Graph.Loopless.anti Graph.deleteVerts_le
        rw [Graph.degree_eq_incidenceCount, Graph.degree_eq_incidenceCount,
          Graph.incidenceCount_def, Graph.incidenceCount_def]
        refine congrArg Set.ncard ?_
        ext e
        simp only [Graph.mem_incidenceSet, Graph.Inc, Graph.deleteVerts_isLink, Set.mem_image,
          Finset.mem_coe]
        refine ⟨fun ⟨w, hl, _, _⟩ ↦ ⟨w, hl⟩, fun ⟨w, hl⟩ ↦ ⟨w, hl,
          fun ⟨v, hv, hvu⟩ ↦ huNot (Subtype.ext hvu ▸ hv), fun ⟨v, hv, hvw⟩ ↦ ?_⟩⟩
        have hwR : (⟨w, hl.right_mem⟩ : V(auxRowGraph L)) ∈
            Graph.ofBiadjMatrixRightFinset (auxRowAdj L) :=
          hbp.mem_right_of_isLink hl huL
        have hvL : v ∈ Graph.ofBiadjMatrixLeftFinset (auxRowAdj L) := auxRowLeft_subset L I hv
        have hv_eq : v = ⟨w, hl.right_mem⟩ := Subtype.ext hvw
        exact Finset.disjoint_left.mp hbp.disjoint hvL (hv_eq ▸ hwR)
      obtain ⟨i, hi⟩ := (Graph.mem_ofBiadjMatrixLeftFinset_iff (auxRowAdj L) u).mp huL
      rw [hdeg_eq, hi, auxRowGraph_degree_inl hL.isLatinRectangle i]
      simp only [g₁, g₁Val, hi, Sum.elim_inl]; omega
    rw [hLzero, zero_add]
    have hRcongr :
        ∑ u ∈ Graph.ofBiadjMatrixRightFinset (auxRowAdj L) \ auxRowLeft L I,
            (g₁ u -
              ((auxRowGraph L).deleteVerts
                (Subtype.val '' (auxRowLeft L I : Set V(auxRowGraph L)))).degree u.1) =
          ∑ u ∈ auxRowRight L Finset.univ,
            (g₁Val u.1 - (auxRowGraph L).betweenEdgeCount {u.1}
              (Subtype.val '' (auxRowLeft L Iᶜ : Set V(auxRowGraph L)))) := by
      rw [← hRsdiff]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have huR : u ∈ Graph.ofBiadjMatrixRightFinset (auxRowAdj L) := (Finset.mem_sdiff.mp hu).1
      rw [hbp.degree_deleteVerts_right_eq_betweenEdgeCount (auxRowLeft_subset L I) huR,
        sdiff_auxRowLeft_eq_compl, Graph.betweenEdgeCount_symm]
    rw [hRcongr, sum_auxRowRight L Finset.univ (fun v ↦ g₁Val v -
      (auxRowGraph L).betweenEdgeCount {v}
        (Subtype.val '' (auxRowLeft L Iᶜ : Set V(auxRowGraph L))))]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by simp [g₁Val, auxRowGraph_betweenEdgeCount_inr]
  constructor
  · intro hdel I
    have h := hdel (auxRowLeft L I) ((auxRowLeft_subset L I).trans Finset.subset_union_left)
    rw [hcase_empty I, sum_auxRowLeft] at h; simpa [f₁'Val] using h
  · intro hc2 A hA
    let AR : Finset V(auxRowGraph L) := Graph.ofBiadjMatrixRightFinset (auxRowAdj L) ∩ A
    by_cases hne : AR.Nonempty
    · obtain ⟨y, hy⟩ := hne
      obtain ⟨ℓ, hℓ⟩ :=
        (Graph.mem_ofBiadjMatrixRightFinset_iff (auxRowAdj L) y).mp (Finset.mem_inter.mp hy).1
      have htot :
          ∑ u ∈ Graph.ofBiadjMatrixLeftFinset (auxRowAdj L) ∪
              Graph.ofBiadjMatrixRightFinset (auxRowAdj L), g₁ u =
            r * (n - s) + ∑ ℓ : Fin k, (ρ ℓ - symbolOcc L ℓ + r - n) := by
        rw [Finset.sum_union hbp.disjoint, ← auxRowLeft_univ, ← auxRowRight_univ,
          sum_auxRowLeft, sum_auxRowRight]
        simp
      have h1 :
          ∑ u ∈ (Graph.ofBiadjMatrixLeftFinset (auxRowAdj L) ∪
              Graph.ofBiadjMatrixRightFinset (auxRowAdj L)) \ A,
            (g₁ u -
              ((auxRowGraph L).deleteVerts
                (Subtype.val '' (A : Set V(auxRowGraph L)))).degree u.1) ≤
          ∑ u ∈ Graph.ofBiadjMatrixLeftFinset (auxRowAdj L) ∪
              Graph.ofBiadjMatrixRightFinset (auxRowAdj L), g₁ u :=
        (Finset.sum_le_sum fun _ _ ↦ Nat.sub_le _ _).trans
          (Finset.sum_le_sum_of_subset Finset.sdiff_subset)
      have h2 : z ≤ ∑ u ∈ A, f₁' u := by
        have hfy : f₁' y = z := by simp [f₁', f₁'Val, hℓ]
        rw [← hfy]
        exact Finset.single_le_sum (f := f₁')
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_inter.mp hy).2
      have h3 : r * (n - s) + ∑ ℓ : Fin k, (ρ ℓ - symbolOcc L ℓ + r - n) ≤ z := by
        dsimp only [z]; omega
      exact (h1.trans (htot.le.trans h3)).trans h2
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hAL : A ⊆ Graph.ofBiadjMatrixLeftFinset (auxRowAdj L) := fun u hu ↦ by
        rcases Finset.mem_union.mp (hA hu) with huL | huR
        · exact huL
        · have : u ∈ AR := Finset.mem_inter.mpr ⟨huR, hu⟩
          rw [hne] at this; exact False.elim (Finset.notMem_empty _ this)
      obtain ⟨I, rfl⟩ := exists_eq_auxRowLeft_of_subset L hAL
      rw [hcase_empty I, sum_auxRowLeft]; simpa [f₁'Val] using hc2 I

private lemma hasGFFactor_auxColGraph_iff_cor53ColCond1 {r s n k : ℕ}
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k}
    (hρ : IsRhoMultiplicity n ρ) (hL : IsRhoLatinRect ρ L) :
    (auxColGraph L).HasGFFactor
        (fun v ↦ Sum.elim (fun _ ↦ n - r) (fun ℓ ↦ ρ ℓ - symbolOcc L ℓ + s - n) v.1)
        (fun v ↦ Sum.elim (fun _ ↦ n - r) (fun ℓ ↦ s - symbolOcc L ℓ) v.1) ↔
      Cor53ColCond1 r s n ρ L := by
  have h := hasGFFactor_auxRowGraph_iff_cor53RowCond1 hρ (isRhoLatinRect_transpose hL)
  have hG : auxRowGraph (fun j i ↦ L i j) = auxColGraph L := by
    rw [auxRowGraph_def, auxRowAdj_transpose, auxColGraph_def]
  have hgf_eq :
      (auxRowGraph (fun j i ↦ L i j)).HasGFFactor
          (fun v ↦ Sum.elim (fun _ ↦ n - r)
            (fun ℓ ↦ ρ ℓ - symbolOcc (fun j i ↦ L i j) ℓ + s - n) v.1)
          (fun v ↦ Sum.elim (fun _ ↦ n - r)
            (fun ℓ ↦ s - symbolOcc (fun j i ↦ L i j) ℓ) v.1) =
        (auxColGraph L).HasGFFactor
          (fun v ↦ Sum.elim (fun _ ↦ n - r) (fun ℓ ↦ ρ ℓ - symbolOcc L ℓ + s - n) v.1)
          (fun v ↦ Sum.elim (fun _ ↦ n - r) (fun ℓ ↦ s - symbolOcc L ℓ) v.1) := by
    simp_rw [symbolOcc_transpose]
    have hcongr : ∀ {G₁ G₂ : Graph (Fin s ⊕ Fin k) (Fin s × Fin k × ℕ)}, G₁ = G₂ →
        ∀ g f : Fin s ⊕ Fin k → ℕ,
          G₁.HasGFFactor (fun v ↦ g v.1) (fun v ↦ f v.1) =
            G₂.HasGFFactor (fun v ↦ g v.1) (fun v ↦ f v.1) := by
      rintro G _ rfl _ _; rfl
    exact hcongr hG _ _
  rw [hgf_eq] at h
  simpa only [cor53RowCond1_iff, cor53ColCond1_iff, symbolOcc_transpose,
    missingSymsInRow_def, missingSymsInCol_def] using h

private lemma hasGFFactor_auxColGraph_iff_cor53ColCond2 {r s n k : ℕ}
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k}
    (hρ : IsRhoMultiplicity n ρ) (hL : IsRhoLatinRect ρ L) :
    (auxColGraph L).HasGFFactor
        (fun v ↦ Sum.elim (fun _ ↦ n - r) (fun ℓ ↦ ρ ℓ - symbolOcc L ℓ + s - n) v.1)
        (fun v ↦ Sum.elim (fun _ ↦ n - r) (fun ℓ ↦ s - symbolOcc L ℓ) v.1) ↔
      Cor53ColCond2 r s n ρ L := by
  have h := hasGFFactor_auxRowGraph_iff_cor53RowCond2 hρ (isRhoLatinRect_transpose hL)
  have hG : auxRowGraph (fun j i ↦ L i j) = auxColGraph L := by
    rw [auxRowGraph_def, auxRowAdj_transpose, auxColGraph_def]
  have hgf_eq :
      (auxRowGraph (fun j i ↦ L i j)).HasGFFactor
          (fun v ↦ Sum.elim (fun _ ↦ n - r)
            (fun ℓ ↦ ρ ℓ - symbolOcc (fun j i ↦ L i j) ℓ + s - n) v.1)
          (fun v ↦ Sum.elim (fun _ ↦ n - r)
            (fun ℓ ↦ s - symbolOcc (fun j i ↦ L i j) ℓ) v.1) =
        (auxColGraph L).HasGFFactor
          (fun v ↦ Sum.elim (fun _ ↦ n - r) (fun ℓ ↦ ρ ℓ - symbolOcc L ℓ + s - n) v.1)
          (fun v ↦ Sum.elim (fun _ ↦ n - r) (fun ℓ ↦ s - symbolOcc L ℓ) v.1) := by
    simp_rw [symbolOcc_transpose]
    have hcongr : ∀ {G₁ G₂ : Graph (Fin s ⊕ Fin k) (Fin s × Fin k × ℕ)}, G₁ = G₂ →
        ∀ g f : Fin s ⊕ Fin k → ℕ,
          G₁.HasGFFactor (fun v ↦ g v.1) (fun v ↦ f v.1) =
            G₂.HasGFFactor (fun v ↦ g v.1) (fun v ↦ f v.1) := by
      rintro G _ rfl _ _; rfl
    exact hcongr hG _ _
  rw [hgf_eq] at h
  simpa only [cor53RowCond2_iff, cor53ColCond2_iff, symbolOcc_transpose,
    missingRowsForSym_def, missingColsForSym_def] using h

/-- Under the small-multiplicity hypothesis `∀ ℓ, r + s ≤ symbolOcc L ℓ + ρ ℓ`, an `r × s`
`ρ`-latin rectangle can be completed to an `n × n` `ρ`-latin square if and only if any pair of
one row condition (`Cor53RowCond1` or `Cor53RowCond2`) and one column condition (`Cor53ColCond1`
or `Cor53ColCond2`) holds. -/
theorem tfae_canCompleteRhoLatinFin_of_small_rho {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k}
    (hρ : IsRhoMultiplicity n ρ) (hL : IsRhoLatinRect ρ L)
    (hocc : ∀ ℓ : Fin k, r + s ≤ symbolOcc L ℓ + ρ ℓ) :
    List.TFAE
      [CanCompleteRhoLatinFin hr hs ρ L,
       Cor53RowCond1 r s n ρ L ∧ Cor53ColCond1 r s n ρ L,
       Cor53RowCond1 r s n ρ L ∧ Cor53ColCond2 r s n ρ L,
       Cor53RowCond2 r s n ρ L ∧ Cor53ColCond1 r s n ρ L,
       Cor53RowCond2 r s n ρ L ∧ Cor53ColCond2 r s n ρ L] := by
  have hsplit := (canCompleteRhoLatinFin_iff_hasAuxSubgraph hr hs hρ hL).trans
    (hasAuxSubgraph_iff_rowColFactors_small_rho hL hocc)
  have hr1 := hasGFFactor_auxRowGraph_iff_cor53RowCond1 hρ hL
  have hr2 := hasGFFactor_auxRowGraph_iff_cor53RowCond2 hρ hL
  have hc1 := hasGFFactor_auxColGraph_iff_cor53ColCond1 hρ hL
  have hc2 := hasGFFactor_auxColGraph_iff_cor53ColCond2 hρ hL
  tfae_have 1 ↔ 2 := hsplit.trans (and_congr hr1 hc1)
  tfae_have 1 ↔ 3 := hsplit.trans (and_congr hr1 hc2)
  tfae_have 1 ↔ 4 := hsplit.trans (and_congr hr2 hc1)
  tfae_have 1 ↔ 5 := hsplit.trans (and_congr hr2 hc2)
  tfae_finish

end SmallRhoCorollary

/-! ### Two-sided occurrence bound completion criterion -/

section TwoSidedCorollary

/-- Every `r × s` `ρ`-latin rectangle satisfying both `∀ ℓ, r + s ≤ symbolOcc L ℓ + ρ ℓ` and
`∀ ℓ, ρ ℓ + max r s ≤ symbolOcc L ℓ + n` can be completed to an `n × n` `ρ`-latin square. -/
theorem canCompleteRhoLatinFin_of_two_sided_bound {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k}
    (hρ : IsRhoMultiplicity n ρ) (hL : IsRhoLatinRect ρ L)
    (hlow : ∀ ℓ : Fin k, r + s ≤ symbolOcc L ℓ + ρ ℓ)
    (hhigh : ∀ ℓ : Fin k, ρ ℓ + max r s ≤ symbolOcc L ℓ + n) :
    CanCompleteRhoLatinFin hr hs ρ L := by
  have hiff : CanCompleteRhoLatinFin hr hs ρ L ↔
      Cor53RowCond1 r s n ρ L ∧ Cor53ColCond1 r s n ρ L :=
    (tfae_canCompleteRhoLatinFin_of_small_rho hr hs hρ hL hlow).out 1 2
  rw [hiff, cor53RowCond1_iff, cor53ColCond1_iff]
  refine ⟨fun K ↦ ?_, fun K ↦ ?_⟩
  · rw [Finset.sum_eq_zero fun ℓ _ ↦ by
      have := hhigh ℓ; have := hL.symbolOcc_le_rho ℓ; have : r ≤ max r s := le_max_left r s; omega]
    exact Nat.zero_le _
  · rw [Finset.sum_eq_zero fun ℓ _ ↦ by
      have := hhigh ℓ; have := hL.symbolOcc_le_rho ℓ; have : s ≤ max r s := le_max_right r s; omega]
    exact Nat.zero_le _

end TwoSidedCorollary

/-! ### Concrete non-vacuity witnesses -/

section NonVacuity

/-- Positive witness for the large-occurrence criterion and symbol-count lower bounds:
`witnessRectFinFour` (`r = 1, s = 1, n = 2, k = 4, ρ = 1`) satisfies all hypotheses and
equivalent conditions of `tfae_canCompleteRhoLatinFin_of_large_occ`. -/
theorem witness_cor52_pos_finFour :
    IsRhoMultiplicity 2 (fun _ : Fin 4 ↦ 1) ∧
      IsRhoLatinRect (fun _ : Fin 4 ↦ 1) witnessRectFinFour ∧
      (∀ ℓ : Fin 4, 1 + max 1 1 ≤ symbolOcc witnessRectFinFour ℓ + 2) ∧
      CanCompleteRhoLatinFin (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
        (fun _ : Fin 4 ↦ 1) witnessRectFinFour ∧
      Cor52Cond1 1 1 2 (fun _ : Fin 4 ↦ 1) witnessRectFinFour ∧
      Cor52Cond2 1 1 2 (fun _ : Fin 4 ↦ 1) witnessRectFinFour := by
  have hocc : ∀ ℓ : Fin 4, 1 + max 1 1 ≤ symbolOcc witnessRectFinFour ℓ + 2 := by decide
  have htfae := tfae_canCompleteRhoLatinFin_of_large_occ (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
    isRhoMultiplicity_one_finFour isRhoLatinRect_witnessRectFinFour hocc
  exact ⟨isRhoMultiplicity_one_finFour, isRhoLatinRect_witnessRectFinFour, hocc,
    canCompleteRhoLatinFin_witnessRectFinFour,
    (htfae.out 1 2).mp canCompleteRhoLatinFin_witnessRectFinFour,
    (htfae.out 1 3).mp canCompleteRhoLatinFin_witnessRectFinFour⟩

/-- Positive witness with non-uniform multiplicity `ρ = ![2, 2, 2, 2, 1]` on `Fin 5` (`r = s = 1`,
`n = 3`) satisfying both one-sided occurrence bounds simultaneously, witnessing
`canCompleteRhoLatinFin_of_two_sided_bound`, `tfae_canCompleteRhoLatinFin_of_large_occ`, and
`tfae_canCompleteRhoLatinFin_of_small_rho`. -/
theorem witness_cor54_nonuniform_finFive :
    let ρ : Fin 5 → ℕ := ![2, 2, 2, 2, 1]
    let L : Fin 1 → Fin 1 → Fin 5 := fun _ _ ↦ 4
    IsRhoMultiplicity 3 ρ ∧
      IsRhoLatinRect ρ L ∧
      (∀ ℓ : Fin 5, 1 + 1 ≤ symbolOcc L ℓ + ρ ℓ) ∧
      (∀ ℓ : Fin 5, ρ ℓ + max 1 1 ≤ symbolOcc L ℓ + 3) ∧
      CanCompleteRhoLatinFin (by decide : 1 ≤ 3) (by decide : 1 ≤ 3) ρ L := by
  intro ρ L
  have hρ : IsRhoMultiplicity 3 ρ := by rw [isRhoMultiplicity_iff]; decide
  have hL : IsRhoLatinRect ρ L := by
    rw [isRhoLatinRect_iff]
    exact ⟨⟨fun _ _ _ _ ↦ Subsingleton.elim _ _, fun _ _ _ _ ↦ Subsingleton.elim _ _⟩, by decide⟩
  have hlow : ∀ ℓ : Fin 5, 1 + 1 ≤ symbolOcc L ℓ + ρ ℓ := by decide
  have hhigh : ∀ ℓ : Fin 5, ρ ℓ + max 1 1 ≤ symbolOcc L ℓ + 3 := by decide
  exact ⟨hρ, hL, hlow, hhigh,
    canCompleteRhoLatinFin_of_two_sided_bound (by decide : 1 ≤ 3) (by decide : 1 ≤ 3)
      hρ hL hlow hhigh⟩

/-- Positive witness with non-uniform multiplicity `ρ = ![3, 2, 2, 2]` on `Fin 4` (`r = s = 1`,
`n = 3`) satisfying the small-multiplicity hypothesis while failing the large-occurrence bound at
symbol `0`, so completion follows genuinely from `tfae_canCompleteRhoLatinFin_of_small_rho`. -/
theorem witness_cor53_pos_nonuniform_finFour :
    let ρ : Fin 4 → ℕ := ![3, 2, 2, 2]
    let L : Fin 1 → Fin 1 → Fin 4 := fun _ _ ↦ 1
    IsRhoMultiplicity 3 ρ ∧
      IsRhoLatinRect ρ L ∧
      (∀ ℓ : Fin 4, 1 + 1 ≤ symbolOcc L ℓ + ρ ℓ) ∧
      ¬ (ρ 0 + max 1 1 ≤ symbolOcc L 0 + 3) ∧
      CanCompleteRhoLatinFin (by decide : 1 ≤ 3) (by decide : 1 ≤ 3) ρ L := by
  intro ρ L
  have hρ : IsRhoMultiplicity 3 ρ := by rw [isRhoMultiplicity_iff]; decide
  have hL : IsRhoLatinRect ρ L := by
    rw [isRhoLatinRect_iff]
    exact ⟨⟨fun _ _ _ _ ↦ Subsingleton.elim _ _, fun _ _ _ _ ↦ Subsingleton.elim _ _⟩, by decide⟩
  have hlow : ∀ ℓ : Fin 4, 1 + 1 ≤ symbolOcc L ℓ + ρ ℓ := by decide
  have hnot_high : ¬ (ρ 0 + max 1 1 ≤ symbolOcc L 0 + 3) := by decide
  have hc1 : Cor53RowCond1 1 1 3 ρ L ∧ Cor53ColCond1 1 1 3 ρ L := by
    rw [cor53RowCond1_iff, cor53ColCond1_iff]; exact ⟨by decide, by decide⟩
  exact ⟨hρ, hL, hlow, hnot_high,
    ((tfae_canCompleteRhoLatinFin_of_small_rho (by decide : 1 ≤ 3) (by decide : 1 ≤ 3)
      hρ hL hlow).out 1 2).mpr hc1⟩

/-- Negative witness for the large-occurrence criterion: a `2 × 2` `![3, 3, 1, 1, 1]`-latin
rectangle on `Fin 5` satisfying `∀ ℓ, ρ ℓ + max 2 2 ≤ symbolOcc L ℓ + 3` that fails `Cor52Cond1`
at `I = univ`, `J = univ`, and therefore cannot complete to order `3`. -/
theorem witness_cor52_neg_finFive :
    let ρ : Fin 5 → ℕ := ![3, 3, 1, 1, 1]
    let L : Fin 2 → Fin 2 → Fin 5 := fun i j ↦ if i = j then 0 else 1
    IsRhoMultiplicity 3 ρ ∧
      IsRhoLatinRect ρ L ∧
      (∀ ℓ : Fin 5, ρ ℓ + max 2 2 ≤ symbolOcc L ℓ + 3) ∧
      ¬ Cor52Cond1 2 2 3 ρ L ∧
      ¬ CanCompleteRhoLatinFin (by decide : 2 ≤ 3) (by decide : 2 ≤ 3) ρ L := by
  intro ρ L
  have hρ : IsRhoMultiplicity 3 ρ := by rw [isRhoMultiplicity_iff]; decide
  have hL : IsRhoLatinRect ρ L := by
    rw [isRhoLatinRect_iff]; exact ⟨⟨by decide, by decide⟩, by decide⟩
  have hocc : ∀ ℓ : Fin 5, ρ ℓ + max 2 2 ≤ symbolOcc L ℓ + 3 := by decide
  have hnot_c1 : ¬ Cor52Cond1 2 2 3 ρ L := by
    rw [cor52Cond1_iff]
    intro hc1
    have hbad := hc1 (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2))
    have hcalc :
        ¬ ((Finset.univ : Finset (Fin 2)).card * (3 - 2) +
            (Finset.univ : Finset (Fin 2)).card * (3 - 2) ≤
          ∑ ℓ : Fin 5,
            min (ρ ℓ - symbolOcc L ℓ)
              (missingRowsForSym L Finset.univ ℓ + missingColsForSym L Finset.univ ℓ)) := by
      decide
    exact hcalc hbad
  have htfae := tfae_canCompleteRhoLatinFin_of_large_occ (by decide : 2 ≤ 3) (by decide : 2 ≤ 3)
    hρ hL hocc
  exact ⟨hρ, hL, hocc, hnot_c1, fun hcan ↦ hnot_c1 ((htfae.out 1 2).mp hcan)⟩

/-- Negative witness for the small-multiplicity criterion: a `2 × 2` `![4, 4, 4, 2, 2]`-latin
rectangle on `Fin 5` satisfying `∀ ℓ, 2 + 2 ≤ symbolOcc L ℓ + ρ ℓ` that fails `Cor53RowCond1` at
`K = {0, 1, 2}`, and therefore cannot complete to order `4`. -/
theorem witness_cor53_neg_finFive :
    let ρ : Fin 5 → ℕ := ![4, 4, 4, 2, 2]
    let L : Fin 2 → Fin 2 → Fin 5 := fun i j ↦ if i = j then 3 else 4
    IsRhoMultiplicity 4 ρ ∧
      IsRhoLatinRect ρ L ∧
      (∀ ℓ : Fin 5, 2 + 2 ≤ symbolOcc L ℓ + ρ ℓ) ∧
      ¬ Cor53RowCond1 2 2 4 ρ L ∧
      ¬ CanCompleteRhoLatinFin (by decide : 2 ≤ 4) (by decide : 2 ≤ 4) ρ L := by
  intro ρ L
  have hρ : IsRhoMultiplicity 4 ρ := by rw [isRhoMultiplicity_iff]; decide
  have hL : IsRhoLatinRect ρ L := by
    rw [isRhoLatinRect_iff]; exact ⟨⟨by decide, by decide⟩, by decide⟩
  have hocc : ∀ ℓ : Fin 5, 2 + 2 ≤ symbolOcc L ℓ + ρ ℓ := by decide
  have hnot_r1 : ¬ Cor53RowCond1 2 2 4 ρ L := by
    rw [cor53RowCond1_iff]
    intro hr1
    have hbad := hr1 ({0, 1, 2} : Finset (Fin 5))
    have hcalc :
        ¬ (∑ ℓ ∈ ({0, 1, 2} : Finset (Fin 5)), (ρ ℓ - symbolOcc L ℓ + 2 - 4) ≤
          ∑ i : Fin 2, min (4 - 2) (missingSymsInRow L ({0, 1, 2} : Finset (Fin 5)) i)) := by
      decide
    exact hcalc hbad
  have hiff : CanCompleteRhoLatinFin (by decide : 2 ≤ 4) (by decide : 2 ≤ 4) ρ L ↔
      Cor53RowCond1 2 2 4 ρ L ∧ Cor53ColCond1 2 2 4 ρ L :=
    (tfae_canCompleteRhoLatinFin_of_small_rho (by decide : 2 ≤ 4) (by decide : 2 ≤ 4)
      hρ hL hocc).out 1 2
  exact ⟨hρ, hL, hocc, hnot_r1, fun hcan ↦ hnot_r1 (hiff.mp hcan).1⟩

end NonVacuity

end Papers.arxiv_2201_04793
