module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lachlan Ge, Yasiru Jayasooriya, Alex Qiu, Michael Sun, Victor Yuan, "Study of Exoo's lower bound
for Ramsey number R(5,5)", arXiv:2212.12630 (2022), https://arxiv.org/abs/2212.12630. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_12630.Defs

import Papers.arxiv_2212_12630.CyclicStructure
import Papers.arxiv_2212_12630.RedStandardCases
import Papers.arxiv_2212_12630.SymmetryAndStandard

/-!
# Classification of Red $K_5$'s in $\mathrm{Cyclic}(43)$ and $K_5$-Freeness of $\mathrm{Exoo}(42)$

This module assembles the final results of Section 3 of `arXiv:2212.12630` on top of `Defs`,
`CyclicStructure`, `SymmetryAndStandard`, and `RedStandardCases`:
- Exact classification of all standard red $K_5$'s in `cyclic43Red` (`\label{allStandardRedK5s}`).
- Exact characterization and count (`43`) of all red $K_5$'s in `cyclic43Red`
  (`\label{Exactly43RedK5s}`).
- Theorem 3.1: `exoo42Red` contains no $K_5$.

## Main declarations

- `Papers.«arxiv-2212.12630».isStandardClique_cyclicRedK5_one`: unconditional witness that
  `cyclicRedK5 1` is a standard red $5$-clique in `cyclic43Red`.
- `Papers.«arxiv-2212.12630».standard_redK5_iff`: a subset of `ZMod 43` is a standard red $K_5$ in
  `cyclic43Red` iff it equals `cyclicRedK5 1`, `cyclicRedK5 0`, or `cyclicRedK5 22`.
- `Papers.«arxiv-2212.12630».cyclic43Red_isNClique_five_iff`,
  `Papers.«arxiv-2212.12630».cyclic43Red_cliqueFinset_five`, and
  `Papers.«arxiv-2212.12630».card_cyclic43Red_cliqueFinset_five`: the $5$-cliques of `cyclic43Red`
  are precisely the $43$ canonical cliques `cyclicRedK5 i`.
- `Papers.«arxiv-2212.12630».exoo42Red_cliqueFree_five`: Exoo's $42$-vertex red graph `exoo42Red`
  contains no $5$-clique.
-/

public section

namespace Papers.arxiv_2212_12630

/-! ### Exact Classification of Standard Red $K_5$'s (`\label{allStandardRedK5s}`) -/

private lemma isStandardClique_cyclicRedK5_of_one_two {i : ZMod 43}
    (h1 : (1 : ZMod 43) ∈ cyclicRedK5 i) (h2 : (2 : ZMod 43) ∈ cyclicRedK5 i) :
    IsStandardClique cyclic43Red (cyclicRedK5 i) := by
  rw [isStandardClique_def]
  refine ⟨isNClique_cyclicRedK5 i, h1, 2, h2, by decide, by decide, ?_⟩
  intro u _ v _ huv
  have hpos : 0 < ZMod.cyclicDist u v := (ZMod.cyclicDist_pos_iff u v).mpr huv
  have hval : ((2 : ZMod 43) - 1).val = 1 := by decide
  omega

/-- `cyclicRedK5 1` is a standard red $5$-clique in `cyclic43Red`, witnessing non-vacuity of
`IsStandardClique cyclic43Red`. -/
theorem isStandardClique_cyclicRedK5_one : IsStandardClique cyclic43Red (cyclicRedK5 1) :=
  isStandardClique_cyclicRedK5_of_one_two (by decide) (by decide)

/-- A subset of `ZMod 43` is a standard $5$-clique in `cyclic43Red` iff it is `cyclicRedK5 1`,
`cyclicRedK5 0`, or `cyclicRedK5 22`. -/
theorem standard_redK5_iff {s : Finset (ZMod 43)} :
    IsStandardClique cyclic43Red s ↔
      s = cyclicRedK5 1 ∨ s = cyclicRedK5 0 ∨ s = cyclicRedK5 22 := by
  constructor
  · intro hs
    have hs' := hs
    rw [isStandardClique_def] at hs'
    obtain ⟨hc, h1, a, ha, ha1, ha8, _⟩ := hs'
    have ha_ne1 : a ≠ 1 := by
      intro h
      subst h
      simp at ha1
    have ha_cases := red_neighbor_one_range_le_8 (hc.1 h1 ha ha_ne1.symm) ha1 ha8
    by_cases h2 : (2 : ZMod 43) ∈ s
    · exact standard_redK5_of_two_mem hs h2
    · by_cases h3 : (3 : ZMod 43) ∈ s
      · exact False.elim (not_standard_redK5_of_three_mem_two_notMem hs h3 h2)
      · have ha_eq8 : a = 8 := by
          rcases ha_cases with rfl | rfl | rfl
          · exact absurd ha h2
          · exact absurd ha h3
          · rfl
        exact False.elim (not_standard_redK5_of_eight_mem hs (ha_eq8 ▸ ha) h2 h3)
  · rintro (rfl | rfl | rfl)
    · exact isStandardClique_cyclicRedK5_one
    · exact isStandardClique_cyclicRedK5_of_one_two (by decide) (by decide)
    · exact isStandardClique_cyclicRedK5_of_one_two (by decide) (by decide)

/-! ### Exactly 43 Red $K_5$'s in $\mathrm{Cyclic}(43)$ and Theorem 3.1 -/

/-- A subset of `ZMod 43` is a $5$-clique in `cyclic43Red` iff it equals `cyclicRedK5 i` for some
`i : ZMod 43`. -/
theorem cyclic43Red_isNClique_five_iff {s : Finset (ZMod 43)} :
    cyclic43Red.IsNClique 5 s ↔ ∃ i : ZMod 43, s = cyclicRedK5 i := by
  constructor
  · intro hs
    obtain ⟨d, hstd⟩ := exists_standard_of_isNClique_five cyclic43Red_adj_add_right hs
    have hcases := standard_redK5_iff.mp hstd
    have hshift : ∀ j : ZMod 43, s.image (· + d) = cyclicRedK5 j → s = cyclicRedK5 (j - d) := by
      intro j hj
      have himg : (s.image (· + d)).image (· + (-d)) = (cyclicRedK5 j).image (· + (-d)) :=
        congrArg (Finset.image (· + (-d))) hj
      have hlhs : (s.image (· + d)).image (· + (-d)) = s := by
        ext x
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          simpa using hz
        · intro hx
          exact ⟨x + d, ⟨x, hx, rfl⟩, add_neg_cancel_right x d⟩
      rw [hlhs, ← cyclicRedK5_add, ← sub_eq_add_neg] at himg
      exact himg
    rcases hcases with h | h | h
    · exact ⟨1 - d, hshift 1 h⟩
    · exact ⟨0 - d, hshift 0 h⟩
    · exact ⟨22 - d, hshift 22 h⟩
  · rintro ⟨i, rfl⟩
    exact isNClique_cyclicRedK5 i

/-- The finset of all $5$-cliques in `cyclic43Red` is the image of `cyclicRedK5` over `ZMod 43`. -/
theorem cyclic43Red_cliqueFinset_five :
    cyclic43Red.cliqueFinset 5 = Finset.univ.image cyclicRedK5 := by
  ext s
  rw [SimpleGraph.mem_cliqueFinset_iff, cyclic43Red_isNClique_five_iff, Finset.mem_image]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi.symm⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, hi.symm⟩⟩

/-- There are exactly `43` red $5$-cliques in `cyclic43Red`. -/
theorem card_cyclic43Red_cliqueFinset_five : (cyclic43Red.cliqueFinset 5).card = 43 := by
  rw [cyclic43Red_cliqueFinset_five, card_image_cyclicRedK5]

/-- Theorem 3.1: Exoo's $42$-vertex red graph `exoo42Red` contains no $5$-clique. -/
theorem exoo42Red_cliqueFree_five : exoo42Red.CliqueFree 5 := by
  intro s hs
  let t : Finset (ZMod 43) := s.image Subtype.val
  have ht : cyclic43Red.IsNClique 5 t := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hne
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      have huv : u ≠ v := fun h ↦ hne (congrArg Subtype.val h)
      exact ((exoo43Red_adj_iff u.1 v.1).mp ((exoo42Red_adj_iff u v).mp (hs.1 hu hv huv))).1
    · rw [Finset.card_image_of_injective _ Subtype.val_injective]
      exact hs.2
  obtain ⟨i, hi⟩ := cyclic43Red_isNClique_five_iff.mp ht
  exact not_isNClique_exoo42Red_cyclicRedK5 i s hi hs

end Papers.arxiv_2212_12630
