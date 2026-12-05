module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Artem Pyatkin, "On
   Permutations Avoiding Partially Ordered Patterns Defined by Bipartite Graphs",
   arXiv:2204.08936, https://arxiv.org/abs/2204.08936, DOI: https://doi.org/10.37236/11199.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.PosetPattern

import Mathlib.Tactic.FinCases

/-!
# N-Patterns, Dihedral Symmetries, and Table 1 Partition

Foundational definitions, graph characterizations, symmetry orbits, and Table 1 partition for
Section 3 of Sergey Kitaev and Artem Pyatkin, *On permutations
avoiding partially ordered patterns defined by bipartite graphs* (`arXiv:2204.08936`,
`main.tex`, lines 411–846), formalized under standard Lean axioms.

## Main declarations

- `orderEmbFour`: strictly increasing `4`-position embedding `Fin 4 ↪o Fin n` built from
  `i₀ < i₁ < i₂ < i₃`.
- `nPattern`, `IsNPattern`, `allNPatterns`, `isBipartite_nPattern`, `nPattern_injective`,
  `card_allNPatterns`, `containsPosetPattern_nPattern_iff`, `avoidsPosetPattern_nPattern_iff`:
  the `24` N-shape POPs of size `4` encoded by N-words `w : Equiv.Perm (Fin 4)` (`w 0 <_P w 1`,
  `w 2 <_P w 1`, `w 2 <_P w 3`), bipartiteness, injectivity, and explicit containment/avoidance
  characterizations.
- `IsFourPathAdj`, `comparabilityGraph_nPattern_adj_iff`,
  `isNPattern_of_comparabilityGraph_fourPath`, `isNPattern_iff_comparabilityGraph_fourPath`,
  `isNPattern_of_hasseGraph_fourPath`, `isNPattern_iff_hasseGraph_fourPath`: characterization of
  `IsNPattern` as the bipartite POPs of length `4` whose comparability graph (equivalently Hasse
  graph) is a `4`-path.
- `nPattern_complement`, `nPattern_dual`, `nPattern_complement_dual`, `nWordOrbit`,
  `isWilfEquivalent_of_mem_nWordOrbit`: exact dihedral action of `complement` and `dual` on
  N-words via left/right multiplication by `Fin.revPerm`, and resulting Wilf-equivalences.
- `nWord1234` .. `nWord4321`, `NPatternWilfClass`, `nPatternWilfClass`,
  `nPatternWilfClass_eq_classOne_iff`, `nPatternWilfClass_eq_classTwo_iff`,
  `nPatternWilfClass_eq_classThree_iff`: all `24` named N-words, symmetry pairings from line 845,
  and the `14 + 8 + 2 = 24` Table 1 partition.

## Source correspondence

Corresponds to Section 3 of `main.tex`
(`arXiv:2204.08936`):
- Bipartite `4`-path reduction, N-pattern definition, and N-word encoding (lines 413–415, 462–475):
  `nPattern`, `IsNPattern`, `isBipartite_nPattern`, `nPattern_injective`, `allNPatterns`,
  `card_allNPatterns`, `isNPattern_of_comparabilityGraph_fourPath`,
  `isNPattern_iff_comparabilityGraph_fourPath`, `isNPattern_of_hasseGraph_fourPath`,
  `isNPattern_iff_hasseGraph_fourPath`.
- Trivial symmetries on N-words and Table 1 (, lines 477–846):
  `nPattern_complement`, `nPattern_dual`, `nPattern_complement_dual`, `nWordOrbit`,
  `isWilfEquivalent_of_mem_nWordOrbit`, `nWord1234` .. `nWord4321`, `NPatternWilfClass`,
  `nPatternWilfClass`, `nPatternWilfClass_eq_classOne_iff`, `nPatternWilfClass_eq_classTwo_iff`,
  `nPatternWilfClass_eq_classThree_iff`, `card_filter_nPatternWilfClass_classOne`,
  `card_filter_nPatternWilfClass_classTwo`, `card_filter_nPatternWilfClass_classThree`, and
  `witness_nPattern_defs_joint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08936

open PosetPattern

section OrderEmbFour

/-- Construct an order-embedding `Fin 4 ↪o Fin n` from four strictly increasing indices
`i₀ < i₁ < i₂ < i₃`. -/
@[expose] def orderEmbFour {n : ℕ} {i₀ i₁ i₂ i₃ : Fin n}
    (h01 : i₀ < i₁) (h12 : i₁ < i₂) (h23 : i₂ < i₃) : Fin 4 ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun a ↦ match a with | ⟨0, _⟩ => i₀ | ⟨1, _⟩ => i₁ | ⟨2, _⟩ => i₂ | ⟨3, _⟩ => i₃)
    (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      fin_cases i
      · exact h01
      · exact h12
      · exact h23)

@[simp, grind =] theorem orderEmbFour_zero {n : ℕ} {i₀ i₁ i₂ i₃ : Fin n}
    (h01 : i₀ < i₁) (h12 : i₁ < i₂) (h23 : i₂ < i₃) : orderEmbFour h01 h12 h23 0 = i₀ := rfl

@[simp, grind =] theorem orderEmbFour_one {n : ℕ} {i₀ i₁ i₂ i₃ : Fin n}
    (h01 : i₀ < i₁) (h12 : i₁ < i₂) (h23 : i₂ < i₃) : orderEmbFour h01 h12 h23 1 = i₁ := rfl

@[simp, grind =] theorem orderEmbFour_two {n : ℕ} {i₀ i₁ i₂ i₃ : Fin n}
    (h01 : i₀ < i₁) (h12 : i₁ < i₂) (h23 : i₂ < i₃) : orderEmbFour h01 h12 h23 2 = i₂ := rfl

@[simp, grind =] theorem orderEmbFour_three {n : ℕ} {i₀ i₁ i₂ i₃ : Fin n}
    (h01 : i₀ < i₁) (h12 : i₁ < i₂) (h23 : i₂ < i₃) : orderEmbFour h01 h12 h23 3 = i₃ := rfl

end OrderEmbFour

section CarrierAndGraph

/-- The N-shape partially ordered pattern of size `4` encoded by N-word `w : Equiv.Perm (Fin 4)`
(read from left-lower `w 0` through left-upper `w 1` and right-lower `w 2` to right-upper `w 3`),
with strict comparabilities `w 0 <_P w 1`, `w 2 <_P w 1`, and `w 2 <_P w 3`. -/
def nPattern (w : Equiv.Perm (Fin 4)) : PosetPattern :=
  ofStrictRel (n := 4) (by decide)
    (fun a b ↦ (a = w 0 ∧ b = w 1) ∨ (a = w 2 ∧ b = w 1) ∨ (a = w 2 ∧ b = w 3))
    (fun _ h ↦ by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact absurd (w.injective (h1.symm.trans h2)) (by decide))
    (fun _ _ _ h1 h2 ↦ by
      rcases h1 with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ <;>
        rcases h2 with ⟨hb', _⟩ | ⟨hb', _⟩ | ⟨hb', _⟩ <;>
        exact absurd (w.injective (hb.symm.trans hb')) (by decide))

theorem nPattern_def (w : Equiv.Perm (Fin 4)) :
    nPattern w =
      ofStrictRel (n := 4) (by decide)
        (fun a b ↦ (a = w 0 ∧ b = w 1) ∨ (a = w 2 ∧ b = w 1) ∨ (a = w 2 ∧ b = w 3))
        (fun _ h ↦ by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            exact absurd (w.injective (h1.symm.trans h2)) (by decide))
        (fun _ _ _ h1 h2 ↦ by
          rcases h1 with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ <;>
            rcases h2 with ⟨hb', _⟩ | ⟨hb', _⟩ | ⟨hb', _⟩ <;>
            exact absurd (w.injective (hb.symm.trans hb')) (by decide)) := by
  rfl

@[simp, grind =] theorem size_nPattern (w : Equiv.Perm (Fin 4)) : (nPattern w).size = 4 :=
  size_ofStrictRel (by decide) _ _ _

@[simp, grind =] theorem lt_nPattern_iff (w : Equiv.Perm (Fin 4))
    (a b : Fin (nPattern w).size) :
    (nPattern w).lt a b ↔
      (a.cast (size_nPattern w) = w 0 ∧ b.cast (size_nPattern w) = w 1) ∨
        (a.cast (size_nPattern w) = w 2 ∧ b.cast (size_nPattern w) = w 1) ∨
        (a.cast (size_nPattern w) = w 2 ∧ b.cast (size_nPattern w) = w 3) :=
  lt_ofStrictRel_iff (by decide) _ _ _ a b

/-- Every permutation of length strictly less than `4` avoids `nPattern w`. -/
theorem avoidCount_nPattern_of_lt (w : Equiv.Perm (Fin 4)) {n : ℕ} (hn : n < 4) :
    (nPattern w).avoidCount n = n.factorial :=
  avoidCount_of_lt (by simpa only [size_nPattern] using hn)

@[simp, grind =] theorem avoidCount_nPattern_one (w : Equiv.Perm (Fin 4)) :
    (nPattern w).avoidCount 1 = 1 := avoidCount_nPattern_of_lt w (by decide)

@[simp, grind =] theorem avoidCount_nPattern_two (w : Equiv.Perm (Fin 4)) :
    (nPattern w).avoidCount 2 = 2 := avoidCount_nPattern_of_lt w (by decide)

@[simp, grind =] theorem avoidCount_nPattern_three (w : Equiv.Perm (Fin 4)) :
    (nPattern w).avoidCount 3 = 6 := avoidCount_nPattern_of_lt w (by decide)

/-- Explicit position-order characterization of containment of `nPattern w` in `ω`. -/
theorem containsPosetPattern_nPattern_iff {n : ℕ}
    (ω : Equiv.Perm (Fin n)) (w : Equiv.Perm (Fin 4)) :
    ω.ContainsPosetPattern (nPattern w) ↔
      ∃ e : Fin 4 ↪o Fin n,
        ω (e (w 0)) < ω (e (w 1)) ∧ ω (e (w 2)) < ω (e (w 1)) ∧ ω (e (w 2)) < ω (e (w 3)) := by
  rw [Equiv.Perm.containsPosetPattern_iff]
  let castIso : Fin (nPattern w).size ≃o Fin 4 := Fin.castOrderIso (size_nPattern w)
  constructor
  · rintro ⟨e, he⟩
    rw [isEmbedding_def] at he
    refine ⟨castIso.symm.toOrderEmbedding.trans e, ?_, ?_, ?_⟩
    · refine he (castIso.symm (w 0)) (castIso.symm (w 1)) ?_
      rw [lt_nPattern_iff]; exact Or.inl ⟨by simp [castIso], by simp [castIso]⟩
    · refine he (castIso.symm (w 2)) (castIso.symm (w 1)) ?_
      rw [lt_nPattern_iff]; exact Or.inr (Or.inl ⟨by simp [castIso], by simp [castIso]⟩)
    · refine he (castIso.symm (w 2)) (castIso.symm (w 3)) ?_
      rw [lt_nPattern_iff]; exact Or.inr (Or.inr ⟨by simp [castIso], by simp [castIso]⟩)
  · rintro ⟨e, h01, h21, h23⟩
    refine ⟨castIso.toOrderEmbedding.trans e, ?_⟩
    rw [isEmbedding_def]
    intro a b hab
    rw [lt_nPattern_iff] at hab
    change ω (e (a.cast (size_nPattern w))) < ω (e (b.cast (size_nPattern w)))
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
    · exact h01
    · exact h21
    · exact h23

/-- Explicit characterization of avoidance of `nPattern w` in `ω`. -/
theorem avoidsPosetPattern_nPattern_iff {n : ℕ}
    (ω : Equiv.Perm (Fin n)) (w : Equiv.Perm (Fin 4)) :
    ω.AvoidsPosetPattern (nPattern w) ↔
      ¬ ∃ e : Fin 4 ↪o Fin n,
        ω (e (w 0)) < ω (e (w 1)) ∧ ω (e (w 2)) < ω (e (w 1)) ∧ ω (e (w 2)) < ω (e (w 3)) := by
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nPattern_iff ω w]

/-- Universal-quantifier form of avoidance of `nPattern w` in `ω`. -/
theorem avoidsPosetPattern_nPattern_iff_forall {n : ℕ}
    (ω : Equiv.Perm (Fin n)) (w : Equiv.Perm (Fin 4)) :
    ω.AvoidsPosetPattern (nPattern w) ↔
      ∀ e : Fin 4 ↪o Fin n,
        ¬ (ω (e (w 0)) < ω (e (w 1)) ∧ ω (e (w 2)) < ω (e (w 1)) ∧ ω (e (w 2)) < ω (e (w 3))) := by
  rw [avoidsPosetPattern_nPattern_iff ω w, not_exists]

/-- Every N-pattern `nPattern w` is bipartite. -/
theorem isBipartite_nPattern (w : Equiv.Perm (Fin 4)) : (nPattern w).IsBipartite := by
  rw [isBipartite_iff_not_exists_chain_three]
  rintro ⟨a, b, c, hab, hbc⟩
  rw [lt_nPattern_iff] at hab hbc
  rcases hab with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ <;>
    rcases hbc with ⟨hb', _⟩ | ⟨hb', _⟩ | ⟨hb', _⟩ <;>
    exact absurd (w.injective (hb.symm.trans hb')) (by decide)

/-- The encoding `nPattern : Equiv.Perm (Fin 4) → PosetPattern` is injective: all `24` N-words
define pairwise distinct partially ordered patterns. -/
theorem nPattern_injective : Function.Injective nPattern := by
  intro w₁ w₂ heq
  rcases ext_iff.mp heq with ⟨_, hlt⟩
  have hrel : ∀ x y : Fin 4,
      ((x = w₁ 0 ∧ y = w₁ 1) ∨ (x = w₁ 2 ∧ y = w₁ 1) ∨ (x = w₁ 2 ∧ y = w₁ 3)) ↔
        ((x = w₂ 0 ∧ y = w₂ 1) ∨ (x = w₂ 2 ∧ y = w₂ 1) ∨ (x = w₂ 2 ∧ y = w₂ 3)) := fun x y ↦ by
    simpa only [lt_nPattern_iff, Fin.cast_cast, Fin.cast_eq_self] using
      hlt (x.cast (size_nPattern w₁).symm) (y.cast (size_nPattern w₁).symm)
  have hw2 : w₁ 2 = w₂ 2 := by
    have h21 := (hrel (w₁ 2) (w₁ 1)).mp (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have h23 := (hrel (w₁ 2) (w₁ 3)).mp (Or.inr (Or.inr ⟨rfl, rfl⟩))
    rcases h21 with ⟨_, h1eq⟩ | ⟨h2eq, _⟩ | ⟨h2eq, _⟩
    · rcases h23 with ⟨_, h3eq⟩ | ⟨h2eq, _⟩ | ⟨h2eq, _⟩
      · exact absurd (w₁.injective (h1eq.trans h3eq.symm)) (by decide)
      · exact h2eq
      · exact h2eq
    · exact h2eq
    · exact h2eq
  have hw1 : w₁ 1 = w₂ 1 := by
    rcases (hrel (w₁ 0) (w₁ 1)).mp (Or.inl ⟨rfl, rfl⟩) with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨h0, _⟩
    · exact h1
    · exact h1
    · exact absurd (w₁.injective (h0.trans hw2.symm)) (by decide)
  have hw0 : w₁ 0 = w₂ 0 := by
    rcases (hrel (w₁ 0) (w₁ 1)).mp (Or.inl ⟨rfl, rfl⟩) with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    · exact h0
    · exact absurd (w₁.injective (h0.trans hw2.symm)) (by decide)
    · exact absurd (w₁.injective (h0.trans hw2.symm)) (by decide)
  have hw3 : w₁ 3 = w₂ 3 := by
    rcases (hrel (w₁ 2) (w₁ 3)).mp (Or.inr (Or.inr ⟨rfl, rfl⟩)) with ⟨_, h3⟩ | ⟨_, h3⟩ | ⟨_, h3⟩
    · exact absurd (w₁.injective (h3.trans hw1.symm)) (by decide)
    · exact absurd (w₁.injective (h3.trans hw1.symm)) (by decide)
    · exact h3
  ext i
  fin_cases i <;> simp [hw0, hw1, hw2, hw3]

/-- Predicate characterizing N-patterns among partially ordered patterns. -/
def IsNPattern (p : PosetPattern) : Prop := ∃ w : Equiv.Perm (Fin 4), p = nPattern w

theorem isNPattern_def (p : PosetPattern) :
    IsNPattern p ↔ ∃ w : Equiv.Perm (Fin 4), p = nPattern w := by
  rfl

@[simp, grind .] theorem isNPattern_nPattern (w : Equiv.Perm (Fin 4)) : IsNPattern (nPattern w) :=
  ⟨w, rfl⟩

/-- The `24`-element finset of all N-patterns. -/
def allNPatterns : Finset PosetPattern := Finset.univ.map ⟨nPattern, nPattern_injective⟩

theorem allNPatterns_def : allNPatterns = Finset.univ.map ⟨nPattern, nPattern_injective⟩ := by
  rfl

@[simp, grind =] theorem mem_allNPatterns (p : PosetPattern) :
    p ∈ allNPatterns ↔ IsNPattern p := by
  simp only [allNPatterns_def, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
    true_and, isNPattern_def, eq_comm]

/-- There are `24` pairwise distinct N-patterns. -/
@[simp, grind =] theorem card_allNPatterns : allNPatterns.card = 24 := by
  rw [allNPatterns_def, Finset.card_map, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  decide

/-- Undirected adjacency relation of the `4`-vertex path `v 0 — v 1 — v 2 — v 3` on `Fin 4`. -/
def IsFourPathAdj (v : Equiv.Perm (Fin 4)) (x y : Fin 4) : Prop :=
  (x = v 0 ∧ y = v 1) ∨ (x = v 1 ∧ y = v 0) ∨
    (x = v 1 ∧ y = v 2) ∨ (x = v 2 ∧ y = v 1) ∨
    (x = v 2 ∧ y = v 3) ∨ (x = v 3 ∧ y = v 2)

theorem isFourPathAdj_def (v : Equiv.Perm (Fin 4)) (x y : Fin 4) :
    IsFourPathAdj v x y ↔
      (x = v 0 ∧ y = v 1) ∨ (x = v 1 ∧ y = v 0) ∨
        (x = v 1 ∧ y = v 2) ∨ (x = v 2 ∧ y = v 1) ∨
        (x = v 2 ∧ y = v 3) ∨ (x = v 3 ∧ y = v 2) := by
  rfl

private lemma isFourPathAdj_mul_revPerm_iff (v : Equiv.Perm (Fin 4)) (x y : Fin 4) :
    IsFourPathAdj (v * Fin.revPerm) x y ↔ IsFourPathAdj v x y := by
  let u : Equiv.Perm (Fin 4) := v * Fin.revPerm
  have h0 : u 0 = v 3 := rfl
  have h1 : u 1 = v 2 := rfl
  have h2 : u 2 = v 1 := rfl
  have h3 : u 3 = v 0 := rfl
  change IsFourPathAdj u x y ↔ IsFourPathAdj v x y
  rw [isFourPathAdj_def, isFourPathAdj_def, h0, h1, h2, h3]
  tauto

/-- The comparability graph of `nPattern w` is the `4`-path `w 0 — w 1 — w 2 — w 3`. -/
theorem comparabilityGraph_nPattern_adj_iff (w : Equiv.Perm (Fin 4))
    (a b : Fin (nPattern w).size) :
    (nPattern w).comparabilityGraph.Adj a b ↔
      IsFourPathAdj w (a.cast (size_nPattern w)) (b.cast (size_nPattern w)) := by
  rw [comparabilityGraph_adj_iff, lt_nPattern_iff, lt_nPattern_iff, isFourPathAdj_def]
  tauto

private lemma eq_nPattern_of_fourPath_of_lt {p : PosetPattern} (hsz : p.size = 4)
    (hbip : p.IsBipartite) (v : Equiv.Perm (Fin 4))
    (hpath : ∀ a b : Fin p.size,
      p.comparabilityGraph.Adj a b ↔ IsFourPathAdj v (a.cast hsz) (b.cast hsz))
    (hlt21 : p.lt ((v 2).cast hsz.symm) ((v 1).cast hsz.symm)) :
    p = nPattern v := by
  have hno := (isBipartite_iff_not_exists_chain_three p).mp hbip
  let v' : Fin 4 → Fin p.size := fun i ↦ (v i).cast hsz.symm
  have hcast : ∀ i : Fin 4, (v' i).cast hsz = v i := fun i ↦ by simp [v']
  have hadj01 : p.comparabilityGraph.Adj (v' 0) (v' 1) := by
    rw [hpath, hcast, hcast, isFourPathAdj_def]; exact Or.inl ⟨rfl, rfl⟩
  have hlt01 : p.lt (v' 0) (v' 1) :=
    ((comparabilityGraph_adj_iff p _ _).mp hadj01).elim id fun h ↦
      absurd ⟨v' 2, v' 1, v' 0, hlt21, h⟩ hno
  have hadj23 : p.comparabilityGraph.Adj (v' 2) (v' 3) := by
    rw [hpath, hcast, hcast, isFourPathAdj_def]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have hlt23 : p.lt (v' 2) (v' 3) :=
    ((comparabilityGraph_adj_iff p _ _).mp hadj23).elim id fun h ↦
      absurd ⟨v' 3, v' 2, v' 1, h, hlt21⟩ hno
  have hv_eq : ∀ x : Fin p.size, ∀ i : Fin 4, x.cast hsz = v i → x = v' i := fun x i hx ↦ by
    apply Fin.cast_injective hsz; rw [hx, hcast]
  refine eq_of_size_eq_lt (hsz.trans (size_nPattern v).symm) fun a b ↦ ?_
  rw [lt_nPattern_iff]
  simp only [Fin.cast_cast]
  constructor
  · intro hab
    have hadj := (isFourPathAdj_def v _ _).mp
      ((hpath a b).mp ((comparabilityGraph_adj_iff p a b).mpr (Or.inl hab)))
    rcases hadj with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨ha, hb⟩
    · rw [hv_eq a 1 ha, hv_eq b 0 hb] at hab; exact absurd hab (p.lt_asymm hlt01)
    · rw [hv_eq a 1 ha, hv_eq b 2 hb] at hab; exact absurd hab (p.lt_asymm hlt21)
    · exact Or.inr (Or.inl ⟨ha, hb⟩)
    · exact Or.inr (Or.inr ⟨ha, hb⟩)
    · rw [hv_eq a 3 ha, hv_eq b 2 hb] at hab; exact absurd hab (p.lt_asymm hlt23)
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩)
    · rw [hv_eq a 0 ha, hv_eq b 1 hb]; exact hlt01
    · rw [hv_eq a 2 ha, hv_eq b 1 hb]; exact hlt21
    · rw [hv_eq a 2 ha, hv_eq b 3 hb]; exact hlt23

/-- Any bipartite partially ordered pattern of size `4` whose comparability graph is a `4`-path
is an N-pattern. -/
theorem isNPattern_of_comparabilityGraph_fourPath {p : PosetPattern} (hsz : p.size = 4)
    (hbip : p.IsBipartite)
    (hpath : ∃ v : Equiv.Perm (Fin 4), ∀ a b : Fin p.size,
      p.comparabilityGraph.Adj a b ↔
        (a.cast hsz = v 0 ∧ b.cast hsz = v 1) ∨ (a.cast hsz = v 1 ∧ b.cast hsz = v 0) ∨
          (a.cast hsz = v 1 ∧ b.cast hsz = v 2) ∨ (a.cast hsz = v 2 ∧ b.cast hsz = v 1) ∨
          (a.cast hsz = v 2 ∧ b.cast hsz = v 3) ∨ (a.cast hsz = v 3 ∧ b.cast hsz = v 2)) :
    IsNPattern p := by
  rcases hpath with ⟨v, hv⟩
  have hv' : ∀ a b : Fin p.size,
      p.comparabilityGraph.Adj a b ↔ IsFourPathAdj v (a.cast hsz) (b.cast hsz) :=
    fun a b ↦ (hv a b).trans (isFourPathAdj_def v _ _).symm
  have hadj12 : p.comparabilityGraph.Adj ((v 1).cast hsz.symm) ((v 2).cast hsz.symm) := by
    rw [hv', isFourPathAdj_def]; exact Or.inr (Or.inr (Or.inl ⟨by simp, by simp⟩))
  rcases (comparabilityGraph_adj_iff p _ _).mp hadj12 with hlt12 | hlt21
  · let u : Equiv.Perm (Fin 4) := v * Fin.revPerm
    have hu2 : u 2 = v 1 := rfl
    have hu1 : u 1 = v 2 := rfl
    refine ⟨u, eq_nPattern_of_fourPath_of_lt hsz hbip u
      (fun a b ↦ (hv' a b).trans (isFourPathAdj_mul_revPerm_iff v _ _).symm) ?_⟩
    rw [hu2, hu1]; exact hlt12
  · exact ⟨v, eq_nPattern_of_fourPath_of_lt hsz hbip v hv' hlt21⟩

/-- Exact characterization: a POP is an N-pattern if and only if it has size `4`, is bipartite,
and its comparability graph is a `4`-path. -/
theorem isNPattern_iff_comparabilityGraph_fourPath (p : PosetPattern) :
    IsNPattern p ↔
      ∃ hsz : p.size = 4, p.IsBipartite ∧
        ∃ v : Equiv.Perm (Fin 4), ∀ a b : Fin p.size,
          p.comparabilityGraph.Adj a b ↔ IsFourPathAdj v (a.cast hsz) (b.cast hsz) := by
  refine ⟨fun ⟨w, h⟩ ↦ h ▸ ⟨size_nPattern w, isBipartite_nPattern w, w,
    comparabilityGraph_nPattern_adj_iff w⟩, fun ⟨hsz, hbip, v, hv⟩ ↦
    isNPattern_of_comparabilityGraph_fourPath hsz hbip
      ⟨v, fun a b ↦ (hv a b).trans (isFourPathAdj_def v _ _)⟩⟩

/-- Any bipartite partially ordered pattern of size `4` whose Hasse graph is a `4`-path is an
N-pattern. -/
theorem isNPattern_of_hasseGraph_fourPath {p : PosetPattern} (hsz : p.size = 4)
    (hbip : p.IsBipartite)
    (hpath : ∃ v : Equiv.Perm (Fin 4), ∀ a b : Fin p.size,
      p.hasseGraph.Adj a b ↔
        (a.cast hsz = v 0 ∧ b.cast hsz = v 1) ∨ (a.cast hsz = v 1 ∧ b.cast hsz = v 0) ∨
          (a.cast hsz = v 1 ∧ b.cast hsz = v 2) ∨ (a.cast hsz = v 2 ∧ b.cast hsz = v 1) ∨
          (a.cast hsz = v 2 ∧ b.cast hsz = v 3) ∨ (a.cast hsz = v 3 ∧ b.cast hsz = v 2)) :
    IsNPattern p := by
  rw [hasseGraph_eq_comparabilityGraph_of_isBipartite hbip] at hpath
  exact isNPattern_of_comparabilityGraph_fourPath hsz hbip hpath

/-- Exact characterization of `IsNPattern` via the Hasse graph being a `4`-path. -/
theorem isNPattern_iff_hasseGraph_fourPath (p : PosetPattern) :
    IsNPattern p ↔
      ∃ hsz : p.size = 4, p.IsBipartite ∧
        ∃ v : Equiv.Perm (Fin 4), ∀ a b : Fin p.size,
          p.hasseGraph.Adj a b ↔ IsFourPathAdj v (a.cast hsz) (b.cast hsz) := by
  rw [isNPattern_iff_comparabilityGraph_fourPath]
  refine exists_congr fun hsz ↦ and_congr_right fun hbip ↦ ?_
  rw [hasseGraph_eq_comparabilityGraph_of_isBipartite hbip]

end CarrierAndGraph

section SymmetriesAndTableOne

private lemma cast_rev_eq {m n : ℕ} (h : m = n) (a : Fin m) : a.rev.cast h = (a.cast h).rev := by
  subst h; rfl

/-- Label-complementing an N-pattern complements the values of its N-word (`Fin.revPerm * w`). -/
@[simp, grind =] theorem nPattern_complement (w : Equiv.Perm (Fin 4)) :
    (nPattern w).complement = nPattern (Fin.revPerm * w) := by
  refine eq_of_size_eq_lt (by simp) fun a b ↦ ?_
  rw [lt_complement_iff, lt_nPattern_iff, lt_nPattern_iff]
  have hrev_eq : ∀ (x y : Fin 4), x.rev = y ↔ x = y.rev :=
    fun x y ↦ ⟨fun h ↦ by rw [← h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
  simp only [cast_rev_eq, Fin.cast_cast, hrev_eq, Equiv.Perm.mul_apply, Fin.revPerm_apply]

/-- Flipping an N-pattern upside down (`dual`) reverses its N-word (`w * Fin.revPerm`). -/
@[simp, grind =] theorem nPattern_dual (w : Equiv.Perm (Fin 4)) :
    (nPattern w).dual = nPattern (w * Fin.revPerm) := by
  let u : Equiv.Perm (Fin 4) := w * Fin.revPerm
  have h0 : u 0 = w 3 := rfl
  have h1 : u 1 = w 2 := rfl
  have h2 : u 2 = w 1 := rfl
  have h3 : u 3 = w 0 := rfl
  change (nPattern w).dual = nPattern u
  refine eq_of_size_eq_lt (by simp) fun a b ↦ ?_
  rw [lt_dual_iff, lt_nPattern_iff, lt_nPattern_iff]
  simp only [Fin.cast_cast, h0, h1, h2, h3]
  tauto

/-- Flipping an N-pattern horizontally and complementing its labels conjugates its N-word by
`Fin.revPerm`. -/
theorem nPattern_complement_dual (w : Equiv.Perm (Fin 4)) :
    (nPattern w).complement.dual = nPattern (Fin.revPerm * w * Fin.revPerm) := by
  rw [nPattern_complement, nPattern_dual]

/-- Label-complementation preserves `IsNPattern`. -/
theorem isNPattern_complement_iff (p : PosetPattern) :
    IsNPattern p.complement ↔ IsNPattern p := by
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨w, h⟩ ↦ h ▸ ⟨Fin.revPerm * w, nPattern_complement w⟩⟩
  have hp := congrArg complement hw
  rw [complement_complement, nPattern_complement] at hp
  exact ⟨Fin.revPerm * w, hp⟩

/-- Order-duality preserves `IsNPattern`. -/
theorem isNPattern_dual_iff (p : PosetPattern) :
    IsNPattern p.dual ↔ IsNPattern p := by
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨w, h⟩ ↦ h ▸ ⟨w * Fin.revPerm, nPattern_dual w⟩⟩
  have hp := congrArg dual hw
  rw [dual_dual, nPattern_dual] at hp
  exact ⟨w * Fin.revPerm, hp⟩

/-- Left-multiplying an N-word by `Fin.revPerm` preserves Wilf-equivalence. -/
theorem isWilfEquivalent_nPattern_revPerm_mul (w : Equiv.Perm (Fin 4)) :
    (nPattern w).IsWilfEquivalent (nPattern (Fin.revPerm * w)) := by
  rw [← nPattern_complement]; exact isWilfEquivalent_complement _

/-- Reversing an N-word (`w * Fin.revPerm`) preserves Wilf-equivalence. -/
theorem isWilfEquivalent_nPattern_mul_revPerm (w : Equiv.Perm (Fin 4)) :
    (nPattern w).IsWilfEquivalent (nPattern (w * Fin.revPerm)) := by
  rw [← nPattern_dual]; exact isWilfEquivalent_dual _

/-- Conjugating an N-word by `Fin.revPerm` preserves Wilf-equivalence. -/
theorem isWilfEquivalent_nPattern_revPerm_conj (w : Equiv.Perm (Fin 4)) :
    (nPattern w).IsWilfEquivalent (nPattern (Fin.revPerm * w * Fin.revPerm)) := by
  rw [← nPattern_complement_dual]
  exact (isWilfEquivalent_complement _).trans (isWilfEquivalent_dual _)

/-- The trivial-symmetry orbit `{w, revPerm * w, w * revPerm, revPerm * w * revPerm}` of an N-word
`w : Equiv.Perm (Fin 4)`. -/
@[expose] def nWordOrbit (w : Equiv.Perm (Fin 4)) : Finset (Equiv.Perm (Fin 4)) :=
  {w, Fin.revPerm * w, w * Fin.revPerm, Fin.revPerm * w * Fin.revPerm}

theorem nWordOrbit_def (w : Equiv.Perm (Fin 4)) :
    nWordOrbit w = {w, Fin.revPerm * w, w * Fin.revPerm, Fin.revPerm * w * Fin.revPerm} := rfl

@[simp, grind =] theorem mem_nWordOrbit_iff {u w : Equiv.Perm (Fin 4)} :
    u ∈ nWordOrbit w ↔
      u = w ∨ u = Fin.revPerm * w ∨ u = w * Fin.revPerm ∨ u = Fin.revPerm * w * Fin.revPerm := by
  simp [nWordOrbit_def]

/-- Every N-word belongs to its own symmetry orbit. -/
theorem self_mem_nWordOrbit (w : Equiv.Perm (Fin 4)) : w ∈ nWordOrbit w := by simp

/-- Symmetry of membership in `nWordOrbit`. -/
theorem mem_nWordOrbit_comm {u w : Equiv.Perm (Fin 4)} :
    u ∈ nWordOrbit w ↔ w ∈ nWordOrbit u := by revert u w; decide

/-- Any N-word in `nWordOrbit w` defines an N-pattern Wilf-equivalent to `nPattern w`. -/
theorem isWilfEquivalent_of_mem_nWordOrbit {u w : Equiv.Perm (Fin 4)} (h : u ∈ nWordOrbit w) :
    (nPattern u).IsWilfEquivalent (nPattern w) := by
  rcases mem_nWordOrbit_iff.mp h with rfl | rfl | rfl | rfl
  · exact IsWilfEquivalent.refl _
  · exact (isWilfEquivalent_nPattern_revPerm_mul w).symm
  · exact (isWilfEquivalent_nPattern_mul_revPerm w).symm
  · exact (isWilfEquivalent_nPattern_revPerm_conj w).symm

/-- The N-word **1234** (`0 ↦ 0, 1 ↦ 1, 2 ↦ 2, 3 ↦ 3`). -/
@[expose] def nWord1234 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [1, 2, 3, 4] (by decide) (by decide) (by decide)).perm
/-- The N-word **1243** (`0 ↦ 0, 1 ↦ 1, 2 ↦ 3, 3 ↦ 2`). -/
@[expose] def nWord1243 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [1, 2, 4, 3] (by decide) (by decide) (by decide)).perm
/-- The N-word **1324** (`0 ↦ 0, 1 ↦ 2, 2 ↦ 1, 3 ↦ 3`). -/
@[expose] def nWord1324 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [1, 3, 2, 4] (by decide) (by decide) (by decide)).perm
/-- The N-word **1342** (`0 ↦ 0, 1 ↦ 2, 2 ↦ 3, 3 ↦ 1`). -/
@[expose] def nWord1342 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [1, 3, 4, 2] (by decide) (by decide) (by decide)).perm
/-- The N-word **1423** (`0 ↦ 0, 1 ↦ 3, 2 ↦ 1, 3 ↦ 2`). -/
@[expose] def nWord1423 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [1, 4, 2, 3] (by decide) (by decide) (by decide)).perm
/-- The N-word **1432** (`0 ↦ 0, 1 ↦ 3, 2 ↦ 2, 3 ↦ 1`). -/
@[expose] def nWord1432 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [1, 4, 3, 2] (by decide) (by decide) (by decide)).perm
/-- The N-word **2134** (`0 ↦ 1, 1 ↦ 0, 2 ↦ 2, 3 ↦ 3`). -/
@[expose] def nWord2134 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [2, 1, 3, 4] (by decide) (by decide) (by decide)).perm
/-- The N-word **2143** (`0 ↦ 1, 1 ↦ 0, 2 ↦ 3, 3 ↦ 2`). -/
@[expose] def nWord2143 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [2, 1, 4, 3] (by decide) (by decide) (by decide)).perm
/-- The N-word **2314** (`0 ↦ 1, 1 ↦ 2, 2 ↦ 0, 3 ↦ 3`). -/
@[expose] def nWord2314 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [2, 3, 1, 4] (by decide) (by decide) (by decide)).perm
/-- The N-word **2341** (`0 ↦ 1, 1 ↦ 2, 2 ↦ 3, 3 ↦ 0`). -/
@[expose] def nWord2341 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [2, 3, 4, 1] (by decide) (by decide) (by decide)).perm
/-- The N-word **2413** (`0 ↦ 1, 1 ↦ 3, 2 ↦ 0, 3 ↦ 2`). -/
@[expose] def nWord2413 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [2, 4, 1, 3] (by decide) (by decide) (by decide)).perm
/-- The N-word **2431** (`0 ↦ 1, 1 ↦ 3, 2 ↦ 2, 3 ↦ 0`). -/
@[expose] def nWord2431 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [2, 4, 3, 1] (by decide) (by decide) (by decide)).perm
/-- The N-word **3124** (`0 ↦ 2, 1 ↦ 0, 2 ↦ 1, 3 ↦ 3`). -/
@[expose] def nWord3124 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [3, 1, 2, 4] (by decide) (by decide) (by decide)).perm
/-- The N-word **3142** (`0 ↦ 2, 1 ↦ 0, 2 ↦ 3, 3 ↦ 1`). -/
@[expose] def nWord3142 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [3, 1, 4, 2] (by decide) (by decide) (by decide)).perm
/-- The N-word **3214** (`0 ↦ 2, 1 ↦ 1, 2 ↦ 0, 3 ↦ 3`). -/
@[expose] def nWord3214 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [3, 2, 1, 4] (by decide) (by decide) (by decide)).perm
/-- The N-word **3241** (`0 ↦ 2, 1 ↦ 1, 2 ↦ 3, 3 ↦ 0`). -/
@[expose] def nWord3241 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [3, 2, 4, 1] (by decide) (by decide) (by decide)).perm
/-- The N-word **3412** (`0 ↦ 2, 1 ↦ 3, 2 ↦ 0, 3 ↦ 1`). -/
@[expose] def nWord3412 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [3, 4, 1, 2] (by decide) (by decide) (by decide)).perm
/-- The N-word **3421** (`0 ↦ 2, 1 ↦ 3, 2 ↦ 1, 3 ↦ 0`). -/
@[expose] def nWord3421 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [3, 4, 2, 1] (by decide) (by decide) (by decide)).perm
/-- The N-word **4123** (`0 ↦ 3, 1 ↦ 0, 2 ↦ 1, 3 ↦ 2`). -/
@[expose] def nWord4123 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [4, 1, 2, 3] (by decide) (by decide) (by decide)).perm
/-- The N-word **4132** (`0 ↦ 3, 1 ↦ 0, 2 ↦ 2, 3 ↦ 1`). -/
@[expose] def nWord4132 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [4, 1, 3, 2] (by decide) (by decide) (by decide)).perm
/-- The N-word **4213** (`0 ↦ 3, 1 ↦ 1, 2 ↦ 0, 3 ↦ 2`). -/
@[expose] def nWord4213 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [4, 2, 1, 3] (by decide) (by decide) (by decide)).perm
/-- The N-word **4231** (`0 ↦ 3, 1 ↦ 1, 2 ↦ 2, 3 ↦ 0`). -/
@[expose] def nWord4231 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [4, 2, 3, 1] (by decide) (by decide) (by decide)).perm
/-- The N-word **4312** (`0 ↦ 3, 1 ↦ 2, 2 ↦ 0, 3 ↦ 1`). -/
@[expose] def nWord4312 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [4, 3, 1, 2] (by decide) (by decide) (by decide)).perm
/-- The N-word **4321** (`0 ↦ 3, 1 ↦ 2, 2 ↦ 1, 3 ↦ 0`). -/
@[expose] def nWord4321 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [4, 3, 2, 1] (by decide) (by decide) (by decide)).perm

/-- Conjugacy pairings under `Fin.revPerm * · * Fin.revPerm` of the twelve N-words having `1` to
the left of `4`: `1423 ↔ 2314`, `1432 ↔ 3214`, `1342 ↔ 3124`, `1243 ↔ 2134`, and self-conjugacy of
`1234`, `1324`, `2143`, and `3142`. -/
theorem nWord_revPerm_conj_pairings :
    Fin.revPerm * nWord1423 * Fin.revPerm = nWord2314 ∧
      Fin.revPerm * nWord2314 * Fin.revPerm = nWord1423 ∧
      Fin.revPerm * nWord1432 * Fin.revPerm = nWord3214 ∧
      Fin.revPerm * nWord3214 * Fin.revPerm = nWord1432 ∧
      Fin.revPerm * nWord1342 * Fin.revPerm = nWord3124 ∧
      Fin.revPerm * nWord3124 * Fin.revPerm = nWord1342 ∧
      Fin.revPerm * nWord1243 * Fin.revPerm = nWord2134 ∧
      Fin.revPerm * nWord2134 * Fin.revPerm = nWord1243 ∧
      Fin.revPerm * nWord1234 * Fin.revPerm = nWord1234 ∧
      Fin.revPerm * nWord1324 * Fin.revPerm = nWord1324 ∧
      Fin.revPerm * nWord2143 * Fin.revPerm = nWord2143 ∧
      Fin.revPerm * nWord3142 * Fin.revPerm = nWord3142 := by decide

/-- Explicit decomposition of the eight dihedral symmetry orbits of N-words. -/
theorem nWordOrbit_tableOne_rows :
    nWordOrbit nWord2134 = {nWord2134, nWord3421, nWord1243, nWord4312} ∧
      nWordOrbit nWord2143 = {nWord2143, nWord3412} ∧
      nWordOrbit nWord1234 = {nWord1234, nWord4321} ∧
      nWordOrbit nWord1324 = {nWord1324, nWord4231} ∧
      nWordOrbit nWord1432 = {nWord1432, nWord4123, nWord3214, nWord2341} ∧
      nWordOrbit nWord3124 = {nWord3124, nWord2431, nWord1342, nWord4213} ∧
      nWordOrbit nWord1423 = {nWord1423, nWord4132, nWord2314, nWord3241} ∧
      nWordOrbit nWord3142 = {nWord3142, nWord2413} := by decide

/-- Every N-word belongs to the trivial-symmetry orbit of one of the eight canonical N-word
representatives `{2134, 2143, 1234, 1324, 1432, 3124, 1423, 3142}`. -/
theorem exists_tableOne_rep_mem_nWordOrbit (w : Equiv.Perm (Fin 4)) :
    ∃ r ∈ ({nWord2134, nWord2143, nWord1234, nWord1324, nWord1432, nWord3124, nWord1423,
        nWord3142} : Finset (Equiv.Perm (Fin 4))), w ∈ nWordOrbit r := by
  revert w; decide

/-- Enumeration tag for the three Wilf-equivalence classes of N-patterns. -/
inductive NPatternWilfClass where
  /-- First N-pattern Wilf-equivalence class (`14` N-patterns, OEIS A111277). -/
  | classOne
  /-- Second N-pattern Wilf-equivalence class (`8` N-patterns, OEIS A052544). -/
  | classTwo
  /-- Third N-pattern Wilf-equivalence class (`2` N-patterns: `3142` and `2413`). -/
  | classThree
  deriving DecidableEq

/-- Finite enumeration of the three N-pattern Wilf-equivalence classes. -/
instance instFintypeNPatternWilfClass : Fintype NPatternWilfClass where
  elems := {.classOne, .classTwo, .classThree}
  complete x := by cases x <;> decide

/-- Assignment of each N-word `w : Equiv.Perm (Fin 4)` to its N-pattern Wilf-equivalence class. -/
@[expose] def nPatternWilfClass (w : Equiv.Perm (Fin 4)) : NPatternWilfClass :=
  if w ∈ nWordOrbit nWord3142 then .classThree
  else if w ∈ nWordOrbit nWord3124 ∪ nWordOrbit nWord1423 then .classTwo
  else .classOne

theorem nPatternWilfClass_def (w : Equiv.Perm (Fin 4)) :
    nPatternWilfClass w =
      if w ∈ nWordOrbit nWord3142 then .classThree
      else if w ∈ nWordOrbit nWord3124 ∪ nWordOrbit nWord1423 then .classTwo
      else .classOne := rfl

@[simp, grind =] theorem nPatternWilfClass_revPerm_mul (w : Equiv.Perm (Fin 4)) :
    nPatternWilfClass (Fin.revPerm * w) = nPatternWilfClass w := by revert w; decide

@[simp, grind =] theorem nPatternWilfClass_mul_revPerm (w : Equiv.Perm (Fin 4)) :
    nPatternWilfClass (w * Fin.revPerm) = nPatternWilfClass w := by revert w; decide

/-- Conjugating an N-word by `Fin.revPerm` preserves `nPatternWilfClass`. -/
theorem nPatternWilfClass_revPerm_conj (w : Equiv.Perm (Fin 4)) :
    nPatternWilfClass (Fin.revPerm * w * Fin.revPerm) = nPatternWilfClass w := by
  rw [nPatternWilfClass_mul_revPerm, nPatternWilfClass_revPerm_mul]

/-- Any N-word in `nWordOrbit w` has the same `nPatternWilfClass` as `w`. -/
theorem nPatternWilfClass_eq_of_mem_nWordOrbit {u w : Equiv.Perm (Fin 4)} (h : u ∈ nWordOrbit w) :
    nPatternWilfClass u = nPatternWilfClass w := by revert u w h; decide

/-- `nPatternWilfClass w = .classOne` iff `w` lies in the trivial-symmetry orbit of
`{2134, 2143, 1234, 1324, 1432}`. -/
theorem nPatternWilfClass_eq_classOne_iff (w : Equiv.Perm (Fin 4)) :
    nPatternWilfClass w = .classOne ↔
      ∃ r ∈ ({nWord2134, nWord2143, nWord1234, nWord1324, nWord1432} :
          Finset (Equiv.Perm (Fin 4))), w ∈ nWordOrbit r := by revert w; decide

/-- `nPatternWilfClass w = .classTwo` iff `w` lies in the trivial-symmetry orbit of
`{3124, 1423}`. -/
theorem nPatternWilfClass_eq_classTwo_iff (w : Equiv.Perm (Fin 4)) :
    nPatternWilfClass w = .classTwo ↔
      ∃ r ∈ ({nWord3124, nWord1423} : Finset (Equiv.Perm (Fin 4))), w ∈ nWordOrbit r := by
  revert w; decide

/-- `nPatternWilfClass w = .classThree` iff `w` lies in the trivial-symmetry orbit of `{3142}`. -/
theorem nPatternWilfClass_eq_classThree_iff (w : Equiv.Perm (Fin 4)) :
    nPatternWilfClass w = .classThree ↔
      ∃ r ∈ ({nWord3142} : Finset (Equiv.Perm (Fin 4))), w ∈ nWordOrbit r := by
  revert w; decide

/-- `NPatternWilfClass.classOne` contains exactly `14` N-words. -/
@[simp, grind =] theorem card_filter_nPatternWilfClass_classOne :
    (Finset.univ.filter fun w : Equiv.Perm (Fin 4) ↦
      nPatternWilfClass w = .classOne).card = 14 := by decide

/-- `NPatternWilfClass.classTwo` contains exactly `8` N-words. -/
@[simp, grind =] theorem card_filter_nPatternWilfClass_classTwo :
    (Finset.univ.filter fun w : Equiv.Perm (Fin 4) ↦
      nPatternWilfClass w = .classTwo).card = 8 := by decide

/-- `NPatternWilfClass.classThree` contains exactly `2` N-words. -/
@[simp, grind =] theorem card_filter_nPatternWilfClass_classThree :
    (Finset.univ.filter fun w : Equiv.Perm (Fin 4) ↦
      nPatternWilfClass w = .classThree).card = 2 := by decide

end SymmetriesAndTableOne

section Witnesses

/-- Intended-domain joint benchmark witness for N-pattern definitions, symmetries, and classes:
1. `nPattern nWord3124` is a bipartite N-pattern that occurs in `3124` and is avoided by `1234`.
2. The complete bipartite POP `({1, 2} / {3, 4})` has size `4` and is bipartite, yet is **not**
   an N-pattern.
3. Distinct N-words `3124 ≠ 1342` in the same dihedral orbit yield distinct Wilf-equivalent
   N-patterns in `.classTwo`, while `2134`, `3124`, and `3142` inhabit the three distinct
   Wilf-class tags. -/
theorem witness_nPattern_defs_joint :
    let p3124 := nPattern nWord3124
    let cb22 := completeBipartite 4 (by decide) ({0, 1} : Finset (Fin 4))
    p3124.IsBipartite ∧
      IsNPattern p3124 ∧
      nWord3124.ContainsPosetPattern p3124 ∧
      (1 : Equiv.Perm (Fin 4)).AvoidsPosetPattern p3124 ∧
      cb22.size = 4 ∧
      cb22.IsBipartite ∧
      ¬ IsNPattern cb22 ∧
      nPattern nWord3124 ≠ nPattern nWord1342 ∧
      (nPattern nWord3124).IsWilfEquivalent (nPattern nWord1342) ∧
      nPatternWilfClass nWord2134 = .classOne ∧
      nPatternWilfClass nWord3124 = .classTwo ∧
      nPatternWilfClass nWord3142 = .classThree := by
  intro p3124 cb22
  refine ⟨isBipartite_nPattern nWord3124, isNPattern_nPattern nWord3124, ?_, ?_,
    by simp [cb22], isBipartite_completeBipartite 4 (by decide) {0, 1}, ?_, ?_, ?_,
    by decide, by decide, by decide⟩
  · rw [containsPosetPattern_nPattern_iff]
    refine ⟨(OrderIso.refl (Fin 4)).toOrderEmbedding, ?_⟩
    decide
  · rw [avoidsPosetPattern_nPattern_iff_forall]
    intro e h
    have h21 : e (nWord3124 2) < e (nWord3124 1) := h.2.1
    have hw2 : nWord3124 2 = 1 := by decide
    have hw1 : nWord3124 1 = 0 := by decide
    rw [hw2, hw1] at h21
    exact lt_asymm (e.strictMono (by decide : (0 : Fin 4) < 1)) h21
  · rintro ⟨w, hw⟩
    rcases ext_iff.mp hw with ⟨_, hlt⟩
    have hlt' : ∀ x y : Fin 4,
        (x ∉ ({0, 1} : Finset (Fin 4)) ∧ y ∈ ({0, 1} : Finset (Fin 4))) ↔
          (x = w 0 ∧ y = w 1) ∨ (x = w 2 ∧ y = w 1) ∨ (x = w 2 ∧ y = w 3) := fun x y ↦ by
      simpa only [cb22, lt_completeBipartite_iff, lt_nPattern_iff, Fin.cast_cast,
        Fin.cast_eq_self] using hlt (x.cast (size_completeBipartite 4 (by decide) {0, 1}).symm)
          (y.cast (size_completeBipartite 4 (by decide) {0, 1}).symm)
    have hmem : ∀ x : Fin 4, x ∉ ({0, 1} : Finset (Fin 4)) → x = w 2 := fun x hx ↦ by
      rcases (hlt' x 0).mp ⟨hx, by decide⟩ with ⟨_, hy⟩ | ⟨hx2, _⟩ | ⟨hx2, _⟩
      · rcases (hlt' x 1).mp ⟨hx, by decide⟩ with ⟨_, hy'⟩ | ⟨hx2, _⟩ | ⟨hx2, _⟩
        · exact absurd (hy.trans hy'.symm) (by decide)
        · exact hx2
        · exact hx2
      · exact hx2
      · exact hx2
    exact absurd ((hmem 2 (by decide)).trans (hmem 3 (by decide)).symm) (by decide)
  · exact fun heq ↦ absurd (nPattern_injective heq) (by decide)
  · exact isWilfEquivalent_of_mem_nWordOrbit (by decide)

end Witnesses

end Papers.arxiv_2204_08936
