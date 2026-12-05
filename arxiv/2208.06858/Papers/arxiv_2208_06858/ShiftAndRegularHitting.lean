module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Ehud Friedgut, Gil Kalai, Guy
   Kindler, "The Success Probability in Levine’s Hat Problem, and Independent Sets in Graphs",
   arXiv:2208.06858, https://arxiv.org/abs/2208.06858, DOI: https://doi.org/10.1137/22m1515975.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MaxIndepHitting
public import PaperLib.Combinatorics.SimpleGraph.RegularContainer
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Combinatorics.SimpleGraph.Kneser
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shift Graphs and Hitting Sets in Regular Graphs (Section 4)

Formalization of the Bollobás–Erdős–Tuza hitting-set conjecture, the shift graph family `G_k`
(`Theorem \ref{t12}`), and the `O((1 / ε) √(n log n))` regular-graph hitting-set upper bound
(`Proposition \ref{p14}`) from Section 4 of Alon–Friedgut–Kalai–Kindler (`arXiv:2208.06858`).
All proofs rely strictly on standard Lean axioms.

## Main declarations

- **Bollobás–Erdős–Tuza conjecture**: `Papers.arxiv_2208_06858.BollobasErdosTuzaConjecture`,
  `Papers.arxiv_2208_06858.bollobasErdosTuzaConjecture_iff`.
- **Shift graphs and Theorem 4.1 (`\ref{t12}`)**:
  `Papers.arxiv_2208_06858.ShiftVertex`, `Papers.arxiv_2208_06858.shiftGraph`,
  `Papers.arxiv_2208_06858.shiftGraph_adj`, `Papers.arxiv_2208_06858.card_shiftVertex`,
  `Papers.arxiv_2208_06858.indepNum_shiftGraph`,
  `Papers.arxiv_2208_06858.maxIndepSets_shiftGraph`,
  `Papers.arxiv_2208_06858.regular_shiftGraph`,
  `Papers.arxiv_2208_06858.maxIndepHittingNum_shiftGraph`,
  `Papers.arxiv_2208_06858.theorem_t12`, `Papers.arxiv_2208_06858.theorem_t12_exists`.
- **Regular-graph hitting-set bound (`\ref{p14}`)**:
  `Papers.arxiv_2208_06858.proposition_p14`.
-/

public section

namespace Papers.arxiv_2208_06858

open SimpleGraph

/-! ### 1. The Bollobás–Erdős–Tuza Conjecture -/

section BollobasErdosTuza

/-- The Bollobás–Erdős–Tuza conjecture (`Conjecture \ref{cbet}`): for every `α > 0`, every
`n`-vertex graph `G` with `α(G) ≥ α n` satisfies `h(G) = o(n)`. -/
abbrev BollobasErdosTuzaConjecture : Prop := SimpleGraph.BollobasErdosTuzaHittingConjecture

/-- Equivalence between `SimpleGraph.BollobasErdosTuzaHittingConjecture` and the strict `o(n)`
formulation `< ε * n` over finite simple graphs. -/
theorem bollobasErdosTuzaConjecture_iff :
    BollobasErdosTuzaConjecture ↔
      ∀ α : ℝ, 0 < α → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        n₀ ≤ n → α * (n : ℝ) ≤ (G.indepNum : ℝ) →
          (G.maxIndepHittingNum : ℝ) < ε * (n : ℝ) := by
  change SimpleGraph.BollobasErdosTuzaHittingConjecture ↔ _
  rw [SimpleGraph.bollobasErdosTuzaHittingConjecture_iff]
  refine ⟨fun h α hα ε hε ↦ ?_, fun h α hα ε hε ↦ ?_⟩
  · obtain ⟨n₀, hn₀⟩ := h α hα (ε / 2) (half_pos hε)
    refine ⟨max 1 n₀, fun n G hn hind ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_left 1 n₀).trans hn
    have hnn₀ : n₀ ≤ n := (le_max_right 1 n₀).trans hn
    have hle : (G.maxIndepHittingNum : ℝ) ≤ (ε / 2) * (n : ℝ) := hn₀ n G hnn₀ hind
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    nlinarith
  · obtain ⟨n₀, hn₀⟩ := h α hα ε hε
    exact ⟨n₀, fun n G hn hind ↦ (hn₀ n G hn hind).le⟩

end BollobasErdosTuza

/-! ### 2. The Shift Graph `G_k` and Theorem `\ref{t12}` -/

section ShiftGraph

/-- Vertices of the shift graph `G_k`: ordered pairs `(i, j)` of distinct elements in
`Fin (2 * k)`. -/
abbrev ShiftVertex (k : ℕ) : Type :=
  {p : Fin (2 * k) × Fin (2 * k) // p.1 ≠ p.2}

/-- The shift graph `G_k` on ordered pairs `(i, j)` of distinct elements of `Fin (2 * k)`,
where `(a, b)` and `(c, d)` are adjacent iff `b = c` or `d = a`. -/
def shiftGraph (k : ℕ) : SimpleGraph (ShiftVertex k) where
  Adj u v := u.1.2 = v.1.1 ∨ v.1.2 = u.1.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h1 | h1
    · exact u.2 h1.symm
    · exact u.2 h1.symm⟩

/-- Adjacency characterization for `shiftGraph k`. -/
@[simp, grind =]
theorem shiftGraph_adj (k : ℕ) (u v : ShiftVertex k) :
    (shiftGraph k).Adj u v ↔ u.1.2 = v.1.1 ∨ v.1.2 = u.1.1 :=
  Iff.rfl

/-- Decidable adjacency on `shiftGraph k`. -/
instance instDecidableRelShiftGraph (k : ℕ) : DecidableRel (shiftGraph k).Adj := fun u v ↦
  decidable_of_iff (u.1.2 = v.1.1 ∨ v.1.2 = u.1.1) (shiftGraph_adj k u v).symm

/-- Number of vertices of `shiftGraph k`: `|V(G_k)| = 2 * k * (2 * k - 1)`. -/
theorem card_shiftVertex (k : ℕ) :
    Fintype.card (ShiftVertex k) = 2 * k * (2 * k - 1) := by
  have hdiag : Fintype.card {p : Fin (2 * k) × Fin (2 * k) // p.1 = p.2} = 2 * k := by
    let e : {p : Fin (2 * k) × Fin (2 * k) // p.1 = p.2} ≃ Fin (2 * k) :=
      { toFun := fun p ↦ p.1.1
        invFun := fun a ↦ ⟨(a, a), rfl⟩
        left_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by
          dsimp at hab ⊢
          subst hab
          rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hprod : Fintype.card (Fin (2 * k) × Fin (2 * k)) = 2 * k * (2 * k) := by simp
  have hcard : Fintype.card (ShiftVertex k) = 2 * k * (2 * k) - 2 * k := by
    simp [ShiftVertex, hdiag, hprod]
  rw [hcard]
  rcases k with _ | k
  · simp
  · have hsub : 2 * (k + 1) * (2 * (k + 1) - 1) =
        2 * (k + 1) * (2 * (k + 1)) - 2 * (k + 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    exact hsub.symm

/-- `shiftGraph k` is `(4 * k - 3)`-regular for every `k ≥ 1`. -/
theorem regular_shiftGraph (k : ℕ) (hk : 1 ≤ k) :
    (shiftGraph k).IsRegularOfDegree (4 * k - 3) := by
  intro u
  rw [← card_neighborFinset_eq_degree]
  let A : Finset (ShiftVertex k) := Finset.univ.filter fun v ↦ v.1.1 = u.1.2
  let B : Finset (ShiftVertex k) := Finset.univ.filter fun v ↦ v.1.2 = u.1.1
  have hnbr : (shiftGraph k).neighborFinset u = A ∪ B := by
    ext v
    simp [A, B, mem_neighborFinset, shiftGraph_adj, eq_comm]
  have hA_card : A.card = 2 * k - 1 := by
    let e : {v : ShiftVertex k // v ∈ A} ≃ {b : Fin (2 * k) // b ≠ u.1.2} :=
      { toFun := fun v ↦ ⟨v.1.1.2, by
          have hv : v.1.1.1 = u.1.2 := (Finset.mem_filter.mp v.2).2
          rw [← hv]
          exact v.1.2.symm⟩
        invFun := fun b ↦
          ⟨⟨(u.1.2, b.1), b.2.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        left_inv := fun ⟨⟨⟨a, b⟩, hab⟩, hv⟩ ↦ by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          subst hv
          rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe A, Fintype.card_congr e]
    simp [Fintype.card_fin]
  have hB_card : B.card = 2 * k - 1 := by
    let e : {v : ShiftVertex k // v ∈ B} ≃ {a : Fin (2 * k) // a ≠ u.1.1} :=
      { toFun := fun v ↦ ⟨v.1.1.1, by
          have hv : v.1.1.2 = u.1.1 := (Finset.mem_filter.mp v.2).2
          rw [← hv]
          exact v.1.2⟩
        invFun := fun a ↦
          ⟨⟨(a.1, u.1.1), a.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        left_inv := fun ⟨⟨⟨a, b⟩, hab⟩, hv⟩ ↦ by
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          subst hv
          rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe B, Fintype.card_congr e]
    simp [Fintype.card_fin]
  have hinter : A ∩ B = {⟨(u.1.2, u.1.1), u.2.symm⟩} := by
    ext v
    simp only [A, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      ext <;> simp [h1, h2]
    · intro h
      subst h
      exact ⟨rfl, rfl⟩
  have hsum := Finset.card_union_add_card_inter A B
  rw [← hnbr, hA_card, hB_card, hinter, Finset.card_singleton] at hsum
  omega

/-- Bipartite independent set `S ×ˢ (univ \ S)` in `shiftGraph k`. -/
private def shiftBipartiteSet (k : ℕ) (S : Finset (Fin (2 * k))) : Finset (ShiftVertex k) :=
  Finset.univ.filter fun u ↦ u.1.1 ∈ S ∧ u.1.2 ∉ S

private lemma mem_shiftBipartiteSet {k : ℕ} {S : Finset (Fin (2 * k))} {u : ShiftVertex k} :
    u ∈ shiftBipartiteSet k S ↔ u.1.1 ∈ S ∧ u.1.2 ∉ S := by
  simp [shiftBipartiteSet]

private lemma isIndepSet_shiftBipartiteSet (k : ℕ) (S : Finset (Fin (2 * k))) :
    (shiftGraph k).IsIndepSet (shiftBipartiteSet k S : Set (ShiftVertex k)) := by
  intro u hu v hv _ hadj
  rw [Finset.mem_coe, mem_shiftBipartiteSet] at hu hv
  rw [shiftGraph_adj] at hadj
  rcases hadj with h | h
  · exact hu.2 (h ▸ hv.1)
  · exact hv.2 (h ▸ hu.1)

private lemma card_shiftBipartiteSet (k : ℕ) {S : Finset (Fin (2 * k))} (hS : S.card = k) :
    (shiftBipartiteSet k S).card = k ^ 2 := by
  have himg : (shiftBipartiteSet k S).image Subtype.val = S ×ˢ (Finset.univ \ S) := by
    ext p
    simp only [Finset.mem_image, mem_shiftBipartiteSet, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Subtype.exists]
    constructor
    · rintro ⟨q, hne, ⟨hq1, hq2⟩, rfl⟩
      exact ⟨hq1, hq2⟩
    · rintro ⟨hp1, hp2⟩
      have hne : p.1 ≠ p.2 := fun heq ↦ hp2 (heq ▸ hp1)
      exact ⟨p, hne, ⟨hp1, hp2⟩, rfl⟩
  have hcard : (shiftBipartiteSet k S).card = (S ×ˢ (Finset.univ \ S)).card := by
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  rw [hcard, Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ S),
    Finset.card_univ, Fintype.card_fin, hS]
  have hsub : 2 * k - k = k := by omega
  rw [hsub, sq]

private lemma tails_disjoint_heads_of_isIndepSet {k : ℕ} {I : Finset (ShiftVertex k)}
    (hI : (shiftGraph k).IsIndepSet (I : Set (ShiftVertex k))) :
    Disjoint (I.image fun v ↦ v.1.1) (I.image fun v ↦ v.1.2) := by
  rw [Finset.disjoint_left]
  intro x hxT hxH
  rcases Finset.mem_image.mp hxT with ⟨v, hvI, hvx⟩
  rcases Finset.mem_image.mp hxH with ⟨u, huI, hux⟩
  have hadj : (shiftGraph k).Adj u v := Or.inl (hux.trans hvx.symm)
  have hne : u ≠ v := fun heq ↦ by
    rw [← heq] at hvx
    exact u.2 (hvx.trans hux.symm)
  exact hI huI hvI hne hadj

private lemma card_shiftVertex_finset_le {k : ℕ} (I : Finset (ShiftVertex k)) :
    I.card ≤ (I.image fun v ↦ v.1.1).card * (I.image fun v ↦ v.1.2).card := by
  let T := I.image fun v ↦ v.1.1
  let H := I.image fun v ↦ v.1.2
  have hsub : I.image Subtype.val ⊆ T ×ˢ H := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨v, hvI, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hvI, Finset.mem_image_of_mem _ hvI⟩
  calc I.card
      = (I.image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (T ×ˢ H).card := Finset.card_le_card hsub
    _ = T.card * H.card := Finset.card_product T H

private lemma mul_le_sq_of_add_le {a b k : ℕ} (hab : a + b ≤ 2 * k) : a * b ≤ k ^ 2 := by
  have hsq : (0 : ℤ) ≤ ((a : ℤ) - b) ^ 2 := sq_nonneg _
  zify at hab ⊢
  nlinarith

/-- Independence number of `shiftGraph k`: `α(G_k) = k ^ 2`. -/
theorem indepNum_shiftGraph (k : ℕ) : (shiftGraph k).indepNum = k ^ 2 := by
  apply le_antisymm
  · obtain ⟨I, hI⟩ := (shiftGraph k).exists_isNIndepSet_indepNum
    have hdisj : Disjoint (I.image fun v ↦ v.1.1) (I.image fun v ↦ v.1.2) :=
      tails_disjoint_heads_of_isIndepSet hI.isIndepSet
    have hsum : (I.image fun v ↦ v.1.1).card + (I.image fun v ↦ v.1.2).card ≤ 2 * k := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans (by simp)
    calc (shiftGraph k).indepNum
        = I.card := hI.card_eq.symm
      _ ≤ (I.image fun v ↦ v.1.1).card * (I.image fun v ↦ v.1.2).card :=
          card_shiftVertex_finset_le I
      _ ≤ k ^ 2 := mul_le_sq_of_add_le hsum
  · obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
      (show k ≤ (Finset.univ : Finset (Fin (2 * k))).card by simp; omega)
    calc k ^ 2
        = (shiftBipartiteSet k S).card := (card_shiftBipartiteSet k hS).symm
      _ ≤ (shiftGraph k).indepNum := (isIndepSet_shiftBipartiteSet k S).card_le_indepNum

/-- Characterization of all maximum independent sets of `shiftGraph k`: `I` is a maximum
independent set iff `I = {(s, t) | s ∈ S, t ∉ S}` for some `k`-subset `S ⊆ Fin (2 * k)`. -/
theorem maxIndepSets_shiftGraph (k : ℕ) (I : Finset (ShiftVertex k)) :
    I ∈ (shiftGraph k).maxIndepFamily ↔
      ∃ S : Finset (Fin (2 * k)), S.card = k ∧
        I = Finset.univ.filter fun u : ShiftVertex k ↦ u.1.1 ∈ S ∧ u.1.2 ∉ S := by
  rw [SimpleGraph.mem_maxIndepFamily_iff, indepNum_shiftGraph]
  constructor
  · rintro ⟨hI, hcard⟩
    let T := I.image fun v ↦ v.1.1
    let H := I.image fun v ↦ v.1.2
    have hdisj : Disjoint T H := tails_disjoint_heads_of_isIndepSet hI
    have hsum : T.card + H.card ≤ 2 * k := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans (by simp)
    have hmul : k ^ 2 ≤ T.card * H.card := by
      rw [← hcard]
      exact card_shiftVertex_finset_le I
    have hT_card : T.card = k := by
      have hsq : (0 : ℤ) ≤ ((T.card : ℤ) - H.card) ^ 2 := sq_nonneg _
      zify at hsum hmul ⊢
      nlinarith
    have hsub : I ⊆ shiftBipartiteSet k T := by
      intro u huI
      rw [mem_shiftBipartiteSet]
      refine ⟨Finset.mem_image_of_mem _ huI, ?_⟩
      intro huT
      exact Finset.disjoint_left.mp hdisj huT (Finset.mem_image_of_mem _ huI)
    have heq : I = shiftBipartiteSet k T :=
      Finset.eq_of_subset_of_card_le hsub (by rw [card_shiftBipartiteSet k hT_card, hcard])
    exact ⟨T, hT_card, heq⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨isIndepSet_shiftBipartiteSet k S, card_shiftBipartiteSet k hS⟩

private def cycleVertex (k : ℕ) (hk : 1 ≤ k) (i : Fin (k + 1)) : ShiftVertex k :=
  ⟨(⟨i.val, by omega⟩,
    ⟨(i.val + 1) % (k + 1), lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos k)) (by omega)⟩), by
    intro heq
    have hval : i.val = (i.val + 1) % (k + 1) := congrArg Fin.val heq
    by_cases hlt : i.val + 1 < k + 1
    · rw [Nat.mod_eq_of_lt hlt] at hval
      omega
    · have hik : i.val = k := by omega
      rw [hik, Nat.mod_self] at hval
      omega⟩

/-- Minimum hitting-set size for maximum independent sets of `shiftGraph k`:
`h(G_k) = k + 1` for every `k ≥ 1`. -/
theorem maxIndepHittingNum_shiftGraph (k : ℕ) (hk : 1 ≤ k) :
    (shiftGraph k).maxIndepHittingNum = k + 1 := by
  have hne : Nonempty (ShiftVertex k) :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩⟩
  apply le_antisymm
  · let H : Finset (ShiftVertex k) := Finset.univ.image (cycleVertex k hk)
    have hH_card : H.card ≤ k + 1 :=
      (Finset.card_image_le).trans (by simp)
    have hH_hit : (shiftGraph k).IsMaxIndepTransversal H := by
      rw [SimpleGraph.isMaxIndepTransversal_iff]
      intro I hI
      rw [maxIndepSets_shiftGraph] at hI
      rcases hI with ⟨S, hS, rfl⟩
      let x : Fin (k + 1) → Fin (2 * k) := fun i ↦ ⟨i.val, by omega⟩
      have hx_inj : Function.Injective x := by
        intro i j hij
        exact Fin.ext (congrArg (Fin.val : Fin (2 * k) → ℕ) hij)
      have hex_not : ∃ i₀ : Fin (k + 1), x i₀ ∉ S := by
        by_contra hall
        push Not at hall
        have hsub : Finset.univ.image x ⊆ S := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
          exact hall i
        have hcard : k + 1 ≤ S.card := by
          calc k + 1
              = (Finset.univ.image x).card := by
                  rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ,
                    Fintype.card_fin]
            _ ≤ S.card := Finset.card_le_card hsub
        omega
      have hex_in : ∃ i₁ : Fin (k + 1), x i₁ ∈ S := by
        by_contra hnone
        push Not at hnone
        have hdisj : Disjoint S (Finset.univ.image x) := by
          rw [Finset.disjoint_right]
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
          exact hnone i
        have hcard : S.card + (Finset.univ.image x).card ≤ 2 * k := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact (Finset.card_le_univ _).trans (by simp)
        rw [hS, Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
          at hcard
        omega
      rcases hex_not with ⟨i₀, hi₀⟩
      rcases hex_in with ⟨i₁, hi₁⟩
      have hex_step : ∃ i : Fin (k + 1),
          x i ∈ S ∧ x ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ ∉ S := by
        by_contra hno
        push Not at hno
        have hstep : ∀ m : ℕ,
            x ⟨(i₁.val + m) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ ∈ S := by
          intro m
          induction m with
          | zero =>
              have hidx : (⟨(i₁.val + 0) % (k + 1),
                  Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1)) = i₁ :=
                Fin.ext (by simp [Nat.mod_eq_of_lt i₁.isLt])
              rw [hidx]
              exact hi₁
          | succ m ih =>
              let j : Fin (k + 1) := ⟨(i₁.val + m) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
              have hj := hno j ih
              have hidx : (⟨(j.val + 1) % (k + 1),
                  Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1)) =
                  ⟨(i₁.val + (m + 1)) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ := by
                apply Fin.ext
                dsimp [j]
                rw [Nat.mod_add_mod, add_assoc]
              rwa [← hidx]
        let m := i₀.val + (k + 1) - i₁.val
        have hm : (i₁.val + m) % (k + 1) = i₀.val := by
          have heq : i₁.val + m = i₀.val + (k + 1) := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt]
        have hi₀_in : x i₀ ∈ S := by
          have hidx : (⟨(i₁.val + m) % (k + 1),
              Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1)) = i₀ := Fin.ext hm
          rw [← hidx]
          exact hstep m
        exact hi₀ hi₀_in
      rcases hex_step with ⟨i, hi_in, hi_out⟩
      refine ⟨cycleVertex k hk i, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hi_in, hi_out⟩
    exact (SimpleGraph.maxIndepHittingNum_le_of_isMaxIndepTransversal hH_hit).trans hH_card
  · rw [SimpleGraph.le_maxIndepHittingNum_iff]
    intro H hH
    by_contra hlt
    have hH_card : H.card ≤ k := by omega
    let tails : Finset (Fin (2 * k)) := H.image fun v ↦ v.1.1
    have htails : tails.card ≤ k := (Finset.card_image_le).trans hH_card
    have hcomp : k ≤ (Finset.univ \ tails).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin]
      omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcomp
    let I : Finset (ShiftVertex k) := shiftBipartiteSet k S
    have hI_mem : I ∈ (shiftGraph k).maxIndepFamily := by
      rw [maxIndepSets_shiftGraph]
      exact ⟨S, hS_card, rfl⟩
    rw [SimpleGraph.isMaxIndepTransversal_iff] at hH
    rcases hH I hI_mem with ⟨v, hvH, hvI⟩
    rw [mem_shiftBipartiteSet] at hvI
    have hv_tails : v.1.1 ∈ tails := Finset.mem_image_of_mem _ hvH
    have hv_sdiff := hS_sub hvI.1
    rw [Finset.mem_sdiff] at hv_sdiff
    exact hv_sdiff.2 hv_tails

/-- **Theorem 4.1 (`\ref{t12}`)**: For every `k ≥ 1`, the shift graph `G_k = shiftGraph k`
has `2 * k * (2 * k - 1)` vertices, independence number `k ^ 2 > n / 4`, hitting number
`k + 1 > √n / 2`, and is `(4 * k - 3)`-regular. -/
theorem theorem_t12 (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (ShiftVertex k) = 2 * k * (2 * k - 1) ∧
    (shiftGraph k).indepNum = k ^ 2 ∧
    (Fintype.card (ShiftVertex k) : ℝ) / 4 < ((k : ℝ) ^ 2) ∧
    (shiftGraph k).maxIndepHittingNum = k + 1 ∧
    √(Fintype.card (ShiftVertex k) : ℝ) / 2 < ((k : ℝ) + 1) ∧
    (shiftGraph k).IsRegularOfDegree (4 * k - 3) := by
  have hcard := card_shiftVertex k
  have hind := indepNum_shiftGraph k
  have hhit := maxIndepHittingNum_shiftGraph k hk
  have hreg := regular_shiftGraph k hk
  have hlt_nat : Fintype.card (ShiftVertex k) < 4 * k ^ 2 := by
    rw [hcard]
    calc 2 * k * (2 * k - 1)
        < 2 * k * (2 * k) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ = 4 * k ^ 2 := by ring
  have hlt_real : (Fintype.card (ShiftVertex k) : ℝ) < 4 * ((k : ℝ) ^ 2) := by
    exact_mod_cast hlt_nat
  have hquarter : (Fintype.card (ShiftVertex k) : ℝ) / 4 < ((k : ℝ) ^ 2) := by
    linarith
  have hsqrt : √(Fintype.card (ShiftVertex k) : ℝ) / 2 < ((k : ℝ) + 1) := by
    have hpos : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
    have hsq_lt : (Fintype.card (ShiftVertex k) : ℝ) < (2 * ((k : ℝ) + 1)) ^ 2 := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have hsqrt_lt : √(Fintype.card (ShiftVertex k) : ℝ) < 2 * ((k : ℝ) + 1) :=
      Real.sqrt_lt' hpos |>.mpr hsq_lt
    linarith
  exact ⟨hcard, hind, hquarter, hhit, hsqrt, hreg⟩

/-- Existential formulation of Theorem 4.1 (`\ref{t12}`) on `Fin (2 * k * (2 * k - 1))`. -/
theorem theorem_t12_exists (k : ℕ) (hk : 1 ≤ k) :
    ∃ G : SimpleGraph (Fin (2 * k * (2 * k - 1))), ∃ _ : G.LocallyFinite,
      G.indepNum = k ^ 2 ∧
      ((2 * k * (2 * k - 1) : ℕ) : ℝ) / 4 < ((k : ℝ) ^ 2) ∧
      G.maxIndepHittingNum = k + 1 ∧
      √((2 * k * (2 * k - 1) : ℕ) : ℝ) / 2 < ((k : ℝ) + 1) ∧
      G.IsRegularOfDegree (4 * k - 3) := by
  have h := theorem_t12 k hk
  let e : Fin (2 * k * (2 * k - 1)) ≃ ShiftVertex k :=
    (Fin.castOrderIso h.1.symm).toEquiv.trans (Fintype.equivFin (ShiftVertex k)).symm
  let G : SimpleGraph (Fin (2 * k * (2 * k - 1))) := (shiftGraph k).comap e
  let iso : G ≃g shiftGraph k := Iso.comap e (shiftGraph k)
  let instDec : DecidableRel G.Adj := fun x y ↦
    inferInstanceAs (Decidable ((shiftGraph k).Adj (e x) (e y)))
  let instLF : G.LocallyFinite :=
    fun v ↦ @Subtype.fintype _ _ (fun w ↦ instDec v w) inferInstance
  have hreg : @SimpleGraph.IsRegularOfDegree _ G instLF (4 * k - 3) := by
    intro v
    have hdeg := @SimpleGraph.Iso.degree_eq _ G _ (shiftGraph k) iso v
      (instLF v) inferInstance
    rw [← hdeg]
    exact h.2.2.2.2.2 (e v)
  refine ⟨G, instLF, ?_, ?_, ?_, ?_, hreg⟩
  · rw [SimpleGraph.indepNum_eq_of_iso iso]
    exact h.2.1
  · simpa [h.1] using h.2.2.1
  · rw [SimpleGraph.maxIndepHittingNum_eq_of_iso iso]
    exact h.2.2.2.1
  · simpa [h.1] using h.2.2.2.2.1

end ShiftGraph

/-! ### 3. Hitting Sets in Regular Graphs (Proposition `\ref{p14}`) -/

section RegularHitting

private lemma mul_one_sub_log_mono {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1) :
    u * (1 - Real.log u) ≤ v * (1 - Real.log v) := by
  have hv_pos : 0 < v := lt_of_lt_of_le hu huv
  have hlog_div : Real.log (v / u) ≤ v / u - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hv_pos hu)
  have hu_mul : u * Real.log (v / u) ≤ u * (v / u - 1) :=
    mul_le_mul_of_nonneg_left hlog_div hu.le
  have h1 : Real.log (v / u) = Real.log v - Real.log u := Real.log_div hv_pos.ne' hu.ne'
  have h2 : u * (v / u - 1) = v - u := by
    field_simp [hu.ne']
  rw [h1, h2] at hu_mul
  have hneg_log : 0 ≤ (v - u) * (-Real.log v) :=
    mul_nonneg (sub_nonneg.mpr huv) (neg_nonneg.mpr (Real.log_nonpos hv_pos.le hv))
  nlinarith

private lemma log_le_two_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * √y := by
  have hsq : 0 < √y := Real.sqrt_pos.mpr hy
  have h1 : Real.log y = 2 * Real.log (√y) := by
    conv_lhs => rw [← Real.sq_sqrt hy.le]
    rw [Real.log_pow]
    ring
  have h2 : Real.log (√y) ≤ √y - 1 := Real.log_le_sub_one_of_pos hsq
  linarith

private lemma coeff_le_three_fourths {y : ℝ} (hy : 25 ≤ y) :
    1 / 2 + 1 / y + Real.log y / (2 * y) ≤ 3 / 4 := by
  have hy_pos : 0 < y := by linarith
  have hsqrt_ge : 5 ≤ √y := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlog : Real.log y ≤ 2 * √y := log_le_two_sqrt hy_pos
  have hsq : √y * √y = y := Real.mul_self_sqrt hy_pos.le
  have hpoly : 4 + 2 * Real.log y ≤ y := by nlinarith
  have hid : 1 / 2 + 1 / y + Real.log y / (2 * y) = (y + 2 + Real.log y) / (2 * y) := by
    field_simp [hy_pos.ne']
  rw [hid, div_le_iff₀ (by positivity)]
  linarith

private lemma container_card_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) {ε : ℝ}
    (hε0 : 0 < ε) (hε2 : ε < 2) (hy : 25 ≤ Real.log (Fintype.card V : ℝ))
    (hd_large : (1 / ε) * √((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)) ≤ (d : ℝ)) :
    ∃ 𝒞 : Finset (Finset V),
      (𝒞.card : ℝ) ≤ Real.exp ((3 / 4 : ℝ) * √((Fintype.card V : ℝ) *
          Real.log (Fintype.card V : ℝ))) ∧
      (∀ C ∈ 𝒞, (C.card : ℝ) ≤
          (Fintype.card V : ℝ) / √((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)) +
            (Fintype.card V : ℝ) / (2 - ε)) ∧
      ∀ I : Finset V, G.IsIndepSet (I : Set V) → ∃ C ∈ 𝒞, I ⊆ C := by
  obtain ⟨𝒞, hcard, hsz, hcov⟩ :=
    SimpleGraph.exists_regular_container_finset G hd hreg hε0 hε2
  set n : ℕ := Fintype.card V
  set y : ℝ := Real.log (n : ℝ)
  have hy_pos : 0 < y := by linarith
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
    by_contra hle
    push Not at hle
    have hlog_le : y ≤ 0 := Real.log_nonpos (Nat.cast_nonneg n) hle
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hS_pos : 0 < √((n : ℝ) * y) := Real.sqrt_pos.mpr (mul_pos hn_pos hy_pos)
  have hS_ge2 : 2 ≤ √((n : ℝ) * y) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) * y := by nlinarith
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hεd : √((n : ℝ) * y) ≤ ε * (d : ℝ) := by
    have := mul_le_mul_of_nonneg_left hd_large hε0.le
    simpa [mul_assoc, hε0.ne'] using this
  have hnd : (n : ℝ) / (ε * (d : ℝ)) ≤ (n : ℝ) / √((n : ℝ) * y) :=
    div_le_div_of_nonneg_left hn_pos.le hS_pos hεd
  set k : ℕ := Nat.floor ((n : ℝ) / (ε * (d : ℝ)))
  refine ⟨𝒞, ?_, ?_, hcov⟩
  · by_cases hk0 : k = 0
    · have hcard1 : (𝒞.card : ℝ) ≤ 1 := by
        have hnat : 𝒞.card ≤ 1 := by
          simpa [hk0] using hcard
        exact_mod_cast hnat
      exact hcard1.trans (Real.one_le_exp (by positivity))
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hk_real_le : (k : ℝ) ≤ (n : ℝ) / √((n : ℝ) * y) :=
        (Nat.floor_le (div_nonneg hn_pos.le (by positivity))).trans hnd
      have h2k_le : 2 * k ≤ n := by
        have hle : (2 * (k : ℝ)) ≤ (n : ℝ) := by
          calc (2 * (k : ℝ))
              ≤ 2 * ((n : ℝ) / √((n : ℝ) * y)) := by linarith
            _ = (n : ℝ) * (2 / √((n : ℝ) * y)) := by ring
            _ ≤ (n : ℝ) * 1 := by
                apply mul_le_mul_of_nonneg_left _ hn_pos.le
                rw [div_le_one hS_pos]
                exact hS_ge2
            _ = (n : ℝ) := mul_one _
        exact_mod_cast hle
      have hsum_exp : (𝒞.card : ℝ) ≤
          Real.exp ((n : ℝ) * Real.binEntropyNat ((k : ℝ) / (n : ℝ))) :=
        (by exact_mod_cast hcard : (𝒞.card : ℝ) ≤ _).trans
          (Real.sum_choose_le_exp_mul_binEntropyNat hk1 h2k_le)
      let u : ℝ := (k : ℝ) / (n : ℝ)
      let v : ℝ := 1 / √((n : ℝ) * y)
      have hu_pos : 0 < u := div_pos (by exact_mod_cast hk1) hn_pos
      have hu_le_v : u ≤ v := by
        have hdiv : (k : ℝ) / (n : ℝ) ≤ ((n : ℝ) / √((n : ℝ) * y)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hk_real_le hn_pos.le
        have hid : ((n : ℝ) / √((n : ℝ) * y)) / (n : ℝ) = 1 / √((n : ℝ) * y) := by
          field_simp [hn_pos.ne', hS_pos.ne']
        exact hdiv.trans_eq hid
      have hv_lt1 : v < 1 := by
        rw [div_lt_one hS_pos]
        linarith
      have h1 : Real.binEntropyNat u ≤ u * (1 - Real.log u) :=
        Real.binEntropyNat_le_mul_one_sub_log hu_pos (lt_of_le_of_lt hu_le_v hv_lt1)
      have h2 : u * (1 - Real.log u) ≤ v * (1 - Real.log v) :=
        mul_one_sub_log_mono hu_pos hu_le_v hv_lt1.le
      have hnv : (n : ℝ) * (v * (1 - Real.log v)) =
          √((n : ℝ) * y) * (1 / 2 + 1 / y + Real.log y / (2 * y)) := by
        have hlog_v : -Real.log v = (1 / 2) * (y + Real.log y) := by
          dsimp only [v]
          rw [one_div, Real.log_inv, Real.log_sqrt (mul_pos hn_pos hy_pos).le,
            Real.log_mul hn_pos.ne' hy_pos.ne']
          ring
        have hsqS : √((n : ℝ) * y) * √((n : ℝ) * y) = (n : ℝ) * y :=
          Real.mul_self_sqrt (mul_pos hn_pos hy_pos).le
        have hnv_eq : (n : ℝ) * v = √((n : ℝ) * y) / y := by
          dsimp only [v]
          rw [mul_one_div, div_eq_div_iff hS_pos.ne' hy_pos.ne']
          linarith
        calc (n : ℝ) * (v * (1 - Real.log v))
            = ((n : ℝ) * v) * (1 + (-Real.log v)) := by ring
          _ = (√((n : ℝ) * y) / y) * (1 + (1 / 2) * (y + Real.log y)) := by rw [hnv_eq, hlog_v]
          _ = √((n : ℝ) * y) * (1 / 2 + 1 / y + Real.log y / (2 * y)) := by
              field_simp [hy_pos.ne']
              ring
      have hbound_exp : (n : ℝ) * Real.binEntropyNat u ≤ (3 / 4 : ℝ) * √((n : ℝ) * y) := by
        calc (n : ℝ) * Real.binEntropyNat u
            ≤ (n : ℝ) * (v * (1 - Real.log v)) :=
              mul_le_mul_of_nonneg_left (h1.trans h2) hn_pos.le
          _ = √((n : ℝ) * y) * (1 / 2 + 1 / y + Real.log y / (2 * y)) := hnv
          _ ≤ √((n : ℝ) * y) * (3 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left (coeff_le_three_fourths hy) hS_pos.le
          _ = (3 / 4 : ℝ) * √((n : ℝ) * y) := mul_comm _ _
      exact hsum_exp.trans (Real.exp_le_exp.mpr hbound_exp)
  · intro C hC
    exact (hsz C hC).trans (add_le_add hnd le_rfl)

private lemma exists_hitting_of_containers {V : Type*} [Fintype V] (G : SimpleGraph V)
    {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 4)
    {𝒞 : Finset (Finset V)}
    (h𝒞_card : (𝒞.card : ℝ) ≤ Real.exp ((3 / 4 : ℝ) * √((Fintype.card V : ℝ) *
        Real.log (Fintype.card V : ℝ))))
    (h𝒞_sz : ∀ C ∈ 𝒞, (C.card : ℝ) ≤
        (Fintype.card V : ℝ) / √((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)) +
          (Fintype.card V : ℝ) / (2 - ε))
    (h𝒞_cov : ∀ I : Finset V, G.IsIndepSet (I : Set V) → ∃ C ∈ 𝒞, I ⊆ C)
    (hind : (1 / 4 + ε) * (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ))
    (hS_ge25 : 25 ≤ √((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)))
    (hS_eps : 2 / ε ≤ √((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ))) :
    (G.maxIndepHittingNum : ℝ) ≤
      (1 / ε) * √((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)) := by
  classical
  set n : ℕ := Fintype.card V
  set S : ℝ := √((n : ℝ) * Real.log (n : ℝ))
  set L : ℝ := (1 / ε) * S
  set m : ℕ := Nat.floor L
  have hS_pos : 0 < S := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle
    push Not at hle
    have hn0 : (n : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg n)
    have hS0 : S = 0 := by simp [S, hn0]
    linarith
  have hm_le : (m : ℝ) ≤ L := Nat.floor_le (by positivity)
  have hL_lt : L < (m : ℝ) + 1 := Nat.lt_floor_add_one L
  let 𝒞₀ : Finset (Finset V) := 𝒞.filter fun C ↦ (G.maxIndepFamily.filter (· ⊆ C)).Nonempty
  have hcore : ∀ C ∈ 𝒞₀, ∃ core : Finset V,
      (∀ I ∈ G.maxIndepFamily, I ⊆ C → core ⊆ I) ∧ ε * (n : ℝ) ≤ (core.card : ℝ) := by
    intro C hC
    have hℳ : (G.maxIndepFamily.filter (· ⊆ C)).Nonempty := (Finset.mem_filter.mp hC).2
    refine ⟨(G.maxIndepFamily.filter (· ⊆ C)).inf' hℳ id, ?_, ?_⟩
    · intro I hI hIC
      exact Finset.inf'_le id (Finset.mem_filter.mpr ⟨hI, hIC⟩)
    · have hhaj := SimpleGraph.hajnal_filter_card_inter_ge G C hℳ
      have hhaj_real : 2 * (G.indepNum : ℝ) ≤
          (((G.maxIndepFamily.filter (· ⊆ C)).inf' hℳ id).card : ℝ) + (C.card : ℝ) := by
        exact_mod_cast hhaj
      have hC_sz := h𝒞_sz C (Finset.mem_filter.mp hC).1
      have hsqrt_le : (n : ℝ) / S ≤ (1 / 2) * ε * (n : ℝ) := by
        rw [div_le_iff₀ hS_pos]
        have h1 : 2 ≤ ε * S := (div_le_iff₀' hε0).mp hS_eps
        nlinarith
      have h2eps : 0 < 2 - ε := by linarith
      have hdiff : ε * (n : ℝ) + (1 / 2) * ε * (n : ℝ) ≤
          (1 / 2 + 2 * ε) * (n : ℝ) - (n : ℝ) / (2 - ε) := by
        have hfrac : (5 / 8 : ℝ) * ε ≤ ε * (3 - 2 * ε) / (2 * (2 - ε)) := by
          rw [le_div_iff₀ (by linarith)]
          nlinarith
        have hid : (1 / 2 + 2 * ε) * (n : ℝ) - (n : ℝ) / (2 - ε) - ε * (n : ℝ) =
            (n : ℝ) * (ε * (3 - 2 * ε) / (2 * (2 - ε))) := by
          field_simp [h2eps.ne']
          ring
        nlinarith
      linarith
  choose coreOf hcore_sub hcore_card using fun C (hC : C ∈ 𝒞₀) ↦ hcore C hC
  let bad : Finset V → Finset (Fin m → V) := fun M ↦
    Fintype.piFinset fun _ : Fin m ↦ Finset.univ \ M
  have hbad_mem : ∀ M (X : Fin m → V), X ∈ bad M ↔ ∀ i : Fin m, X i ∉ M := by
    intro M X
    simp [bad, Fintype.mem_piFinset]
  have hbad_card : ∀ C (hC : C ∈ 𝒞₀),
      ((bad (coreOf C hC)).card : ℝ) ≤ (1 - ε) ^ m * (n : ℝ) ^ m := by
    intro C hC
    have hcard : (bad (coreOf C hC)).card = (n - (coreOf C hC).card) ^ m := by
      rw [Fintype.card_piFinset_const, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ]
    have hbase : ((n - (coreOf C hC).card : ℕ) : ℝ) ≤ (1 - ε) * (n : ℝ) := by
      have hle_n : (coreOf C hC).card ≤ n := Finset.card_le_univ _
      rw [Nat.cast_sub hle_n]
      have hc := hcore_card C hC
      linarith
    have hpow : ((n - (coreOf C hC).card : ℕ) : ℝ) ^ m ≤ ((1 - ε) * (n : ℝ)) ^ m :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hbase m
    rw [hcard, Nat.cast_pow]
    simpa [mul_pow] using hpow
  let allBad : Finset (Fin m → V) := 𝒞₀.attach.biUnion fun C ↦ bad (coreOf C.1 C.2)
  have h1ε_exp : (1 - ε) ^ m ≤ Real.exp (-ε * (m : ℝ)) := by
    have h1 : 1 - ε ≤ Real.exp (-ε) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-ε)
    have hpow : (1 - ε) ^ m ≤ (Real.exp (-ε)) ^ m :=
      pow_le_pow_left₀ (by linarith) h1 m
    rw [← Real.exp_nat_mul] at hpow
    simpa [mul_comm, neg_mul] using hpow
  have hexp_lt : (𝒞₀.card : ℝ) * (1 - ε) ^ m < 1 := by
    have hC0_le : (𝒞₀.card : ℝ) ≤ (𝒞.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    have hεm : S - 1 / 4 ≤ ε * (m : ℝ) := by
      have hmul : ε * (L - 1) < ε * (m : ℝ) := mul_lt_mul_of_pos_left (by linarith) hε0
      have hεL : ε * L = S := by
        simp only [L]
        field_simp [hε0.ne']
      nlinarith
    have hprod : (𝒞.card : ℝ) * Real.exp (-ε * (m : ℝ)) < 1 := by
      calc (𝒞.card : ℝ) * Real.exp (-ε * (m : ℝ))
          ≤ Real.exp ((3 / 4 : ℝ) * S) * Real.exp (1 / 4 - S) := by
            apply mul_le_mul h𝒞_card (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
              (Real.exp_pos _).le
        _ = Real.exp (1 / 4 - (1 / 4 : ℝ) * S) := by
            rw [← Real.exp_add]
            ring_nf
        _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    calc (𝒞₀.card : ℝ) * (1 - ε) ^ m
        ≤ (𝒞.card : ℝ) * Real.exp (-ε * (m : ℝ)) :=
          mul_le_mul hC0_le h1ε_exp (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
      _ < 1 := hprod
  have hallBad_lt : (allBad.card : ℝ) < ((Finset.univ : Finset (Fin m → V)).card : ℝ) := by
    have hbiu : allBad.card ≤ ∑ C ∈ 𝒞₀.attach, (bad (coreOf C.1 C.2)).card :=
      Finset.card_biUnion_le
    have hsum : (allBad.card : ℝ) ≤ (𝒞₀.card : ℝ) * (1 - ε) ^ m * (n : ℝ) ^ m := by
      calc (allBad.card : ℝ)
          ≤ ∑ C ∈ 𝒞₀.attach, ((bad (coreOf C.1 C.2)).card : ℝ) := by
            exact_mod_cast hbiu
        _ ≤ ∑ _C ∈ 𝒞₀.attach, (1 - ε) ^ m * (n : ℝ) ^ m :=
            Finset.sum_le_sum fun C _ ↦ hbad_card C.1 C.2
        _ = (𝒞₀.card : ℝ) * (1 - ε) ^ m * (n : ℝ) ^ m := by
            simp [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_assoc]
    have huniv : ((Finset.univ : Finset (Fin m → V)).card : ℝ) = (n : ℝ) ^ m := by
      simp [n]
    rw [huniv]
    have hnm_pos : 0 < (n : ℝ) ^ m := pow_pos hn_pos m
    exact hsum.trans_lt (by simpa [one_mul] using mul_lt_mul_of_pos_right hexp_lt hnm_pos)
  have hlt_nat : allBad.card < (Finset.univ : Finset (Fin m → V)).card := by
    exact_mod_cast hallBad_lt
  have hgood_ne : (Finset.univ \ allBad).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    omega
  obtain ⟨X, hX⟩ := hgood_ne
  rw [Finset.mem_sdiff] at hX
  let H : Finset V := Finset.univ.image X
  have hH_hit : G.IsMaxIndepTransversal H := by
    rw [SimpleGraph.isMaxIndepTransversal_iff]
    intro I hI
    obtain ⟨C, hC_mem, hIC⟩ := h𝒞_cov I (SimpleGraph.isIndepSet_of_mem_maxIndepFamily hI)
    have hC0 : C ∈ 𝒞₀ := Finset.mem_filter.mpr ⟨hC_mem, ⟨I, Finset.mem_filter.mpr ⟨hI, hIC⟩⟩⟩
    have hnot_bad : X ∉ bad (coreOf C hC0) := fun hbad ↦
      hX.2 (Finset.mem_biUnion.mpr ⟨⟨C, hC0⟩, Finset.mem_attach _ _, hbad⟩)
    rw [hbad_mem] at hnot_bad
    push Not at hnot_bad
    obtain ⟨i, hi⟩ := hnot_bad
    exact ⟨X i, Finset.mem_image_of_mem _ (Finset.mem_univ _), hcore_sub C hC0 I hI hIC hi⟩
  have hH_card : H.card ≤ m := (Finset.card_image_le).trans (by simp)
  have hhit_le : G.maxIndepHittingNum ≤ m :=
    (SimpleGraph.maxIndepHittingNum_le_of_isMaxIndepTransversal hH_hit).trans hH_card
  exact (by exact_mod_cast hhit_le : (G.maxIndepHittingNum : ℝ) ≤ (m : ℝ)).trans hm_le

/-- **Proposition 4.3 (`\ref{p14}`)**: For every `ε > 0`, there exists `n₀ : ℕ` such that every
`d`-regular graph `G` on `n ≥ n₀` vertices with `α(G) ≥ (1 / 4 + ε) n` satisfies both
`h(G) < (1 / ε) √(n log n) + 1` and `h(G) < (1 / ε) √(n log₂ n) + 1`. -/
theorem proposition_p14.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] {d : ℕ},
      n₀ ≤ Fintype.card V → G.IsRegularOfDegree d →
      (1 / 4 + ε) * (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) →
      ((G.maxIndepHittingNum : ℝ) <
          (1 / ε) * √((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)) + 1) ∧
      ((G.maxIndepHittingNum : ℝ) <
          (1 / ε) * √((Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ)) + 1) := by
  refine ⟨max (3 ^ 25) (Nat.ceil (4 / ε ^ 2)), fun {V} _ G _ {d} hn hreg hind ↦ ?_⟩
  set n : ℕ := Fintype.card V
  have hn325 : 3 ^ 25 ≤ n := (le_max_left _ _).trans hn
  have hn_ceil : Nat.ceil (4 / ε ^ 2) ≤ n := (le_max_right _ _).trans hn
  have hn_ge3 : 3 ≤ n := le_trans (by norm_num) hn325
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hlog3_gt1 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_three
  have hy_ge25 : 25 ≤ Real.log (n : ℝ) := by
    have hpow : (3 ^ 25 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn325
    have hlog_pow : Real.log ((3 : ℝ) ^ 25) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog_pow
    norm_num at hlog_pow
    nlinarith
  have hy_pos : 0 < Real.log (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hS_pos : 0 < √((n : ℝ) * Real.log (n : ℝ)) := Real.sqrt_pos.mpr (mul_pos hn_pos hy_pos)
  have hlog_lt_logb : (1 / ε) * √((n : ℝ) * Real.log (n : ℝ)) + 1 ≤
      (1 / ε) * √((n : ℝ) * Real.logb 2 (n : ℝ)) + 1 := by
    have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hlog_le : Real.log (n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.logb, le_div_iff₀ hlog2_pos]
      nlinarith
    have hsqrt_le : √((n : ℝ) * Real.log (n : ℝ)) ≤ √((n : ℝ) * Real.logb 2 (n : ℝ)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_le hn_pos.le)
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le (one_div_nonneg.mpr hε.le)
    linarith
  have hnat_bound : (G.maxIndepHittingNum : ℝ) <
      (1 / ε) * √((n : ℝ) * Real.log (n : ℝ)) + 1 := by
    by_cases hε_big : 1 / 4 < ε
    · have hlt : Fintype.card V < 2 * G.indepNum := by
        have h1 : (n : ℝ) < 2 * (G.indepNum : ℝ) := by nlinarith
        exact_mod_cast h1
      rw [G.maxIndepHittingNum_eq_one_of_card_lt_two_mul_indepNum hlt]
      have : 0 < (1 / ε) * √((n : ℝ) * Real.log (n : ℝ)) := mul_pos (one_div_pos.mpr hε) hS_pos
      linarith
    · push Not at hε_big
      by_cases hd_small : (d : ℝ) < (1 / ε) * √((n : ℝ) * Real.log (n : ℝ))
      · obtain ⟨v⟩ := hne
        have hdeg_le : G.maxIndepHittingNum ≤ d + 1 := by
          simpa [hreg v] using G.maxIndepHittingNum_le_degree_add_one v
        have hdeg_real : (G.maxIndepHittingNum : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hdeg_le
        linarith
      · push Not at hd_small
        have hS_ge25 : 25 ≤ √((n : ℝ) * Real.log (n : ℝ)) := by
          have hny : (625 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
            have hn25 : (25 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (by norm_num) hn325)
            nlinarith
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 25)]
          exact Real.sqrt_le_sqrt (by linarith)
        have hS_eps : 2 / ε ≤ √((n : ℝ) * Real.log (n : ℝ)) := by
          have hceil : 4 / ε ^ 2 ≤ (n : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast hn_ceil)
          have hny : (2 / ε) ^ 2 ≤ (n : ℝ) * Real.log (n : ℝ) := by
            have h1 : (2 / ε) ^ 2 = 4 / ε ^ 2 := by ring
            rw [h1]
            nlinarith
          have h2eps_pos : 0 ≤ 2 / ε := by positivity
          rw [← Real.sqrt_sq h2eps_pos]
          exact Real.sqrt_le_sqrt hny
        have hd1 : 1 ≤ d := by
          have h1d : (1 : ℝ) ≤ (d : ℝ) := by
            have h4 : (4 : ℝ) ≤ 1 / ε := by
              rw [le_div_iff₀ hε]
              linarith
            nlinarith
          exact_mod_cast h1d
        obtain ⟨𝒞, h𝒞_card, h𝒞_sz, h𝒞_cov⟩ :=
          container_card_bound G hd1 hreg hε (by linarith) hy_ge25 hd_small
        have hle := exists_hitting_of_containers G hε hε_big h𝒞_card h𝒞_sz h𝒞_cov hind
          hS_ge25 hS_eps
        linarith
  exact ⟨hnat_bound, lt_of_lt_of_le hnat_bound hlog_lt_logb⟩

end RegularHitting

end Papers.arxiv_2208_06858
