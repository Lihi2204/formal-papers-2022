module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Łuczak, Joanna Polcyn, Zahra Rahimi,
   "On the restricted size Ramsey number for a pair of cycles", arXiv:2208.08350,
   https://arxiv.org/abs/2208.08350, DOI: https://doi.org/10.1016/j.disc.2024.113891. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_08350.Defs

import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteConcentration
import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteTiling

/-!
# Binomial Random Seed Graphs for the `n`-Fit Construction

This module formalizes the probabilistic existence of a pseudorandom seed graph `\hat{G}` on
`2 * n - 1` vertices drawn from the uniform binomial model `G(2n - 1, 1 / 2)` for sufficiently
large `n`, concentrating all vertex degrees, pairwise codegrees, and directed subset interedge
counts simultaneously before degree-sequence adjustment.

## Main declarations

- `Papers.arxiv_2208_08350.IsPreFit`: seed-graph concentration predicate on `Fin (2 * n - 1)`
  with `_def`, `_iff`, `.degree_bound`, `.common_neighbors_bound`, and `.interedges_bound`.
- `Papers.arxiv_2208_08350.exists_isPreFit`: existence of a graph on `Fin (2 * n - 1)` satisfying
  `IsPreFit n G` for all sufficiently large `n`, proved under standard Lean axioms via finite
  product Bernstein concentration (`bernoulliBool_abs_tail`) and union bound
  (`exists_good_of_prodDist_sum_lt_one`).

## Source correspondence

- `main.tex` (`arXiv:2208.08350v1`):
  - Section 3, proof of Lemma 3.2, properties (a), (b), (c)
    (lines 314–327): `IsPreFit`, `exists_isPreFit` (consistent with Definition 3.1 (C) at line
    293, property (b) quantifies over distinct vertices `v ≠ w`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2208_08350

open Finset SimpleGraph

/-! ### 1. Seed-Graph Concentration Predicate `IsPreFit` -/

section PreFitDef

/-- A simple graph `G` on `Fin (2 * n - 1)` is an `n`-**pre-fit** seed graph if:
- every vertex degree lies within `n ^ 0.6` of `n`;
- every distinct vertex pair `v ≠ w` has codegree within `n ^ 0.6` of `n / 2`;
- every pair of vertex subsets `S, T` has `interedges` count within `n ^ 1.6` of `#S * #T / 2`. -/
def IsPreFit (n : ℕ) (G : SimpleGraph (Fin (2 * n - 1))) [DecidableRel G.Adj] : Prop :=
  (∀ v : Fin (2 * n - 1), |(G.degree v : ℝ) - (n : ℝ)| ≤ (n : ℝ) ^ (0.6 : ℝ)) ∧
  (∀ ⦃v w : Fin (2 * n - 1)⦄, v ≠ w →
    |(#(G.neighborFinset v ∩ G.neighborFinset w) : ℝ) - (n : ℝ) / 2| ≤ (n : ℝ) ^ (0.6 : ℝ)) ∧
  (∀ S T : Finset (Fin (2 * n - 1)),
    |(#(G.interedges S T) : ℝ) - (#S : ℝ) * (#T : ℝ) / 2| ≤ (n : ℝ) ^ (1.6 : ℝ))

/-- Definitional unfolding of `IsPreFit`. -/
theorem isPreFit_def (n : ℕ) (G : SimpleGraph (Fin (2 * n - 1))) [DecidableRel G.Adj] :
    IsPreFit n G =
      ((∀ v : Fin (2 * n - 1), |(G.degree v : ℝ) - (n : ℝ)| ≤ (n : ℝ) ^ (0.6 : ℝ)) ∧
      (∀ ⦃v w : Fin (2 * n - 1)⦄, v ≠ w →
        |(#(G.neighborFinset v ∩ G.neighborFinset w) : ℝ) - (n : ℝ) / 2| ≤
          (n : ℝ) ^ (0.6 : ℝ)) ∧
      (∀ S T : Finset (Fin (2 * n - 1)),
        |(#(G.interedges S T) : ℝ) - (#S : ℝ) * (#T : ℝ) / 2| ≤ (n : ℝ) ^ (1.6 : ℝ))) := by
  rfl

@[simp, grind =]
theorem isPreFit_iff {n : ℕ} {G : SimpleGraph (Fin (2 * n - 1))} [DecidableRel G.Adj] :
    IsPreFit n G ↔
      (∀ v : Fin (2 * n - 1), |(G.degree v : ℝ) - (n : ℝ)| ≤ (n : ℝ) ^ (0.6 : ℝ)) ∧
      (∀ ⦃v w : Fin (2 * n - 1)⦄, v ≠ w →
        |(#(G.neighborFinset v ∩ G.neighborFinset w) : ℝ) - (n : ℝ) / 2| ≤
          (n : ℝ) ^ (0.6 : ℝ)) ∧
      (∀ S T : Finset (Fin (2 * n - 1)),
        |(#(G.interedges S T) : ℝ) - (#S : ℝ) * (#T : ℝ) / 2| ≤ (n : ℝ) ^ (1.6 : ℝ)) := by
  rfl

/-- Degree concentration projection of `IsPreFit`. -/
theorem IsPreFit.degree_bound {n : ℕ} {G : SimpleGraph (Fin (2 * n - 1))} [DecidableRel G.Adj]
    (h : IsPreFit n G) (v : Fin (2 * n - 1)) :
    |(G.degree v : ℝ) - (n : ℝ)| ≤ (n : ℝ) ^ (0.6 : ℝ) :=
  h.1 v

/-- Distinct-pair codegree concentration projection of `IsPreFit`. -/
theorem IsPreFit.common_neighbors_bound {n : ℕ} {G : SimpleGraph (Fin (2 * n - 1))}
    [DecidableRel G.Adj] (h : IsPreFit n G) {v w : Fin (2 * n - 1)} (hvw : v ≠ w) :
    |(#(G.neighborFinset v ∩ G.neighborFinset w) : ℝ) - (n : ℝ) / 2| ≤ (n : ℝ) ^ (0.6 : ℝ) :=
  h.2.1 hvw

/-- Subset interedge concentration projection of `IsPreFit`. -/
theorem IsPreFit.interedges_bound {n : ℕ} {G : SimpleGraph (Fin (2 * n - 1))} [DecidableRel G.Adj]
    (h : IsPreFit n G) (S T : Finset (Fin (2 * n - 1))) :
    |(#(G.interedges S T) : ℝ) - (#S : ℝ) * (#T : ℝ) / 2| ≤ (n : ℝ) ^ (1.6 : ℝ) :=
  h.2.2 S T

end PreFitDef

/-! ### 2. Binomial Random Graph Model on `Fin (2 * n - 1)` -/

section BinomialModel

private abbrev edgeCount (n : ℕ) : ℕ :=
  #(⊤ : SimpleGraph (Fin (2 * n - 1))).edgeFinset

private noncomputable def edgeEquiv (n : ℕ) :
    Fin (edgeCount n) ≃ (⊤ : SimpleGraph (Fin (2 * n - 1))).edgeFinset :=
  (⊤ : SimpleGraph (Fin (2 * n - 1))).edgeFinset.equivFin.symm

private noncomputable def edgeIdx {n : ℕ} {u v : Fin (2 * n - 1)} (h : u ≠ v) :
    Fin (edgeCount n) :=
  (edgeEquiv n).symm ⟨s(u, v), mem_edgeFinset.mpr ((top_adj u v).mpr h)⟩

private lemma edgeIdx_symm {n : ℕ} {u v : Fin (2 * n - 1)} (h : u ≠ v) :
    edgeIdx h = edgeIdx h.symm :=
  congrArg (edgeEquiv n).symm (Subtype.ext Sym2.eq_swap)

private lemma edgeEquiv_edgeIdx {n : ℕ} {u v : Fin (2 * n - 1)} (h : u ≠ v) :
    ((edgeEquiv n (edgeIdx h)).1 : Sym2 (Fin (2 * n - 1))) = s(u, v) := by
  simp [edgeIdx]

private noncomputable def binomialGraph {n : ℕ} (ω : Fin (edgeCount n) → Bool) :
    SimpleGraph (Fin (2 * n - 1)) where
  Adj u v := ∃ h : u ≠ v, ω (edgeIdx h) = true
  symm := ⟨fun _ _ ⟨h, hω⟩ ↦ ⟨h.symm, by rwa [← edgeIdx_symm h]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

private noncomputable instance instDecidableRelBinomialGraph {n : ℕ}
    (ω : Fin (edgeCount n) → Bool) : DecidableRel (binomialGraph ω).Adj := fun u v ↦
  decidable_of_iff (if h : u ≠ v then ω (edgeIdx h) = true else False) (by
    split_ifs with h <;> simp [binomialGraph, h])

private lemma binomialGraph_adj_of_ne {n : ℕ} (ω : Fin (edgeCount n) → Bool)
    {u v : Fin (2 * n - 1)} (h : u ≠ v) :
    (binomialGraph ω).Adj u v ↔ ω (edgeIdx h) = true :=
  ⟨fun ⟨_, hω⟩ ↦ hω, fun hω ↦ ⟨h, hω⟩⟩

end BinomialModel

/-! ### 3. Fair-Coin Concentration Helpers on `Fin E → Bool` -/

section ConcentrationHelpers

private lemma bernoulli_weighted_half_tail {E : ℕ} (a : Fin E → ℝ) {b M u : ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b) (hb : 0 < b)
    (hsum : ∑ i : Fin E, a i ≤ M) (hu : 0 < u) :
    let w : ∀ _ : Fin E, Bool → ℝ := fun _ ↦ bernoulliBoolWeight (1 / 2)
    let f : (Fin E → Bool) → ℝ := fun ω ↦ ∑ i : Fin E, if ω i then a i else 0
    ∑ ω ∈ univ.filter (fun ω : Fin E → Bool ↦ u ≤ |f ω - (∑ i : Fin E, a i) / 2|),
      prodDistWeight w ω ≤
        2 * Real.exp (-u ^ 2 / (2 * b * M + 2 * b * u)) := by
  classical
  intro w f
  have hM0 : 0 ≤ M := le_trans (sum_nonneg fun i _ ↦ ha0 i) hsum
  have hμ : ∑ ω : Fin E → Bool, prodDistWeight w ω * f ω = (∑ i : Fin E, a i) / 2 := by
    have h := sum_prodDistWeight_bernoulli_sum (fun _ : Fin E ↦ (1 / 2 : ℝ)) univ a
    simp only [w, f] at h ⊢
    rw [h, ← mul_sum]
    ring
  have hV : ∑ i : Fin E, (1 / 2 : ℝ) * (a i) ^ 2 ≤ b * M / 2 := by
    calc ∑ i : Fin E, (1 / 2 : ℝ) * (a i) ^ 2
        ≤ ∑ i : Fin E, (1 / 2 : ℝ) * (b * a i) :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (by rw [sq]; exact mul_le_mul_of_nonneg_right (hab i) (ha0 i)) (by positivity)
      _ = (b / 2) * ∑ i : Fin E, a i := by simp_rw [← mul_assoc, ← mul_sum]; ring
      _ ≤ b * M / 2 := by linarith [mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ b / 2)]
  have hlip : ∀ (i : Fin E) (ω : Fin E → Bool),
      |f (Function.update ω i true) - f (Function.update ω i false)| ≤ a i := fun i ω ↦ by
    have h1 : f (Function.update ω i true) =
        a i + ∑ j ∈ univ.erase i, if ω j then a j else 0 := by
      dsimp only [f]
      rw [← add_sum_erase univ _ (mem_univ i), Function.update_self]
      simp only [↓reduceIte, add_right_inj]
      exact sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (mem_erase.mp hj).1]
    have h2 : f (Function.update ω i false) =
        0 + ∑ j ∈ univ.erase i, if ω j then a j else 0 := by
      dsimp only [f]
      rw [← add_sum_erase univ _ (mem_univ i), Function.update_self]
      simp only [Bool.false_eq_true, ↓reduceIte, add_right_inj]
      exact sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [h1, h2]; ring_nf; rw [abs_of_nonneg (ha0 i)]
  have htail := bernoulliBool_abs_tail (q := fun _ : Fin E ↦ (1 / 2 : ℝ))
    (fun _ ↦ by positivity) (fun _ ↦ by norm_num) f a (b := b) (V := b * M / 2) (u := u)
    ha0 hab hb.le hV hu hlip (by positivity)
  have hfilt : univ.filter (fun ω : Fin E → Bool ↦ u ≤ |f ω - (∑ i : Fin E, a i) / 2|) =
      univ.filter (fun ω : Fin E → Bool ↦ u ≤ |f ω - ∑ ω', prodDistWeight w ω' * f ω'|) := by
    ext ω; simp only [mem_filter, mem_univ, true_and, hμ]
  have hden : 4 * (b * M / 2) + 2 * b * u = 2 * b * M + 2 * b * u := by ring
  rw [hfilt, ← hden]
  exact htail

private lemma bernoulli_pair_half_tail {E : ℕ} (S : Finset (Fin E × Fin E))
    (hfst : Set.InjOn Prod.fst (S : Set (Fin E × Fin E)))
    (hsnd : Set.InjOn Prod.snd (S : Set (Fin E × Fin E)))
    (hdisj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁.1 ≠ p₂.2)
    {M u : ℝ} (hM : (#S : ℝ) ≤ M) (hu : 0 < u) :
    let w : ∀ _ : Fin E, Bool → ℝ := fun _ ↦ bernoulliBoolWeight (1 / 2)
    ∑ ω ∈ univ.filter (fun ω : Fin E → Bool ↦
      u ≤ |((#(S.filter fun p ↦ ω p.1 = true ∧ ω p.2 = true) : ℕ) : ℝ) - (#S : ℝ) / 4|),
      prodDistWeight w ω ≤
        2 * Real.exp (-u ^ 2 / (4 * M + 2 * u)) := by
  classical
  intro w
  let f : (Fin E → Bool) → ℝ := fun ω ↦ ∑ p ∈ S, if ω p.1 ∧ ω p.2 then (1 : ℝ) else 0
  have hf_eq : ∀ ω : Fin E → Bool,
      f ω = (#(S.filter fun p ↦ ω p.1 = true ∧ ω p.2 = true) : ℝ) := fun ω ↦ by
    dsimp only [f]
    rw [card_eq_sum_ones, Nat.cast_sum, ← sum_filter]
    exact sum_congr rfl fun _ _ ↦ by simp
  have hμ : ∑ ω : Fin E → Bool, prodDistWeight w ω * f ω = (#S : ℝ) / 4 := by
    dsimp only [f]; simp_rw [mul_sum]; rw [sum_comm]
    have hpt : ∀ p ∈ S,
        ∑ ω : Fin E → Bool, prodDistWeight w ω * (if ω p.1 ∧ ω p.2 then (1 : ℝ) else 0) =
          1 / 4 := fun p hp ↦ by
      have h := SimpleGraph.sum_prodDistWeight_bernoulli_pair
        (fun _ : Fin E ↦ (1 / 2 : ℝ)) (hdisj p hp p hp)
      simp only [w] at h ⊢; linarith
    rw [sum_congr rfl hpt, sum_const, nsmul_eq_mul]; ring
  let I : Finset (Fin E) := S.image Prod.fst ∪ S.image Prod.snd
  let c : Fin E → ℝ := fun i ↦ if i ∈ I then 1 else 0
  have hM0 : 0 ≤ M := le_trans (Nat.cast_nonneg _) hM
  have hI_card : (#I : ℝ) ≤ 2 * M := by
    have hnat : #I ≤ 2 * #S := by
      calc #I ≤ #(S.image Prod.fst) + #(S.image Prod.snd) := card_union_le _ _
        _ ≤ #S + #S := Nat.add_le_add card_image_le card_image_le
        _ = 2 * #S := by ring
    linarith [show (#I : ℝ) ≤ 2 * (#S : ℝ) by exact_mod_cast hnat]
  have hV : ∑ i : Fin E, (1 / 2 : ℝ) * (c i) ^ 2 ≤ M := by
    have hpt : ∀ i : Fin E, (1 / 2 : ℝ) * (c i) ^ 2 = if i ∈ I then (1 / 2 : ℝ) else 0 :=
      fun i ↦ by dsimp only [c]; split_ifs <;> ring
    simp_rw [hpt, ← sum_filter]
    have hf : univ.filter (fun i : Fin E ↦ i ∈ I) = I := by ext i; simp
    rw [hf, sum_const, nsmul_eq_mul]; linarith
  have hlip : ∀ (i : Fin E) (ω : Fin E → Bool),
      |f (Function.update ω i true) - f (Function.update ω i false)| ≤ c i := fun i ω ↦ by
    by_cases hi : i ∈ I
    · have hex : ∃ p₀ ∈ S, ∀ p ∈ S.erase p₀, p.1 ≠ i ∧ p.2 ≠ i := by
        rcases mem_union.mp hi with h1 | h2
        · obtain ⟨p₀, hp₀, rfl⟩ := mem_image.mp h1
          exact ⟨p₀, hp₀, fun p hp ↦ ⟨fun heq ↦ (mem_erase.mp hp).1
            (hfst (mem_of_mem_erase hp) hp₀ heq),
            fun heq ↦ hdisj p₀ hp₀ p (mem_of_mem_erase hp) heq.symm⟩⟩
        · obtain ⟨p₀, hp₀, rfl⟩ := mem_image.mp h2
          exact ⟨p₀, hp₀, fun p hp ↦ ⟨fun heq ↦ hdisj p (mem_of_mem_erase hp) p₀ hp₀ heq,
            fun heq ↦ (mem_erase.mp hp).1 (hsnd (mem_of_mem_erase hp) hp₀ heq)⟩⟩
      obtain ⟨p₀, hp₀, hrest⟩ := hex
      have hdiff : f (Function.update ω i true) - f (Function.update ω i false) =
          (if Function.update ω i true p₀.1 ∧ Function.update ω i true p₀.2
            then (1 : ℝ) else 0) -
          (if Function.update ω i false p₀.1 ∧ Function.update ω i false p₀.2
            then (1 : ℝ) else 0) := by
        dsimp only [f]
        rw [← add_sum_erase S _ hp₀, ← add_sum_erase S _ hp₀]
        have hrest_eq :
            (∑ p ∈ S.erase p₀,
              if Function.update ω i true p.1 ∧ Function.update ω i true p.2
              then (1 : ℝ) else 0) =
            ∑ p ∈ S.erase p₀,
              if Function.update ω i false p.1 ∧ Function.update ω i false p.2
              then (1 : ℝ) else 0 :=
          sum_congr rfl fun p hp ↦ by
            obtain ⟨h1, h2⟩ := hrest p hp
            rw [Function.update_of_ne h1, Function.update_of_ne h2,
              Function.update_of_ne h1, Function.update_of_ne h2]
        linarith
      rw [hdiff]; simp only [c, hi, ↓reduceIte]; split_ifs <;> norm_num
    · have heq : f (Function.update ω i true) = f (Function.update ω i false) := by
        dsimp only [f]
        refine sum_congr rfl fun p hp ↦ ?_
        have h1 : p.1 ≠ i := fun h ↦ hi (mem_union.mpr (Or.inl (mem_image.mpr ⟨p, hp, h⟩)))
        have h2 : p.2 ≠ i := fun h ↦ hi (mem_union.mpr (Or.inr (mem_image.mpr ⟨p, hp, h⟩)))
        rw [Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h1, Function.update_of_ne h2]
      rw [heq, sub_self, abs_zero]; simp [c, hi]
  have htail := bernoulliBool_abs_tail (q := fun _ : Fin E ↦ (1 / 2 : ℝ))
    (fun _ ↦ by positivity) (fun _ ↦ by norm_num) f c (b := 1) (V := M) (u := u)
    (fun i ↦ by dsimp only [c]; split_ifs <;> norm_num)
    (fun i ↦ by dsimp only [c]; split_ifs <;> norm_num)
    zero_le_one hV hu hlip (by positivity)
  have hfilt : univ.filter (fun ω : Fin E → Bool ↦
      u ≤ |((#(S.filter fun p ↦ ω p.1 = true ∧ ω p.2 = true) : ℕ) : ℝ) - (#S : ℝ) / 4|) =
      univ.filter (fun ω : Fin E → Bool ↦ u ≤ |f ω - ∑ ω', prodDistWeight w ω' * f ω'|) := by
    ext ω
    simp only [mem_filter, mem_univ, true_and]
    rw [hμ, hf_eq]
  have hden : 4 * M + 2 * 1 * u = 4 * M + 2 * u := by ring
  rw [hfilt, ← hden]
  exact htail

end ConcentrationHelpers

/-! ### 4. Individual Bad-Event Tail Bounds for `(a)`, `(b)`, and `(c)` -/

section BadEventBounds

private lemma sym2_right_inj {α : Type*} {v x y : α} (h : s(v, x) = s(v, y)) : x = y := by
  rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private lemma edgeIdx_right_inj {n : ℕ} {v x y : Fin (2 * n - 1)}
    (hx : v ≠ x) (hy : v ≠ y) (h : edgeIdx hx = edgeIdx hy) : x = y := by
  have hs := congrArg (fun i ↦ (edgeEquiv n i).1) h
  rw [edgeEquiv_edgeIdx, edgeEquiv_edgeIdx] at hs
  exact sym2_right_inj hs

private lemma rpow_point_six_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (0.6 : ℝ) ≤ (n : ℝ) ∧
    ((1 / 2 : ℝ) * (n : ℝ) ^ (0.6 : ℝ)) ^ 2 =
      (1 / 4 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (0.2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨?_, ?_⟩
  · calc (n : ℝ) ^ (0.6 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  · rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (0.6 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
    have h12 : (0.6 : ℝ) * (2 : ℕ) = (1 : ℝ) + (0.2 : ℝ) := by norm_num
    rw [h12, Real.rpow_add hn_pos, Real.rpow_one]
    ring

private lemma bad_degree_prob_le {n : ℕ} (hn : 2 ≤ n) (hn6 : 2 ≤ (n : ℝ) ^ (0.6 : ℝ))
    (v : Fin (2 * n - 1)) :
    let w : ∀ _ : Fin (edgeCount n), Bool → ℝ := fun _ ↦ bernoulliBoolWeight (1 / 2)
    ∑ ω ∈ univ.filter (fun ω : Fin (edgeCount n) → Bool ↦
      (n : ℝ) ^ (0.6 : ℝ) < |((binomialGraph ω).degree v : ℝ) - (n : ℝ)|),
      prodDistWeight w ω ≤
        2 * Real.exp (-(1 / 20 : ℝ) * (n : ℝ) ^ (0.2 : ℝ)) := by
  classical
  intro w
  let emb : {u : Fin (2 * n - 1) // u ∈ univ.erase v} ↪ Fin (edgeCount n) :=
    ⟨fun u ↦ edgeIdx (ne_of_mem_erase u.2).symm,
      fun u₁ u₂ h ↦ Subtype.ext (edgeIdx_right_inj
        (ne_of_mem_erase u₁.2).symm (ne_of_mem_erase u₂.2).symm h)⟩
  let S : Finset (Fin (edgeCount n)) := (univ.erase v).attach.map emb
  have hS_card : #S = 2 * n - 2 := by
    rw [card_map, card_attach, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]; omega
  let a : Fin (edgeCount n) → ℝ := fun i ↦ if i ∈ S then 1 else 0
  have ha_sum : ∑ i : Fin (edgeCount n), a i = ((2 * n - 2 : ℕ) : ℝ) := by
    simp only [a, ← sum_filter]
    have hf : univ.filter (fun i ↦ i ∈ S) = S := by ext i; simp
    rw [hf, sum_const, nsmul_eq_mul, mul_one, hS_card]
  have hdeg_eq : ∀ ω : Fin (edgeCount n) → Bool,
      ((binomialGraph ω).degree v : ℝ) = ∑ i : Fin (edgeCount n), if ω i then a i else 0 := by
    intro ω
    have hnb : (binomialGraph ω).neighborFinset v =
        (univ.erase v).filter (fun u ↦ (binomialGraph ω).Adj v u) := by
      ext u
      simp only [mem_neighborFinset, mem_filter, mem_erase, mem_univ, and_true]
      exact ⟨fun h ↦ ⟨(binomialGraph ω).ne_of_adj h |>.symm, h⟩, fun h ↦ h.2⟩
    have hcard : #((univ.erase v).filter (fun u ↦ (binomialGraph ω).Adj v u)) =
        #(S.filter (fun i ↦ ω i = true)) := by
      refine card_bij (fun u hu ↦ emb ⟨u, (mem_filter.mp hu).1⟩) ?_ ?_ ?_
      · intro u hu
        obtain ⟨hu_er, hadj⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨mem_map.mpr ⟨⟨u, hu_er⟩, mem_attach _ _, rfl⟩,
          (binomialGraph_adj_of_ne ω (ne_of_mem_erase hu_er).symm).mp hadj⟩
      · intro u₁ _ u₂ _ heq
        exact congrArg Subtype.val (emb.injective heq)
      · intro i hi
        obtain ⟨hiS, hωi⟩ := mem_filter.mp hi
        obtain ⟨⟨u, hu_er⟩, _, rfl⟩ := mem_map.mp hiS
        exact ⟨u, mem_filter.mpr ⟨hu_er,
          (binomialGraph_adj_of_ne ω (ne_of_mem_erase hu_er).symm).mpr hωi⟩, rfl⟩
    rw [← card_neighborFinset_eq_degree, hnb, hcard, card_eq_sum_ones, Nat.cast_sum,
      Nat.cast_one, sum_filter,
      sum_congr rfl fun i hi ↦ (by simp [a, hi] :
        (if ω i = true then (1 : ℝ) else 0) = if ω i = true then a i else 0)]
    exact sum_subset (subset_univ S) fun i _ hiS ↦ by simp [a, hiS]
  let u : ℝ := (1 / 2 : ℝ) * (n : ℝ) ^ (0.6 : ℝ)
  have hu : 0 < u := by positivity
  have hsub : univ.filter (fun ω : Fin (edgeCount n) → Bool ↦
      (n : ℝ) ^ (0.6 : ℝ) < |((binomialGraph ω).degree v : ℝ) - (n : ℝ)|) ⊆
      univ.filter (fun ω : Fin (edgeCount n) → Bool ↦
        u ≤ |(∑ i, if ω i then a i else 0) - (∑ i, a i) / 2|) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω ⊢
    rw [← hdeg_eq ω, ha_sum]
    have hcast : ((2 * n - 2 : ℕ) : ℝ) / 2 = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat]; ring
    rw [hcast]
    set X : ℝ := ((binomialGraph ω).degree v : ℝ)
    have htri : |X - (n : ℝ)| ≤ |X - ((n : ℝ) - 1)| + 1 := by
      have : X - (n : ℝ) = (X - ((n : ℝ) - 1)) - 1 := by ring
      rw [this]; exact (abs_sub _ _).trans (by norm_num)
    dsimp only [u]; linarith
  have hM : ∑ i : Fin (edgeCount n), a i ≤ 2 * (n : ℝ) := by
    rw [ha_sum]; exact_mod_cast (by omega : 2 * n - 2 ≤ 2 * n)
  have hprob := (sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦
    prodDistWeight_nonneg (fun _ ↦ bernoulliBoolWeight_nonneg (by norm_num) (by norm_num)) ω).trans
    (bernoulli_weighted_half_tail a (b := 1) (M := 2 * (n : ℝ)) (u := u)
      (fun i ↦ by dsimp only [a]; split_ifs <;> norm_num)
      (fun i ↦ by dsimp only [a]; split_ifs <;> norm_num) zero_lt_one hM hu)
  refine hprob.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  obtain ⟨hr6_le, hu_sq⟩ := rpow_point_six_bounds (by omega : 1 ≤ n)
  have hden_pos : 0 < 2 * 1 * (2 * (n : ℝ)) + 2 * 1 * u := by positivity
  rw [div_le_iff₀ hden_pos]; dsimp only [u] at hu_sq ⊢; rw [hu_sq]
  have hr2_nn : 0 ≤ (n : ℝ) ^ (0.2 : ℝ) := Real.rpow_nonneg (by positivity) _
  nlinarith

private lemma bad_codegree_prob_le {n : ℕ} (hn : 2 ≤ n) (hn6 : 2 ≤ (n : ℝ) ^ (0.6 : ℝ))
    {v w₀ : Fin (2 * n - 1)} (hvw : v ≠ w₀) :
    let w : ∀ _ : Fin (edgeCount n), Bool → ℝ := fun _ ↦ bernoulliBoolWeight (1 / 2)
    ∑ ω ∈ univ.filter (fun ω : Fin (edgeCount n) → Bool ↦
      (n : ℝ) ^ (0.6 : ℝ) <
        |(#((binomialGraph ω).neighborFinset v ∩ (binomialGraph ω).neighborFinset w₀) : ℝ) -
          (n : ℝ) / 2|),
      prodDistWeight w ω ≤
        2 * Real.exp (-(1 / 36 : ℝ) * (n : ℝ) ^ (0.2 : ℝ)) := by
  classical
  intro w
  let U : Finset (Fin (2 * n - 1)) := (univ.erase v).erase w₀
  have hU_card : #U = 2 * n - 3 := by
    have hw_mem : w₀ ∈ univ.erase v := mem_erase.mpr ⟨hvw.symm, mem_univ _⟩
    rw [card_erase_of_mem hw_mem, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
    omega
  have hxv : ∀ x ∈ U, v ≠ x := fun x hx ↦ (mem_erase.mp (mem_of_mem_erase hx)).1.symm
  have hxw : ∀ x ∈ U, w₀ ≠ x := fun x hx ↦ (mem_erase.mp hx).1.symm
  let emb : {x : Fin (2 * n - 1) // x ∈ U} ↪ Fin (edgeCount n) × Fin (edgeCount n) :=
    ⟨fun x ↦ (edgeIdx (hxv x.1 x.2), edgeIdx (hxw x.1 x.2)),
      fun x₁ x₂ h ↦ Subtype.ext (edgeIdx_right_inj
        (hxv x₁.1 x₁.2) (hxv x₂.1 x₂.2) (Prod.mk.inj h).1)⟩
  let S : Finset (Fin (edgeCount n) × Fin (edgeCount n)) := U.attach.map emb
  have hS_card : #S = 2 * n - 3 := by rw [card_map, card_attach, hU_card]
  have hfst : Set.InjOn Prod.fst (S : Set (Fin (edgeCount n) × Fin (edgeCount n))) := by
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨x₁, _, rfl⟩ := mem_map.mp (mem_coe.mp hp₁)
    obtain ⟨x₂, _, rfl⟩ := mem_map.mp (mem_coe.mp hp₂)
    exact congrArg emb (Subtype.ext (edgeIdx_right_inj (hxv x₁.1 x₁.2) (hxv x₂.1 x₂.2) heq))
  have hsnd : Set.InjOn Prod.snd (S : Set (Fin (edgeCount n) × Fin (edgeCount n))) := by
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨x₁, _, rfl⟩ := mem_map.mp (mem_coe.mp hp₁)
    obtain ⟨x₂, _, rfl⟩ := mem_map.mp (mem_coe.mp hp₂)
    exact congrArg emb (Subtype.ext (edgeIdx_right_inj (hxw x₁.1 x₁.2) (hxw x₂.1 x₂.2) heq))
  have hdisj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁.1 ≠ p₂.2 := by
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨x₁, _, rfl⟩ := mem_map.mp hp₁
    obtain ⟨x₂, _, rfl⟩ := mem_map.mp hp₂
    have hs : (edgeEquiv n (edgeIdx (hxv x₁.1 x₁.2))).1 =
        (edgeEquiv n (edgeIdx (hxw x₂.1 x₂.2))).1 :=
      congrArg (fun i ↦ (edgeEquiv n i).1) heq
    rw [edgeEquiv_edgeIdx, edgeEquiv_edgeIdx] at hs
    rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hvw h1
    · exact hxv x₂.1 x₂.2 h1
  have hcod_eq : ∀ ω : Fin (edgeCount n) → Bool,
      #((binomialGraph ω).neighborFinset v ∩ (binomialGraph ω).neighborFinset w₀) =
        #(S.filter fun p ↦ ω p.1 = true ∧ ω p.2 = true) := by
    intro ω
    have hnb : (binomialGraph ω).neighborFinset v ∩ (binomialGraph ω).neighborFinset w₀ =
        U.filter (fun x ↦ (binomialGraph ω).Adj v x ∧ (binomialGraph ω).Adj w₀ x) := by
      ext x
      simp only [U, mem_inter, mem_neighborFinset, mem_filter, mem_erase, mem_univ, and_true]
      exact ⟨fun ⟨hvx, hwx⟩ ↦ ⟨⟨((binomialGraph ω).ne_of_adj hwx).symm,
        ((binomialGraph ω).ne_of_adj hvx).symm⟩, hvx, hwx⟩, fun h ↦ h.2⟩
    rw [hnb]
    refine card_bij (fun x hx ↦ emb ⟨x, (mem_filter.mp hx).1⟩) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxU, hvx, hwx⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_map.mpr ⟨⟨x, hxU⟩, mem_attach _ _, rfl⟩,
        (binomialGraph_adj_of_ne ω (hxv x hxU)).mp hvx,
        (binomialGraph_adj_of_ne ω (hxw x hxU)).mp hwx⟩
    · intro x₁ _ x₂ _ heq
      exact congrArg Subtype.val (emb.injective heq)
    · intro p hp
      obtain ⟨hpS, h1, h2⟩ := mem_filter.mp hp
      obtain ⟨⟨x, hxU⟩, _, rfl⟩ := mem_map.mp hpS
      exact ⟨x, mem_filter.mpr ⟨hxU,
        (binomialGraph_adj_of_ne ω (hxv x hxU)).mpr h1,
        (binomialGraph_adj_of_ne ω (hxw x hxU)).mpr h2⟩, rfl⟩
  let u : ℝ := (1 / 2 : ℝ) * (n : ℝ) ^ (0.6 : ℝ)
  have hu : 0 < u := by positivity
  have hsub : univ.filter (fun ω : Fin (edgeCount n) → Bool ↦
      (n : ℝ) ^ (0.6 : ℝ) <
        |(#((binomialGraph ω).neighborFinset v ∩ (binomialGraph ω).neighborFinset w₀) : ℝ) -
          (n : ℝ) / 2|) ⊆
      univ.filter (fun ω : Fin (edgeCount n) → Bool ↦
        u ≤ |((#(S.filter fun p ↦ ω p.1 = true ∧ ω p.2 = true) : ℕ) : ℝ) - (#S : ℝ) / 4|) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω ⊢
    rw [← hcod_eq ω, hS_card]
    have hcast : ((2 * n - 3 : ℕ) : ℝ) / 4 = (n : ℝ) / 2 - 3 / 4 := by
      rw [Nat.cast_sub (by omega : 3 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]; ring
    rw [hcast]
    set X : ℝ := (#((binomialGraph ω).neighborFinset v ∩ (binomialGraph ω).neighborFinset w₀) : ℝ)
    have htri : |X - (n : ℝ) / 2| ≤ |X - ((n : ℝ) / 2 - 3 / 4)| + 3 / 4 := by
      have : X - (n : ℝ) / 2 = (X - ((n : ℝ) / 2 - 3 / 4)) - 3 / 4 := by ring
      rw [this]; exact (abs_sub _ _).trans (by norm_num)
    dsimp only [u]; linarith
  have hM : (#S : ℝ) ≤ 2 * (n : ℝ) := by
    rw [hS_card]; exact_mod_cast (by omega : 2 * n - 3 ≤ 2 * n)
  have hprob := (sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦
    prodDistWeight_nonneg (fun _ ↦ bernoulliBoolWeight_nonneg (by norm_num) (by norm_num)) ω).trans
    (bernoulli_pair_half_tail S hfst hsnd hdisj hM hu)
  refine hprob.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  obtain ⟨hr6_le, hu_sq⟩ := rpow_point_six_bounds (by omega : 1 ≤ n)
  have hden_pos : 0 < 4 * (2 * (n : ℝ)) + 2 * u := by positivity
  rw [div_le_iff₀ hden_pos]; dsimp only [u] at hu_sq ⊢; rw [hu_sq]
  have hr2_nn : 0 ≤ (n : ℝ) ^ (0.2 : ℝ) := Real.rpow_nonneg (by positivity) _
  nlinarith

private lemma bad_interedges_prob_le {n : ℕ} (hn : 2 ≤ n) (hn6 : 2 ≤ (n : ℝ) ^ (0.6 : ℝ))
    (S T : Finset (Fin (2 * n - 1))) :
    let w : ∀ _ : Fin (edgeCount n), Bool → ℝ := fun _ ↦ bernoulliBoolWeight (1 / 2)
    ∑ ω ∈ univ.filter (fun ω : Fin (edgeCount n) → Bool ↦
      (n : ℝ) ^ (1.6 : ℝ) <
        |(#((binomialGraph ω).interedges S T) : ℝ) - (#S : ℝ) * (#T : ℝ) / 2|),
      prodDistWeight w ω ≤
        2 * Real.exp (-(1 / 72 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (0.2 : ℝ))) := by
  classical
  intro w
  let P : Finset (Fin (2 * n - 1) × Fin (2 * n - 1)) := (S ×ˢ T).filter (fun p ↦ p.1 ≠ p.2)
  let fiber (i : Fin (edgeCount n)) : Finset (Fin (2 * n - 1) × Fin (2 * n - 1)) :=
    P.filter (fun p ↦ s(p.1, p.2) = (edgeEquiv n i).1)
  let a : Fin (edgeCount n) → ℝ := fun i ↦ (#(fiber i) : ℝ)
  have hP_biUnion : P = univ.biUnion fiber := by
    ext ⟨x, y⟩
    simp only [P, fiber, mem_biUnion, mem_univ, true_and, mem_filter]
    exact ⟨fun hP ↦ ⟨edgeIdx hP.2, hP, (edgeEquiv_edgeIdx hP.2).symm⟩, fun ⟨_, h, _⟩ ↦ h⟩
  have hfiber_disj :
      ((univ : Finset (Fin (edgeCount n))) : Set (Fin (edgeCount n))).PairwiseDisjoint fiber := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    exact hij ((edgeEquiv n).injective
      (Subtype.ext (((mem_filter.mp hpi).2).symm.trans (mem_filter.mp hpj).2)))
  have ha_sum : ∑ i : Fin (edgeCount n), a i = (#P : ℝ) := by
    dsimp only [a]; rw [← Nat.cast_sum, ← card_biUnion hfiber_disj, ← hP_biUnion]
  have ha_le_two : ∀ i : Fin (edgeCount n), a i ≤ 2 := fun i ↦ by
    dsimp only [a]
    rcases heq : edgeEquiv n i with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hsub : fiber i ⊆ {(x, y), (y, x)} := by
        intro ⟨u, v⟩ huv
        have hs : s(u, v) = s(x, y) := by
          have h1 := (mem_filter.mp huv).2
          rwa [heq] at h1
        simp only [mem_insert, mem_singleton, Prod.mk.injEq]
        exact Sym2.eq_iff.mp hs
      exact_mod_cast (card_le_card hsub).trans card_le_two
  have hinter_eq : ∀ ω : Fin (edgeCount n) → Bool,
      (#((binomialGraph ω).interedges S T) : ℝ) =
        ∑ i : Fin (edgeCount n), if ω i then a i else 0 := by
    intro ω
    have heq_set : (binomialGraph ω).interedges S T =
        (univ.filter fun i : Fin (edgeCount n) ↦ ω i = true).biUnion fiber := by
      ext ⟨x, y⟩
      simp only [mem_interedges_iff, mem_biUnion, mem_filter, mem_univ, true_and, P, fiber,
        mem_product]
      refine ⟨fun ⟨hx, hy, hadj⟩ ↦ ?_, fun ⟨i, hωi, ⟨⟨hx, hy⟩, hne⟩, hs⟩ ↦ ?_⟩
      · have hne : x ≠ y := (binomialGraph ω).ne_of_adj hadj
        exact ⟨edgeIdx hne, (binomialGraph_adj_of_ne ω hne).mp hadj, ⟨⟨hx, hy⟩, hne⟩,
          (edgeEquiv_edgeIdx hne).symm⟩
      · refine ⟨hx, hy, (binomialGraph_adj_of_ne ω hne).mpr ?_⟩
        have hi : edgeIdx hne = i :=
          (edgeEquiv n).injective (Subtype.ext ((edgeEquiv_edgeIdx hne).trans hs))
        rwa [hi]
    let Tω : Finset (Fin (edgeCount n)) := univ.filter fun i ↦ ω i = true
    have hdisj_sub : (Tω : Set (Fin (edgeCount n))).PairwiseDisjoint fiber :=
      hfiber_disj.subset (coe_subset.mpr (subset_univ Tω))
    rw [heq_set, card_biUnion hdisj_sub, Nat.cast_sum, sum_filter]
  have hdiag : #P + #(S ∩ T) = #S * #T := by
    have hpart : #P + #((S ×ˢ T).filter (fun p ↦ ¬ p.1 ≠ p.2)) = #(S ×ˢ T) :=
      card_filter_add_card_filter_not _
    have hst : #((S ×ˢ T).filter (fun p ↦ ¬ p.1 ≠ p.2)) = #(S ∩ T) :=
      card_bij (fun p _ ↦ p.1)
        (fun ⟨_, _⟩ hp ↦ by
          simp only [mem_filter, mem_product, Classical.not_not] at hp
          exact mem_inter.mpr ⟨hp.1.1, hp.2 ▸ hp.1.2⟩)
        (fun ⟨_, _⟩ hp₁ ⟨_, _⟩ hp₂ h ↦ by
          simp only [mem_filter, Classical.not_not] at hp₁ hp₂
          exact Prod.ext h (hp₁.2.symm.trans (h.trans hp₂.2)))
        (fun x hx ↦ ⟨(x, x), mem_filter.mpr ⟨mem_product.mpr (mem_inter.mp hx),
          Classical.not_not.mpr rfl⟩, rfl⟩)
    rw [hst, card_product] at hpart; exact hpart
  have hinter_le : #(S ∩ T) ≤ 2 * n :=
    (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin]; exact Nat.sub_le _ _)
  let u : ℝ := (1 / 2 : ℝ) * (n : ℝ) ^ (1.6 : ℝ)
  have hu : 0 < u := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_le_u : (n : ℝ) ≤ u := by
    have hr16 : (n : ℝ) ^ (1.6 : ℝ) = (n : ℝ) * (n : ℝ) ^ (0.6 : ℝ) := by
      rw [show (1.6 : ℝ) = (1 : ℝ) + (0.6 : ℝ) by norm_num, Real.rpow_add hn_pos, Real.rpow_one]
    dsimp only [u]; rw [hr16]; nlinarith
  have hsub : univ.filter (fun ω : Fin (edgeCount n) → Bool ↦
      (n : ℝ) ^ (1.6 : ℝ) <
        |(#((binomialGraph ω).interedges S T) : ℝ) - (#S : ℝ) * (#T : ℝ) / 2|) ⊆
      univ.filter (fun ω : Fin (edgeCount n) → Bool ↦
        u ≤ |(∑ i, if ω i then a i else 0) - (∑ i, a i) / 2|) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω ⊢
    rw [← hinter_eq ω, ha_sum]
    have hdr : (#P : ℝ) + (#(S ∩ T) : ℝ) = (#S : ℝ) * (#T : ℝ) := by exact_mod_cast hdiag
    have hinter_r : (#(S ∩ T) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hinter_le
    have hnn : (0 : ℝ) ≤ (#(S ∩ T) : ℝ) / 2 := div_nonneg (Nat.cast_nonneg _) zero_le_two
    set X : ℝ := (#((binomialGraph ω).interedges S T) : ℝ)
    have htri : |X - (#S : ℝ) * (#T : ℝ) / 2| ≤ |X - (#P : ℝ) / 2| + (n : ℝ) := by
      have heq : X - (#S : ℝ) * (#T : ℝ) / 2 = (X - (#P : ℝ) / 2) - (#(S ∩ T) : ℝ) / 2 := by
        linarith
      rw [heq]
      have habs := abs_sub (X - (#P : ℝ) / 2) ((#(S ∩ T) : ℝ) / 2)
      rw [abs_of_nonneg hnn] at habs; linarith
    dsimp only [u] at hn_le_u ⊢; linarith
  have hM : ∑ i : Fin (edgeCount n), a i ≤ 4 * (n : ℝ) ^ 2 := by
    rw [ha_sum]
    have hP_le : #P ≤ (2 * n) ^ 2 := by
      calc #P ≤ #(S ×ˢ T) := card_filter_le _ _
        _ = #S * #T := card_product S T
        _ ≤ (2 * n - 1) * (2 * n - 1) :=
            Nat.mul_le_mul ((card_le_univ S).trans (by simp)) ((card_le_univ T).trans (by simp))
        _ ≤ (2 * n) * (2 * n) := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
        _ = (2 * n) ^ 2 := (sq (2 * n)).symm
    have hR : (#P : ℝ) ≤ ((2 * n : ℕ) ^ 2 : ℕ) := by exact_mod_cast hP_le
    push_cast at hR; nlinarith
  have hprob := (sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦
    prodDistWeight_nonneg (fun _ ↦ bernoulliBoolWeight_nonneg (by norm_num) (by norm_num)) ω).trans
    (bernoulli_weighted_half_tail a (b := 2) (M := 4 * (n : ℝ) ^ 2) (u := u)
      (fun i ↦ Nat.cast_nonneg _) ha_le_two zero_lt_two hM hu)
  refine hprob.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hr16_le : (n : ℝ) ^ (1.6 : ℝ) ≤ (n : ℝ) ^ 2 := by
    calc (n : ℝ) ^ (1.6 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = (n : ℝ) ^ 2 := Real.rpow_ofNat (n : ℝ) 2
  have hu_sq : u ^ 2 = (1 / 4 : ℝ) * ((n : ℝ) ^ 2 * ((n : ℝ) * (n : ℝ) ^ (0.2 : ℝ))) := by
    dsimp only [u]
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1.6 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
    rw [show (1.6 : ℝ) * (2 : ℕ) = (2 : ℝ) + ((1 : ℝ) + (0.2 : ℝ)) by norm_num,
      Real.rpow_add hn_pos, Real.rpow_ofNat (n : ℝ) 2, Real.rpow_add hn_pos, Real.rpow_one]
    ring
  have hden_pos : 0 < 2 * 2 * (4 * (n : ℝ) ^ 2) + 2 * 2 * u := by positivity
  rw [div_le_iff₀ hden_pos, hu_sq]
  have hden_le : 2 * 2 * (4 * (n : ℝ) ^ 2) + 2 * 2 * u ≤ 18 * (n : ℝ) ^ 2 := by
    dsimp only [u]; linarith
  have hr_nn : 0 ≤ (n : ℝ) * (n : ℝ) ^ (0.2 : ℝ) := by positivity
  nlinarith

end BadEventBounds

/-! ### 5. Exponential Estimates and Existence of `IsPreFit` Seed Graphs -/

section Existence

private lemma pow_div_eleven_le_exp {x : ℝ} (hx : 0 ≤ x) :
    (x / 11) ^ 11 ≤ Real.exp x := by
  have h1 : x / 11 ≤ Real.exp (x / 11) := by linarith [Real.add_one_le_exp (x / 11)]
  calc (x / 11) ^ 11 ≤ (Real.exp (x / 11)) ^ 11 := pow_le_pow_left₀ (by positivity) h1 11
    _ = Real.exp (11 * (x / 11)) := (Real.exp_nat_mul (x / 11) 11).symm
    _ = Real.exp x := by ring_nf

private lemma two_pow_le_exp (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ zero_le_two h2 k
    _ = Real.exp ((k : ℝ) * 1) := by rw [← Real.exp_nat_mul, mul_one]
    _ = Real.exp (k : ℝ) := by rw [mul_one]

/-- For every sufficiently large `n`, there exists a simple graph `G` on `Fin (2 * n - 1)` with
decidable adjacency satisfying `IsPreFit n G`. -/
theorem exists_isPreFit :
    ∃ n_rand : ℕ, ∀ ⦃n : ℕ⦄, n_rand ≤ n →
      ∃ (G : SimpleGraph (Fin (2 * n - 1))) (_ : DecidableRel G.Adj), IsPreFit n G := by
  set K : ℕ := 25 * 396 ^ 11 with hK_def
  refine ⟨K ^ 5, fun {n} hn ↦ ?_⟩
  classical
  have hK_pos : 400 ≤ K := by
    have h2 : 396 ≤ 396 ^ 11 := le_self_pow₀ (by omega : 1 ≤ 396) (by omega : 11 ≠ 0)
    omega
  have hn3 : 3 ≤ n := by
    have : 400 ^ 5 ≤ K ^ 5 := Nat.pow_le_pow_left hK_pos 5
    omega
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hK_rpow : (K : ℝ) ≤ (n : ℝ) ^ (0.2 : ℝ) := by
    have hn_r : ((K : ℝ) ^ (5 : ℕ)) ≤ (n : ℝ) := by exact_mod_cast hn
    calc (K : ℝ) = (K : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = ((K : ℝ) ^ (5 : ℕ)) ^ (0.2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (n : ℝ) ^ (0.2 : ℝ) := Real.rpow_le_rpow (by positivity) hn_r (by norm_num)
  have hr2_ge_400 : (400 : ℝ) ≤ (n : ℝ) ^ (0.2 : ℝ) :=
    le_trans (by exact_mod_cast hK_pos) hK_rpow
  have hn6 : 2 ≤ (n : ℝ) ^ (0.6 : ℝ) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    calc (2 : ℝ) ≤ 400 := by norm_num
      _ ≤ (n : ℝ) ^ (0.2 : ℝ) := hr2_ge_400
      _ ≤ (n : ℝ) ^ (0.6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  let V := Fin (2 * n - 1)
  let ι := V ⊕ (V × V) ⊕ (Finset V × Finset V)
  let Bad : ι → (Fin (edgeCount n) → Bool) → Prop
    | Sum.inl v, ω => (n : ℝ) ^ (0.6 : ℝ) < |((binomialGraph ω).degree v : ℝ) - (n : ℝ)|
    | Sum.inr (Sum.inl p), ω =>
        p.1 ≠ p.2 ∧
        (n : ℝ) ^ (0.6 : ℝ) <
          |(#((binomialGraph ω).neighborFinset p.1 ∩
              (binomialGraph ω).neighborFinset p.2) : ℝ) - (n : ℝ) / 2|
    | Sum.inr (Sum.inr q), ω =>
        (n : ℝ) ^ (1.6 : ℝ) <
          |(#((binomialGraph ω).interedges q.1 q.2) : ℝ) - (#q.1 : ℝ) * (#q.2 : ℝ) / 2|
  let w : ∀ _ : Fin (edgeCount n), Bool → ℝ := fun _ ↦ bernoulliBoolWeight (1 / 2)
  have hexp36 : 25 * (n : ℝ) ^ 2 ≤ Real.exp ((1 / 36 : ℝ) * (n : ℝ) ^ (0.2 : ℝ)) := by
    refine le_trans ?_
      (pow_div_eleven_le_exp (x := (1 / 36 : ℝ) * (n : ℝ) ^ (0.2 : ℝ)) (by positivity))
    have hdiv : ((1 / 36 : ℝ) * (n : ℝ) ^ (0.2 : ℝ) / 11) ^ 11 =
        ((n : ℝ) ^ (0.2 : ℝ)) ^ 11 / (396 : ℝ) ^ 11 := by ring
    rw [hdiv, le_div_iff₀ (by positivity)]
    have hr11 : ((n : ℝ) ^ (0.2 : ℝ)) ^ 11 = (n : ℝ) ^ 2 * (n : ℝ) ^ (0.2 : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (0.2 : ℝ)) 11, ← Real.rpow_mul hn_pos.le,
        show (0.2 : ℝ) * (11 : ℕ) = (2 : ℝ) + (0.2 : ℝ) by norm_num,
        Real.rpow_add hn_pos, Real.rpow_ofNat (n : ℝ) 2]
    rw [hr11]
    have hK_eq : (K : ℝ) = 25 * (396 : ℝ) ^ 11 := by
      rw [hK_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    nlinarith
  have hexp36_inv : Real.exp (-(1 / 36 : ℝ) * (n : ℝ) ^ (0.2 : ℝ)) ≤
      1 / (25 * (n : ℝ) ^ 2) := by
    rw [show -(1 / 36 : ℝ) * (n : ℝ) ^ (0.2 : ℝ) = -((1 / 36 : ℝ) * (n : ℝ) ^ (0.2 : ℝ)) by ring,
      Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hexp36
  have hexp20_inv : Real.exp (-(1 / 20 : ℝ) * (n : ℝ) ^ (0.2 : ℝ)) ≤
      1 / (25 * (n : ℝ) ^ 2) := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hexp36_inv
    linarith [Real.rpow_nonneg hn_pos.le (0.2 : ℝ)]
  have hsumA : ∑ v : V, ∑ ω ∈ univ.filter (Bad (Sum.inl v)), prodDistWeight w ω < 1 / 3 := by
    calc ∑ v : V, ∑ ω ∈ univ.filter (Bad (Sum.inl v)), prodDistWeight w ω
        ≤ ∑ _v : V, 2 * Real.exp (-(1 / 20 : ℝ) * (n : ℝ) ^ (0.2 : ℝ)) :=
          sum_le_sum fun v _ ↦ bad_degree_prob_le hn2 hn6 v
      _ ≤ ∑ _v : V, 2 * (1 / (25 * (n : ℝ) ^ 2)) :=
          sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left hexp20_inv zero_le_two
      _ = (2 * n - 1 : ℕ) * (2 / (25 * (n : ℝ) ^ 2)) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ < 1 / 3 := by
          rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
          have hcast : ((2 * n - 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
            exact_mod_cast Nat.sub_le (2 * n) 1
          have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
          nlinarith
  have hsumB : ∑ p : V × V,
      ∑ ω ∈ univ.filter (Bad (Sum.inr (Sum.inl p))), prodDistWeight w ω < 1 / 3 := by
    have hpt : ∀ p : V × V,
        ∑ ω ∈ univ.filter (Bad (Sum.inr (Sum.inl p))), prodDistWeight w ω ≤
          2 * (1 / (25 * (n : ℝ) ^ 2)) := fun ⟨v, w₀⟩ ↦ by
      by_cases hvw : v = w₀
      · subst hvw
        rw [show univ.filter (Bad (Sum.inr (Sum.inl (v, v)))) = ∅ by ext ω; simp [Bad], sum_empty]
        positivity
      · rw [show univ.filter (Bad (Sum.inr (Sum.inl (v, w₀)))) =
            univ.filter (fun ω ↦ (n : ℝ) ^ (0.6 : ℝ) <
              |(#((binomialGraph ω).neighborFinset v ∩
                (binomialGraph ω).neighborFinset w₀) : ℝ) - (n : ℝ) / 2|) by ext ω; simp [Bad, hvw]]
        exact (bad_codegree_prob_le hn2 hn6 hvw).trans
          (mul_le_mul_of_nonneg_left hexp36_inv zero_le_two)
    calc ∑ p : V × V, ∑ ω ∈ univ.filter (Bad (Sum.inr (Sum.inl p))), prodDistWeight w ω
        ≤ ∑ _p : V × V, 2 * (1 / (25 * (n : ℝ) ^ 2)) := sum_le_sum fun p _ ↦ hpt p
      _ = ((2 * n - 1) * (2 * n - 1) : ℕ) * (2 / (25 * (n : ℝ) ^ 2)) := by
          rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; ring
      _ < 1 / 3 := by
          rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
          have h1 : ((2 * n - 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast Nat.sub_le (2 * n) 1
          have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
          have hnn : (0 : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          rw [Nat.cast_mul]; nlinarith
  have hsumC : ∑ q : Finset V × Finset V,
      ∑ ω ∈ univ.filter (Bad (Sum.inr (Sum.inr q))), prodDistWeight w ω < 1 / 3 := by
    have hexp72 : Real.exp (-(1 / 72 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (0.2 : ℝ))) ≤
        Real.exp (-5 * (n : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
    calc ∑ q : Finset V × Finset V,
          ∑ ω ∈ univ.filter (Bad (Sum.inr (Sum.inr q))), prodDistWeight w ω
        ≤ ∑ _q : Finset V × Finset V,
            2 * Real.exp (-(1 / 72 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (0.2 : ℝ))) :=
          sum_le_sum fun ⟨S, T⟩ _ ↦ bad_interedges_prob_le hn2 hn6 S T
      _ ≤ ∑ _q : Finset V × Finset V, 2 * Real.exp (-5 * (n : ℝ)) :=
          sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left hexp72 zero_le_two
      _ = (((2 ^ (2 * n - 1) * 2 ^ (2 * n - 1)) * 2 : ℕ) : ℝ) * Real.exp (-5 * (n : ℝ)) := by
          rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
            nsmul_eq_mul]; push_cast; ring
      _ ≤ (2 : ℝ) ^ (4 * n) * Real.exp (-5 * (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have hpow_le : (2 ^ (2 * n - 1) * 2 ^ (2 * n - 1)) * 2 ≤ 2 ^ (4 * n) := by
            rw [← pow_add, ← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
          have hpow_r : (((2 ^ (2 * n - 1) * 2 ^ (2 * n - 1)) * 2 : ℕ) : ℝ) ≤
              ((2 ^ (4 * n) : ℕ) : ℝ) := by exact_mod_cast hpow_le
          rwa [Nat.cast_pow, Nat.cast_ofNat] at hpow_r
      _ ≤ Real.exp ((4 * n : ℕ) : ℝ) * Real.exp (-5 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (two_pow_le_exp (4 * n)) (Real.exp_pos _).le
      _ = Real.exp (-(n : ℝ)) := by
          rw [← Real.exp_add, Nat.cast_mul, Nat.cast_ofNat]; congr 1; ring
      _ < 1 / 3 := by
          rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
          have hn_ge3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
          linarith [Real.add_one_le_exp (n : ℝ)]
  have htotal : ∑ j ∈ (univ : Finset ι),
      ∑ ω ∈ univ.filter (Bad j), prodDistWeight w ω < 1 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hsum_lt : (∑ a : V, ∑ ω ∈ univ.filter (Bad (Sum.inl a)), prodDistWeight w ω) +
        ((∑ p : V × V, ∑ ω ∈ univ.filter (Bad (Sum.inr (Sum.inl p))), prodDistWeight w ω) +
        (∑ q : Finset V × Finset V,
          ∑ ω ∈ univ.filter (Bad (Sum.inr (Sum.inr q))), prodDistWeight w ω)) < 1 := by
      calc _ < (1 / 3 : ℝ) + ((1 / 3 : ℝ) + (1 / 3 : ℝ)) :=
            add_lt_add hsumA (add_lt_add hsumB hsumC)
        _ = 1 := by norm_num
    refine lt_of_eq_of_lt (congrArg₂ (· + ·)
      (sum_congr rfl fun _ _ ↦ sum_congr (by ext ω; simp only [mem_filter]) fun _ _ ↦ rfl)
      (congrArg₂ (· + ·)
        (sum_congr rfl fun _ _ ↦ sum_congr (by ext ω; simp only [mem_filter]) fun _ _ ↦ rfl)
        (sum_congr rfl fun _ _ ↦
          sum_congr (by ext ω; simp only [mem_filter]) fun _ _ ↦ rfl))) hsum_lt
  obtain ⟨ω, hgood⟩ := exists_good_of_prodDist_sum_lt_one
    (w := w) (fun _ ↦ bernoulliBoolWeight_nonneg (by norm_num) (by norm_num))
    (fun _ ↦ sum_bernoulliBoolWeight _) (univ : Finset ι) Bad htotal
  refine ⟨binomialGraph ω, inferInstance, fun v ↦ ?_, fun v w₀ hvw ↦ ?_, fun S T ↦ ?_⟩
  · exact le_of_not_gt fun h ↦ hgood (Sum.inl v) (mem_univ _) h
  · exact le_of_not_gt fun h ↦ hgood (Sum.inr (Sum.inl (v, w₀))) (mem_univ _) ⟨hvw, h⟩
  · exact le_of_not_gt fun h ↦ hgood (Sum.inr (Sum.inr (S, T))) (mem_univ _) h

end Existence

end Papers.arxiv_2208_08350
