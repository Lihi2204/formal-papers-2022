module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simona Boyadzhiyska, Dennis Clemens,
   Pranshu Gupta, Jonathan Rollin, "Ramsey Equivalence for Asymmetric Pairs of Graphs",
   arXiv:2206.03898, https://arxiv.org/abs/2206.03898, DOI: https://doi.org/10.1137/23m1558239.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2206_03898.Defs

import PaperLib.Combinatorics.GraphFactor.Petersen
import PaperLib.Combinatorics.Ramsey.StarClique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Ramsey Equivalence for Pairs of Stars

This module formalizes Section 2 of Simona Boyadzhiyska, Dennis Clemens, Pranshu Gupta, and
Jonathan Rollin, *Ramsey equivalence for asymmetric pairs of graphs* (`arXiv:2206.03898`,
DOI `10.1137/23m1558239`, CC BY 4.0), establishing the complete characterization of Ramsey
equivalence for pairs of stars under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2206.03898».belck_odd_kfactor_obstruction`: Belck's odd-component obstruction
  to the existence of a `p`-factor for odd `p`.
- `Papers.«arxiv-2206.03898».exists_regular_has_kfactor_not_kfactor`: explicit construction of
  an `r`-regular finite graph having a `q`-factor and no `p`-factor.
- `Papers.«arxiv-2206.03898».isEdgeRamsey₂_star_iff_not_exists_isKFactor`: equivalence between
  being edge-Ramsey for `(K_{1,a}, K_{1,b})` and lacking an `(a - 1)`-factor for
  `(a + b - 2)`-regular graphs.
- `Papers.«arxiv-2206.03898».star_isEdgeRamsey₂_star_iff`: star-to-star Ramsey arrow criterion.
- `Papers.«arxiv-2206.03898».exists_isRegularOfDegree_embedding`: König's regular-embedding
  construction for finite graphs of bounded degree.
- `Papers.«arxiv-2206.03898».isEdgeRamsey₂_odd_stars_iff` and
  `Papers.«arxiv-2206.03898».odd_star_ramsey_equiv`: characterization and Ramsey equivalence
  for pairs of odd stars via Petersen's `2`-factor theorem.
- `Papers.«arxiv-2206.03898».thm_stars`: complete characterization of Ramsey equivalence for
  distinct pairs of stars.

## Source correspondence

- `paper.tex:186, 420`: `isEdgeRamsey₂_odd_stars_iff`, `odd_star_ramsey_equiv`.
- `paper.tex:193-195` (`\label{thm:Stars}`): `thm_stars`.
- `paper.tex:315, 424`: `isEdgeRamsey₂_star_iff_not_exists_isKFactor`.
- `paper.tex:321-327` (`\label{lem:regularFactors}`): `exists_regular_has_kfactor_not_kfactor`.
- `paper.tex:334-337` (`\label{thm:Tutte-pair}`): `belck_odd_kfactor_obstruction`.
- `paper.tex:414`: `star_isEdgeRamsey₂_star_iff`.

## Source note

In the proof of Lemma `lem:regularFactors` (`paper.tex:396-410`), the even-`r` boundary case
`r = 2q` yields `t = 1` where `U_1 ∪ U_2 = U_1` gives degree `r - 1` rather than `r` at `d_1`
and `u^i`. Here that boundary case is handled by taking an edgeless cutset `D` of size `2`
joined completely to `2q` copies of the odd-order gadget `H`, giving an exact `r`-regular graph
with a `q`-factor and `q_F(D) ≥ 2q > 2p = p |D|`.
-/

public section

namespace Papers.arxiv_2206_03898

open SimpleGraph

/-! ### 1. Belck's Odd-Component Obstruction -/

section BelckObstruction

/-- Belck's odd-component obstruction to odd regular factors: for an odd positive integer `p`
and a vertex subset `D` of a finite graph `G`, if the number of odd-order connected components
of `G - D` strictly exceeds `p * D.card`, then `G` has no `p`-factor. -/
theorem belck_odd_kfactor_obstruction {V : Type*} [Finite V]
    (G : SimpleGraph V) {p : ℕ} (hp_odd : Odd p) (D : Finset V)
    (hodd : p * D.card <
      {c : (G.induce (D : Set V)ᶜ).ConnectedComponent |
        Odd {v : ↥((D : Set V)ᶜ) |
          (G.induce (D : Set V)ᶜ).connectedComponentMk v = c}.ncard}.ncard) :
    ¬ ∃ H : SimpleGraph V, G.IsKFactor H p := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rintro ⟨H, hH⟩
  let G' := G.induce (D : Set V)ᶜ
  let compVerts (c : G'.ConnectedComponent) : Finset V :=
    Finset.univ.filter fun v : V ↦
      ∃ hv : v ∈ (D : Set V)ᶜ, G'.connectedComponentMk ⟨v, hv⟩ = c
  let oddComps : Finset G'.ConnectedComponent :=
    (Finset.univ : Finset G'.ConnectedComponent).filter fun c ↦ Odd (compVerts c).card
  have hcomp_card : ∀ c : G'.ConnectedComponent,
      (compVerts c).card = {v : ↥((D : Set V)ᶜ) | G'.connectedComponentMk v = c}.ncard := by
    intro c
    rw [Set.ncard_eq_toFinset_card']
    refine Finset.card_bij (fun v hv ↦
      (⟨v, ((Finset.mem_filter.mp hv).2).choose⟩ : ↥((D : Set V)ᶜ))) ?_ ?_ ?_
    · intro v hv
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
      exact ((Finset.mem_filter.mp hv).2).choose_spec
    · intro _ _ _ _ heq
      exact congrArg Subtype.val heq
    · intro ⟨v, hv⟩ hmem
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hmem
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨hv, hmem⟩⟩, rfl⟩
  have hodd_eq : oddComps.card =
      {c : G'.ConnectedComponent |
        Odd {v : ↥((D : Set V)ᶜ) | G'.connectedComponentMk v = c}.ncard}.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1; ext c
    simp only [oddComps, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
      Set.mem_ofPred_eq, hcomp_card]
  have hcross_pos : ∀ c ∈ oddComps,
      1 ≤ ∑ v ∈ compVerts c, (H.neighborFinset v ∩ D).card := by
    intro c hc
    have hodd_c : Odd (compVerts c).card := (Finset.mem_filter.mp hc).2
    have hsum_deg : ∑ v ∈ compVerts c, H.degree v = p * (compVerts c).card := by
      calc ∑ v ∈ compVerts c, H.degree v
          = ∑ _v ∈ compVerts c, p := Finset.sum_congr rfl fun v _ ↦ hH.degree_eq v
        _ = p * (compVerts c).card := by simp [Nat.mul_comm]
    have hsplit : ∀ v ∈ compVerts c,
        H.degree v = (H.neighborFinset v ∩ compVerts c).card +
          (H.neighborFinset v ∩ D).card := by
      intro v hv
      obtain ⟨hvD, hvc⟩ := (Finset.mem_filter.mp hv).2
      rw [← card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint]
      · congr 1; ext w
        simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset]
        refine ⟨fun hvw ↦ ?_, fun h ↦ h.elim And.left And.left⟩
        by_cases hwD : w ∈ D
        · exact Or.inr ⟨hvw, hwD⟩
        · refine Or.inl ⟨hvw, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ⟨hwD, ?_⟩⟩⟩
          exact (ConnectedComponent.eq.mpr
            (show G'.Adj ⟨v, hvD⟩ ⟨w, hwD⟩ from hH.le hvw).symm.reachable).trans hvc
      · rw [Finset.disjoint_left]
        intro w hw1 hw2
        exact ((Finset.mem_filter.mp (Finset.mem_inter.mp hw1).2).2).choose
          (Finset.mem_inter.mp hw2).2
    have heven_int : Even (∑ v ∈ compVerts c, (H.neighborFinset v ∩ compVerts c).card) := by
      let Hc := H.induce (compVerts c : Set V)
      have hdeg_eq : ∑ u : ↥(compVerts c : Set V), Hc.degree u =
          ∑ v ∈ compVerts c, (H.neighborFinset v ∩ compVerts c).card := by
        rw [← Finset.sum_attach (compVerts c)]
        refine Finset.sum_bij (fun u _ ↦ ⟨u.1, u.2⟩) (fun _ _ ↦ Finset.mem_attach _ _)
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg Subtype.val h))
          (fun u _ ↦ ⟨⟨u.1, u.2⟩, Finset.mem_univ _, rfl⟩) fun u _ ↦ ?_
        rw [← card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun w _ ↦ w.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
        · intro w hw
          rw [mem_neighborFinset] at hw
          exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr hw, w.2⟩
        · intro w hw
          obtain ⟨hadj, hwC⟩ := Finset.mem_inter.mp hw
          exact ⟨⟨w, hwC⟩,
            (Hc.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hadj), rfl⟩
      rw [← hdeg_eq, Hc.sum_degrees_eq_twice_card_edges]
      exact even_two_mul _
    have hodd_tot : Odd ((∑ v ∈ compVerts c, (H.neighborFinset v ∩ compVerts c).card) +
        (∑ v ∈ compVerts c, (H.neighborFinset v ∩ D).card)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_congr rfl hsplit, hsum_deg]
      exact hp_odd.mul hodd_c
    by_contra hzero
    have h0 : ∑ v ∈ compVerts c, (H.neighborFinset v ∩ D).card = 0 := by omega
    rw [h0, add_zero] at hodd_tot
    exact Nat.not_even_iff_odd.mpr hodd_tot heven_int
  have hdisj : Set.PairwiseDisjoint (oddComps : Set G'.ConnectedComponent) compVerts := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨_, hc₁⟩ := (Finset.mem_filter.mp hv₁).2
    obtain ⟨_, hc₂⟩ := (Finset.mem_filter.mp hv₂).2
    exact hne (hc₁.symm.trans hc₂)
  have hbound : oddComps.card ≤ p * D.card := by
    calc oddComps.card
        = ∑ _c ∈ oddComps, 1 := by simp
      _ ≤ ∑ c ∈ oddComps, ∑ v ∈ compVerts c, (H.neighborFinset v ∩ D).card :=
          Finset.sum_le_sum hcross_pos
      _ = ∑ v ∈ oddComps.biUnion compVerts, (H.neighborFinset v ∩ D).card :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ v : V, (H.neighborFinset v ∩ D).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = ∑ v : V, ∑ d ∈ D, if H.Adj v d then 1 else 0 :=
          Finset.sum_congr rfl fun v _ ↦ by
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1; ext d; simp [Finset.mem_inter, mem_neighborFinset, and_comm]
      _ = ∑ d ∈ D, ∑ v : V, if H.Adj d v then 1 else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun v _ ↦ by simp [H.adj_comm]
      _ = ∑ d ∈ D, H.degree d :=
          Finset.sum_congr rfl fun d _ ↦ by
            rw [Finset.sum_boole, Nat.cast_id, ← card_neighborFinset_eq_degree]
            congr 1; ext v; simp [mem_neighborFinset]
      _ = ∑ _d ∈ D, p := Finset.sum_congr rfl fun d _ ↦ hH.degree_eq d
      _ = p * D.card := by simp [Nat.mul_comm]
  rw [← hodd_eq] at hodd
  omega

end BelckObstruction

/-! ### 2. Regular Graphs with a `q`-Factor and No `p`-Factor -/

section RegularFactors

/-- Vertex set of the base regular graph `G` in Step 1 of the regular-factor construction. -/
private abbrev BaseV (q r : ℕ) : Type := Fin (r - q + 1) × Fin (2 * r) × Fin (q + 1)

private def baseGraph (q r : ℕ) : SimpleGraph (BaseV q r) where
  Adj v w := v.2.1 = w.2.1 ∧ ((v.1 = w.1 ∧ v.2.2 ≠ w.2.2) ∨ (v.1 ≠ w.1 ∧ v.2.2 = w.2.2))
  symm := ⟨fun {_ _} h ↦ ⟨h.1.symm, h.2.elim (fun h1 ↦ Or.inl ⟨h1.1.symm, h1.2.symm⟩)
    (fun h2 ↦ Or.inr ⟨h2.1.symm, h2.2.symm⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.2.elim (fun h1 ↦ h1.2 rfl) (fun h2 ↦ h2.1 rfl)⟩

private instance instDecidableRelBaseGraph (q r : ℕ) : DecidableRel (baseGraph q r).Adj := by
  intro v w; unfold baseGraph; infer_instance

private def baseQFactor (q r : ℕ) : SimpleGraph (BaseV q r) where
  Adj v w := v.2.1 = w.2.1 ∧ v.1 = w.1 ∧ v.2.2 ≠ w.2.2
  symm := ⟨fun {_ _} h ↦ ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2.2 rfl⟩

private instance instDecidableRelBaseQFactor (q r : ℕ) : DecidableRel (baseQFactor q r).Adj := by
  intro v w; unfold baseQFactor; infer_instance

private lemma baseQFactor_le_baseGraph (q r : ℕ) : baseQFactor q r ≤ baseGraph q r :=
  fun _ _ h ↦ ⟨h.1, Or.inl h.2⟩

private lemma baseQFactor_degree (q r : ℕ) (v : BaseV q r) :
    (baseQFactor q r).degree v = q := by
  rw [← card_neighborFinset_eq_degree]
  trans ((Finset.univ : Finset (Fin (q + 1))).erase v.2.2).card
  · refine Finset.card_bij (fun w _ ↦ w.2.2) ?_ ?_ ?_
    · intro w hw; rw [mem_neighborFinset] at hw
      exact Finset.mem_erase.mpr ⟨hw.2.2.symm, Finset.mem_univ _⟩
    · intro w₁ hw₁ w₂ hw₂ heq; rw [mem_neighborFinset] at hw₁ hw₂
      exact Prod.ext (hw₁.2.1.symm.trans hw₂.2.1) (Prod.ext (hw₁.1.symm.trans hw₂.1) heq)
    · intro k hk
      exact ⟨(v.1, v.2.1, k),
        (mem_neighborFinset _ _ _).mpr ⟨rfl, rfl, (Finset.mem_erase.mp hk).1.symm⟩, rfl⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega

private lemma baseGraph_degree {q r : ℕ} (hqr : q ≤ r) (v : BaseV q r) :
    (baseGraph q r).degree v = r := by
  rw [← card_neighborFinset_eq_degree]
  let S₁ : Finset (BaseV q r) := (baseQFactor q r).neighborFinset v
  let S₂ : Finset (BaseV q r) :=
    ((Finset.univ : Finset (Fin (r - q + 1))).erase v.1).image fun i ↦ (i, v.2.1, v.2.2)
  have hunion : (baseGraph q r).neighborFinset v = S₁ ∪ S₂ := by
    ext w
    simp only [S₁, S₂, mem_neighborFinset, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨hj, ⟨hi, hk⟩ | ⟨hi, hk⟩⟩
      · exact Or.inl ⟨hj, hi, hk⟩
      · exact Or.inr ⟨w.1, hi.symm, Prod.ext rfl (Prod.ext hj hk)⟩
    · rintro (⟨hj, hi, hk⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨hj, Or.inl ⟨hi, hk⟩⟩
      · exact ⟨rfl, Or.inr ⟨hi.symm, rfl⟩⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rw [mem_neighborFinset] at hw₁
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hw₂
    exact (Finset.mem_erase.mp hi).1 (hw₁.2.1.trans (congrArg Prod.fst heq.symm)).symm
  have hS₁ : S₁.card = q := by rw [card_neighborFinset_eq_degree, baseQFactor_degree]
  have hS₂ : S₂.card = r - q := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, hS₁, hS₂]
  omega

private def inMq (q r : ℕ) (v : BaseV q r) : Prop :=
  v.1.val = 0 ∧ v.2.1.val = 0 ∧ v.2.2.val < 2 * ((q - 1) / 2)

private def inMext (q r : ℕ) (v : BaseV q r) : Prop :=
  (v.1.val = 0 ∨ v.1.val = 1) ∧ 1 ≤ v.2.1.val ∧
    v.2.1.val ≤ (r - 1) / 2 - (q - 1) / 2 ∧ v.2.2.val = 0

private def inM (q r : ℕ) (v : BaseV q r) : Prop := inMq q r v ∨ inMext q r v

private def isMEdge (q r : ℕ) (v w : BaseV q r) : Prop :=
  (inMq q r v ∧ inMq q r w ∧ v.2.2.val / 2 = w.2.2.val / 2 ∧ v.2.2.val ≠ w.2.2.val) ∨
  (inMext q r v ∧ inMext q r w ∧ v.2.1 = w.2.1 ∧ v.1 ≠ w.1)

private instance instDecidablePredInMq (q r : ℕ) : DecidablePred (inMq q r) := by
  intro v; unfold inMq; infer_instance

private instance instDecidablePredInMext (q r : ℕ) : DecidablePred (inMext q r) := by
  intro v; unfold inMext; infer_instance

private instance instDecidablePredInM (q r : ℕ) : DecidablePred (inM q r) := by
  intro v; unfold inM; infer_instance

private instance instDecidableRelIsMEdge (q r : ℕ) : DecidableRel (isMEdge q r) := by
  intro v w; unfold isMEdge; infer_instance

private lemma isMEdge_symm {q r : ℕ} {v w : BaseV q r} (h : isMEdge q r v w) :
    isMEdge q r w v :=
  h.elim (fun h1 ↦ Or.inl ⟨h1.2.1, h1.1, h1.2.2.1.symm, h1.2.2.2.symm⟩)
    (fun h2 ↦ Or.inr ⟨h2.2.1, h2.1, h2.2.2.1.symm, h2.2.2.2.symm⟩)

private lemma isMEdge_unique {q r : ℕ} {v w₁ w₂ : BaseV q r}
    (h₁ : isMEdge q r v w₁) (h₂ : isMEdge q r v w₂) : w₁ = w₂ := by
  rcases h₁ with ⟨hv, hw₁, hd₁, hne₁⟩ | ⟨hv, hw₁, hj₁, hi₁⟩
  · rcases h₂ with ⟨_, hw₂, hd₂, hne₂⟩ | ⟨hv', _, _, _⟩
    · refine Prod.ext (Fin.ext (hw₁.1.trans hw₂.1.symm))
        (Prod.ext (Fin.ext (hw₁.2.1.trans hw₂.2.1.symm)) (Fin.ext (by omega)))
    · have := hv.2.1; have := hv'.2.1; omega
  · rcases h₂ with ⟨hv', _, _, _⟩ | ⟨_, hw₂, hj₂, hi₂⟩
    · have := hv'.2.1; have := hv.2.1; omega
    · refine Prod.ext (Fin.ext ?_)
        (Prod.ext (hj₁.symm.trans hj₂) (Fin.ext (hw₁.2.2.2.trans hw₂.2.2.2.symm)))
      have := hv.1; have := hw₁.1; have := hw₂.1
      have : v.1.val ≠ w₁.1.val := fun h ↦ hi₁ (Fin.ext h)
      have : v.1.val ≠ w₂.1.val := fun h ↦ hi₂ (Fin.ext h)
      omega

private lemma exists_isMEdge_of_inMq {q r : ℕ} {v : BaseV q r} (hv : inMq q r v) :
    ∃ w : BaseV q r, (baseQFactor q r).Adj v w ∧ isMEdge q r v w := by
  let k' : ℕ := if v.2.2.val % 2 = 0 then v.2.2.val + 1 else v.2.2.val - 1
  have hk'_lt : k' < 2 * ((q - 1) / 2) := by have := hv.2.2; dsimp [k']; split_ifs <;> omega
  let w : BaseV q r := (v.1, v.2.1, ⟨k', by omega⟩)
  refine ⟨w, ⟨rfl, rfl, fun h ↦ ?_⟩, Or.inl ⟨hv, ⟨hv.1, hv.2.1, hk'_lt⟩, ?_, ?_⟩⟩
  · have := congrArg Fin.val h; dsimp [w, k'] at this; split_ifs at this <;> omega
  · dsimp [w, k']; split_ifs <;> omega
  · dsimp [w, k']; split_ifs <;> omega

private lemma exists_isMEdge_of_inMext {q r : ℕ} {v : BaseV q r} (hv : inMext q r v) :
    ∃ w : BaseV q r, (baseGraph q r).Adj v w ∧ isMEdge q r v w := by
  have hdiv : (q - 1) / 2 < (r - 1) / 2 := by
    have := hv.2.1; have := hv.2.2.1; omega
  have hqr : 1 < r - q + 1 := by omega
  let i' : Fin (r - q + 1) := if v.1.val = 0 then ⟨1, hqr⟩ else ⟨0, by omega⟩
  have hne : v.1 ≠ i' := by
    intro h
    have hv' := congrArg Fin.val h
    dsimp [i'] at hv'
    split_ifs at hv' with h0 <;> simp [h0] at hv'
  have hw_ext : inMext q r (i', v.2.1, v.2.2) :=
    ⟨by dsimp [i']; split_ifs <;> simp, hv.2.1, hv.2.2.1, hv.2.2.2⟩
  exact ⟨(i', v.2.1, v.2.2), ⟨rfl, Or.inr ⟨hne, rfl⟩⟩, Or.inr ⟨hv, hw_ext, rfl, hne⟩⟩

private def gadgetH (q r : ℕ) : SimpleGraph (Option (BaseV q r)) where
  Adj x y := match x, y with
    | none, none => False
    | none, some v => inM q r v
    | some v, none => inM q r v
    | some v, some w => (baseGraph q r).Adj v w ∧ ¬ isMEdge q r v w
  symm := ⟨fun {x y} h ↦ by
    cases x <;> cases y
    exacts [h, h, h, ⟨h.1.symm, fun hm ↦ h.2 (isMEdge_symm hm)⟩]⟩
  loopless := ⟨fun x h ↦ by
    cases x
    · exact h
    · exact (baseGraph q r).loopless.irrefl _ h.1⟩

private instance instDecidableRelGadgetH (q r : ℕ) : DecidableRel (gadgetH q r).Adj := by
  intro x y; cases x <;> cases y <;> unfold gadgetH <;> infer_instance

private def gadgetHq (q r : ℕ) : SimpleGraph (Option (BaseV q r)) where
  Adj x y := match x, y with
    | none, none => False
    | none, some v => inMq q r v
    | some v, none => inMq q r v
    | some v, some w => (baseQFactor q r).Adj v w ∧ ¬ isMEdge q r v w
  symm := ⟨fun {x y} h ↦ by
    cases x <;> cases y
    exacts [h, h, h, ⟨h.1.symm, fun hm ↦ h.2 (isMEdge_symm hm)⟩]⟩
  loopless := ⟨fun x h ↦ by
    cases x
    · exact h
    · exact (baseQFactor q r).loopless.irrefl _ h.1⟩

private instance instDecidableRelGadgetHq (q r : ℕ) : DecidableRel (gadgetHq q r).Adj := by
  intro x y; cases x <;> cases y <;> unfold gadgetHq <;> infer_instance

private lemma gadgetHq_le_gadgetH (q r : ℕ) : gadgetHq q r ≤ gadgetH q r := by
  intro x y h
  cases x <;> cases y
  exacts [h, Or.inl h, Or.inl h, ⟨baseQFactor_le_baseGraph q r h.1, h.2⟩]

private lemma card_inMq {q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r) :
    (Finset.univ.filter (inMq q r)).card = 2 * ((q - 1) / 2) := by
  rw [← Fintype.card_fin (2 * ((q - 1) / 2)), ← Finset.card_univ]
  refine Finset.card_bij (fun v hv ↦ ⟨v.2.2.val, (Finset.mem_filter.mp hv).2.2.2⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro v₁ hv₁ v₂ hv₂ heq
    have h1 := (Finset.mem_filter.mp hv₁).2
    have h2 := (Finset.mem_filter.mp hv₂).2
    have hk : v₁.2.2.val = v₂.2.2.val := Fin.mk.inj heq
    exact Prod.ext (Fin.ext (h1.1.trans h2.1.symm))
      (Prod.ext (Fin.ext (h1.2.1.trans h2.2.1.symm)) (Fin.ext hk))
  · intro k _
    refine ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨k.val, by have := k.isLt; omega⟩), ?_, Fin.ext rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, rfl, k.isLt⟩⟩

private lemma card_inMext {q r : ℕ} (hq : 1 ≤ q) (hqr : q ≤ r) :
    (Finset.univ.filter (inMext q r)).card = 2 * ((r - 1) / 2 - (q - 1) / 2) := by
  set s := (r - 1) / 2 - (q - 1) / 2
  by_cases hs : s = 0
  · rw [hs, mul_zero, Finset.card_eq_zero]
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hv; have := hv.2.1; have := hv.2.2.1; omega
  · have hdiv : (q - 1) / 2 < (r - 1) / 2 := by omega
    have hqlt : 1 < r - q + 1 := by omega
    have hcard : (Finset.univ : Finset (Fin 2 × Fin s)).card = 2 * s := by
      simp [Fintype.card_prod]
    rw [← hcard]
    refine Finset.card_bij
      (fun v hv ↦
        (⟨v.1.val, by have := (Finset.mem_filter.mp hv).2.1; omega⟩,
         ⟨v.2.1.val - 1, by
           have := (Finset.mem_filter.mp hv).2.2.1
           have := (Finset.mem_filter.mp hv).2.2.2.1; omega⟩))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro v₁ hv₁ v₂ hv₂ heq
      have h1 := (Finset.mem_filter.mp hv₁).2
      have h2 := (Finset.mem_filter.mp hv₂).2
      have hi : v₁.1.val = v₂.1.val := congrArg (fun p ↦ p.1.val) heq
      have hj : v₁.2.1.val - 1 = v₂.2.1.val - 1 := congrArg (fun p ↦ p.2.val) heq
      exact Prod.ext (Fin.ext hi) (Prod.ext (Fin.ext (by have := h1.2.1; have := h2.2.1; omega))
        (Fin.ext (h1.2.2.2.trans h2.2.2.2.symm)))
    · intro ⟨a, b⟩ _
      have ha2 : a.val < 2 := a.isLt
      have hbs : b.val < s := b.isLt
      refine ⟨(⟨a.val, by omega⟩, ⟨b.val + 1, by omega⟩, ⟨0, by omega⟩), ?_,
        Prod.ext (Fin.ext rfl) (Fin.ext (by simp))⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨by dsimp; omega, by simp, by simp; omega, rfl⟩⟩

private lemma gadgetH_degree_none {q r : ℕ} (hq : 1 ≤ q) (hqr : q ≤ r) :
    (gadgetH q r).degree none = 2 * ((r - 1) / 2) := by
  rw [← card_neighborFinset_eq_degree]
  have hnb : (gadgetH q r).neighborFinset none =
      (Finset.univ.filter (inM q r)).image Option.some := by
    ext x; rw [mem_neighborFinset]
    cases x <;> simp [gadgetH]
  rw [hnb, Finset.card_image_of_injective _ (Option.some_injective _)]
  have hunion : Finset.univ.filter (inM q r) =
      Finset.univ.filter (inMq q r) ∪ Finset.univ.filter (inMext q r) := by
    ext v; simp [inM]
  have hdisj : Disjoint (Finset.univ.filter (inMq q r)) (Finset.univ.filter (inMext q r)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have := (Finset.mem_filter.mp hv1).2.2.1; have := (Finset.mem_filter.mp hv2).2.2.1; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_inMq hq (by omega), card_inMext hq hqr]
  have : (q - 1) / 2 ≤ (r - 1) / 2 := Nat.div_le_div_right (by omega)
  omega

private lemma gadgetHq_degree_none {q r : ℕ} (hq_odd : Odd q) (hr : 1 ≤ r) :
    (gadgetHq q r).degree none = q - 1 := by
  rw [← card_neighborFinset_eq_degree]
  have hnb : (gadgetHq q r).neighborFinset none =
      (Finset.univ.filter (inMq q r)).image Option.some := by
    ext x; rw [mem_neighborFinset]
    cases x <;> simp [gadgetHq]
  rw [hnb, Finset.card_image_of_injective _ (Option.some_injective _),
    card_inMq (by obtain ⟨k, rfl⟩ := hq_odd; omega) hr]
  obtain ⟨k, rfl⟩ := hq_odd; omega

private lemma gadgetH_degree_some {q r : ℕ} (hqr : q ≤ r) (v : BaseV q r) :
    (gadgetH q r).degree (some v) = r := by
  rw [← card_neighborFinset_eq_degree]
  by_cases hv : inM q r v
  · obtain ⟨w, hvw_adj, hvw_m⟩ :
        ∃ w : BaseV q r, (baseGraph q r).Adj v w ∧ isMEdge q r v w :=
      hv.elim (fun hq ↦ let ⟨w, ha, hm⟩ := exists_isMEdge_of_inMq hq;
        ⟨w, baseQFactor_le_baseGraph q r ha, hm⟩) exists_isMEdge_of_inMext
    have hnb : (gadgetH q r).neighborFinset (some v) =
        insert none (((baseGraph q r).neighborFinset v).erase w |>.image Option.some) := by
      ext x; rw [mem_neighborFinset]
      cases x with
      | none => simp [gadgetH, hv]
      | some u =>
        simp only [gadgetH, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image,
          Finset.mem_erase, mem_neighborFinset, Option.some.injEq, exists_eq_right]
        exact ⟨fun ⟨ha, hnm⟩ ↦ ⟨fun h ↦ hnm (h ▸ hvw_m), ha⟩,
          fun ⟨hne, ha⟩ ↦ ⟨ha, fun hm ↦ hne (isMEdge_unique hm hvw_m)⟩⟩
    rw [hnb, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Option.some_injective _),
      Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hvw_adj),
      card_neighborFinset_eq_degree, baseGraph_degree hqr]
    have hpos : 0 < r := by
      rw [← baseGraph_degree hqr v, ← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hvw_adj⟩
    omega
  · have hnb : (gadgetH q r).neighborFinset (some v) =
        ((baseGraph q r).neighborFinset v).image Option.some := by
      ext x; rw [mem_neighborFinset]
      cases x with
      | none => simp [gadgetH, hv]
      | some u =>
        simp only [gadgetH, Finset.mem_image, mem_neighborFinset, Option.some.injEq,
          exists_eq_right]
        exact ⟨And.left, fun ha ↦ ⟨ha, fun hm ↦ hv (hm.elim (fun h ↦ Or.inl h.1)
          (fun h ↦ Or.inr h.1))⟩⟩
    rw [hnb, Finset.card_image_of_injective _ (Option.some_injective _),
      card_neighborFinset_eq_degree, baseGraph_degree hqr]

private lemma gadgetHq_degree_some (q r : ℕ) (v : BaseV q r) :
    (gadgetHq q r).degree (some v) = q := by
  rw [← card_neighborFinset_eq_degree]
  by_cases hv : inMq q r v
  · obtain ⟨w, hvw_adj, hvw_m⟩ := exists_isMEdge_of_inMq hv
    have hnb : (gadgetHq q r).neighborFinset (some v) =
        insert none (((baseQFactor q r).neighborFinset v).erase w |>.image Option.some) := by
      ext x; rw [mem_neighborFinset]
      cases x with
      | none => simp [gadgetHq, hv]
      | some u =>
        simp only [gadgetHq, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image,
          Finset.mem_erase, mem_neighborFinset, Option.some.injEq, exists_eq_right]
        exact ⟨fun ⟨ha, hnm⟩ ↦ ⟨fun h ↦ hnm (h ▸ hvw_m), ha⟩,
          fun ⟨hne, ha⟩ ↦ ⟨ha, fun hm ↦ hne (isMEdge_unique hm hvw_m)⟩⟩
    rw [hnb, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Option.some_injective _),
      Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hvw_adj),
      card_neighborFinset_eq_degree, baseQFactor_degree]
    have hpos : 0 < q := by
      rw [← baseQFactor_degree q r v, ← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hvw_adj⟩
    omega
  · have hnb : (gadgetHq q r).neighborFinset (some v) =
        ((baseQFactor q r).neighborFinset v).image Option.some := by
      ext x; rw [mem_neighborFinset]
      cases x with
      | none => simp [gadgetHq, hv]
      | some u =>
        simp only [gadgetHq, Finset.mem_image, mem_neighborFinset, Option.some.injEq,
          exists_eq_right]
        exact ⟨And.left, fun ha ↦ ⟨ha, fun hm ↦ hm.elim (fun h ↦ hv h.1) (fun h ↦ h.2.2.2 ha.2.1)⟩⟩
    rw [hnb, Finset.card_image_of_injective _ (Option.some_injective _),
      card_neighborFinset_eq_degree, baseQFactor_degree]

/-- Unified Step-3 assembly: a cutset `D` on `Fin t` joined via `adjD` to `t * q` disjoint
copies of an odd-order gadget `H` at its distinguished vertex `u`. -/
private def assembledGraph {VH : Type} (H : SimpleGraph VH) (u : VH)
    (t q : ℕ) (cliqueD : Bool) (adjD : Fin t → Fin t → Prop) :
    SimpleGraph (Fin t ⊕ (Fin t × Fin q × VH)) where
  Adj x y := match x, y with
    | .inl j₁, .inl j₂ => cliqueD = true ∧ j₁ ≠ j₂
    | .inl j, .inr (j', _, v) => adjD j j' ∧ v = u
    | .inr (j', _, v), .inl j => adjD j j' ∧ v = u
    | .inr (j₁, c₁, v₁), .inr (j₂, c₂, v₂) => j₁ = j₂ ∧ c₁ = c₂ ∧ H.Adj v₁ v₂
  symm := ⟨fun {x y} h ↦ by
    rcases x with j₁ | ⟨j₁, c₁, v₁⟩ <;> rcases y with j₂ | ⟨j₂, c₂, v₂⟩
    exacts [⟨h.1, h.2.symm⟩, h, h, ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩]⟩
  loopless := ⟨fun x h ↦ by
    rcases x with j | ⟨j, c, v⟩
    · exact h.2 rfl
    · exact H.loopless.irrefl v h.2.2⟩

private instance instDecidableRelAssembledGraph {VH : Type} [DecidableEq VH]
    (H : SimpleGraph VH) [DecidableRel H.Adj] (u : VH)
    (t q : ℕ) (cliqueD : Bool) (adjD : Fin t → Fin t → Prop) [DecidableRel adjD] :
    DecidableRel (assembledGraph H u t q cliqueD adjD).Adj := by
  intro x y
  rcases x with _ | ⟨_, _, _⟩ <;> rcases y with _ | ⟨_, _, _⟩ <;>
    unfold assembledGraph <;> infer_instance

private lemma exists_odd_component_of_odd_card {W : Type*} [Fintype W] (G : SimpleGraph W)
    (hodd : Odd (Fintype.card W)) :
    ∃ c : G.ConnectedComponent,
      Odd {w : W | G.connectedComponentMk w = c}.ncard := by
  classical
  by_contra hall
  push Not at hall
  have heven : ∀ c : G.ConnectedComponent,
      Even (Finset.univ.filter fun w : W ↦ G.connectedComponentMk w = c).card := by
    intro c
    have hnot := hall c
    rw [Set.ncard_eq_toFinset_card'] at hnot
    have heq : {w : W | G.connectedComponentMk w = c}.toFinset =
        Finset.univ.filter fun w : W ↦ G.connectedComponentMk w = c := by ext w; simp
    rw [heq] at hnot
    exact hnot
  have hpart : Fintype.card W =
      ∑ c : G.ConnectedComponent,
        (Finset.univ.filter fun w : W ↦ G.connectedComponentMk w = c).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := G.connectedComponentMk) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  exact Nat.not_even_iff_odd.mpr hodd (hpart ▸ Finset.even_sum _ fun c _ ↦ heven c)

private lemma assembledGraph_degree_inl {VH : Type} [Fintype VH] [DecidableEq VH]
    (H : SimpleGraph VH) [DecidableRel H.Adj] (u : VH)
    (t q : ℕ) (cl : Bool) (adj' : Fin t → Fin t → Prop) [DecidableRel adj'] (j : Fin t) :
    (assembledGraph H u t q cl adj').degree (.inl j) =
      (if cl = true then t - 1 else 0) + (Finset.univ.filter (adj' j)).card * q := by
  rw [← card_neighborFinset_eq_degree]
  let S₁ : Finset (Fin t ⊕ (Fin t × Fin q × VH)) :=
    if cl = true then ((Finset.univ : Finset (Fin t)).erase j).image Sum.inl else ∅
  let S₂ : Finset (Fin t ⊕ (Fin t × Fin q × VH)) :=
    ((Finset.univ.filter (adj' j)) ×ˢ (Finset.univ : Finset (Fin q))).image
      fun p ↦ Sum.inr (p.1, p.2, u)
  have hunion : (assembledGraph H u t q cl adj').neighborFinset (.inl j) = S₁ ∪ S₂ := by
    ext y; rw [mem_neighborFinset]
    rcases y with j₂ | ⟨j₂, c₂, v₂⟩
    · simp only [assembledGraph, S₁, S₂, Finset.mem_union, Finset.mem_image, reduceCtorEq,
        and_false, exists_false, or_false]
      split_ifs with hcl <;> simp [hcl, ne_comm]
    · have hnot : Sum.inr (j₂, c₂, v₂) ∉ S₁ := by dsimp [S₁]; split_ifs <;> simp
      simp only [assembledGraph, S₂, Finset.mem_union, hnot, false_or, Finset.mem_image,
        Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
        Sum.inr.injEq, Prod.mk.injEq]
      exact ⟨fun ⟨ha, hv⟩ ↦ ⟨(j₂, c₂), ha, rfl, rfl, hv.symm⟩,
        fun ⟨⟨_, _⟩, ha, h1, _, h3⟩ ↦ ⟨h1 ▸ ha, h3.symm⟩⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hy2
    dsimp [S₁] at hy1; split_ifs at hy1 <;> simp at hy1
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hS₁ : S₁.card = if cl = true then t - 1 else 0 := by
    dsimp [S₁]; split_ifs
    · rw [Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    · rfl
  have hS₂ : S₂.card = (Finset.univ.filter (adj' j)).card * q := by
    rw [Finset.card_image_of_injective _ (by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
        simp only [Sum.inr.injEq, Prod.mk.injEq] at h
        exact Prod.ext h.1 h.2.1),
      Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rw [hS₁, hS₂]

private lemma assembledGraph_degree_inr {VH : Type} [Fintype VH] [DecidableEq VH]
    (H : SimpleGraph VH) [DecidableRel H.Adj] (u : VH)
    (t q : ℕ) (cl : Bool) (adj' : Fin t → Fin t → Prop) [DecidableRel adj']
    (j' : Fin t) (c : Fin q) (v : VH) :
    (assembledGraph H u t q cl adj').degree (.inr (j', c, v)) =
      (if v = u then (Finset.univ.filter fun j ↦ adj' j j').card else 0) + H.degree v := by
  rw [← card_neighborFinset_eq_degree]
  let S₁ : Finset (Fin t ⊕ (Fin t × Fin q × VH)) :=
    if v = u then (Finset.univ.filter fun j ↦ adj' j j').image Sum.inl else ∅
  let S₂ : Finset (Fin t ⊕ (Fin t × Fin q × VH)) :=
    (H.neighborFinset v).image fun w ↦ Sum.inr (j', c, w)
  have hunion :
      (assembledGraph H u t q cl adj').neighborFinset (.inr (j', c, v)) = S₁ ∪ S₂ := by
    ext y; rw [mem_neighborFinset]
    rcases y with j₂ | ⟨j₂, c₂, v₂⟩
    · simp only [assembledGraph, S₁, S₂, Finset.mem_union, Finset.mem_image, reduceCtorEq,
        and_false, exists_false, or_false]
      split_ifs with hvu <;> simp [hvu]
    · have hnot : Sum.inr (j₂, c₂, v₂) ∉ S₁ := by dsimp [S₁]; split_ifs <;> simp
      simp only [assembledGraph, S₂, Finset.mem_union, hnot, false_or, Finset.mem_image,
        mem_neighborFinset, Sum.inr.injEq, Prod.mk.injEq]
      exact ⟨fun ⟨rfl, rfl, ha⟩ ↦ ⟨v₂, ha, rfl, rfl, rfl⟩,
        fun ⟨_, ha, h1, h2, h3⟩ ↦ ⟨h1, h2, h3 ▸ ha⟩⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hy2
    dsimp [S₁] at hy1; split_ifs at hy1 <;> simp at hy1
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hS₁ : S₁.card = if v = u then (Finset.univ.filter fun j ↦ adj' j j').card else 0 := by
    dsimp [S₁]; split_ifs
    · rw [Finset.card_image_of_injective _ Sum.inl_injective]
    · rfl
  have hS₂ : S₂.card = H.degree v := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      card_neighborFinset_eq_degree]
  rw [hS₁, hS₂]

private lemma assembledGraph_properties {VH : Type} [Fintype VH] [DecidableEq VH]
    (H Hq : SimpleGraph VH) [DecidableRel H.Adj] [DecidableRel Hq.Adj] (u : VH)
    {p q r t d : ℕ} (hHq_le : Hq ≤ H) (hodd_VH : Odd (Fintype.card VH))
    (hH_ne : ∀ v ≠ u, H.degree v = r) (hHq_ne : ∀ v ≠ u, Hq.degree v = q)
    (hHq_u : Hq.degree u = q - 1) (ht : 1 ≤ t) (hq1 : 1 ≤ q)
    (hp_odd : Odd p) (hpq : p < q)
    (cliqueD : Bool) (adjD : Fin t → Fin t → Prop) [DecidableRel adjD]
    (hadjD_refl : ∀ j, adjD j j)
    (hadjD_out : ∀ j, (Finset.univ.filter (adjD j)).card = d)
    (hadjD_in : ∀ j', (Finset.univ.filter fun j ↦ adjD j j').card = d)
    (hdeg_D : (if cliqueD = true then t - 1 else 0) + d * q = r)
    (hdeg_u : d + H.degree u = r) :
    let F := assembledGraph H u t q cliqueD adjD
    F.IsRegularOfDegree r ∧
      (∃ Fq : SimpleGraph _, F.IsKFactor Fq q) ∧
      ¬ ∃ Hp : SimpleGraph _, F.IsKFactor Hp p := by
  intro F
  let Fq := assembledGraph Hq u t q false Eq
  have hF_reg : F.IsRegularOfDegree r := by
    rintro (j | ⟨j', c, v⟩)
    · rw [assembledGraph_degree_inl, hadjD_out j, hdeg_D]
    · rw [assembledGraph_degree_inr]
      by_cases hvu : v = u
      · subst hvu; simp only [ite_true, hadjD_in j', hdeg_u]
      · simp only [hvu, ite_false, zero_add, hH_ne v hvu]
  have hFq_kfac : F.IsKFactor Fq q := by
    rw [isKFactor_iff_isRegularOfDegree]
    refine ⟨?_, ?_⟩
    · rintro (j₁ | ⟨j₁, c₁, v₁⟩) (j₂ | ⟨j₂, c₂, v₂⟩) h
      · simp [Fq, assembledGraph] at h
      · obtain ⟨rfl, rfl⟩ := h; exact ⟨hadjD_refl j₁, rfl⟩
      · obtain ⟨rfl, rfl⟩ := h; exact ⟨hadjD_refl j₂, rfl⟩
      · exact ⟨h.1, h.2.1, hHq_le h.2.2⟩
    · rintro (j | ⟨j', c, v⟩)
      · rw [assembledGraph_degree_inl]
        have h1 : (Finset.univ.filter (Eq j)).card = 1 := by
          have : Finset.univ.filter (Eq j) = {j} := by ext x; simp [eq_comm]
          rw [this, Finset.card_singleton]
        simp [h1]
      · rw [assembledGraph_degree_inr]
        by_cases hvu : v = u
        · subst hvu
          have h1 : (Finset.univ.filter fun j : Fin t ↦ j = j').card = 1 := by
            simp [Finset.filter_eq']
          simp only [ite_true, h1, hHq_u]; omega
        · simp only [hvu, ite_false, zero_add, hHq_ne v hvu]
  refine ⟨hF_reg, ⟨Fq, hFq_kfac⟩, ?_⟩
  let V := Fin t ⊕ (Fin t × Fin q × VH)
  let D : Finset V := Finset.univ.image Sum.inl
  apply belck_odd_kfactor_obstruction F hp_odd D
  have hD_card : D.card = t := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  let F' := F.induce (D : Set V)ᶜ
  have hmem_compl : ∀ (j : Fin t) (c : Fin q) (v : VH),
      (Sum.inr (j, c, v) : V) ∈ (D : Set V)ᶜ := by
    intro j c v hmem
    simp only [D, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, reduceCtorEq,
      exists_false] at hmem
  have hreach_same : ∀ {x y : ↥((D : Set V)ᶜ)}, F'.Reachable x y →
      ∀ (j₁ j₂ : Fin t) (c₁ c₂ : Fin q) (v₁ v₂ : VH),
        x.1 = Sum.inr (j₁, c₁, v₁) → y.1 = Sum.inr (j₂, c₂, v₂) →
        j₁ = j₂ ∧ c₁ = c₂ ∧ H.Reachable v₁ v₂ := by
    intro x y ⟨w⟩
    induction w with
    | nil =>
      intro j₁ j₂ c₁ c₂ v₁ v₂ hx hy
      cases hx.symm.trans hy
      exact ⟨rfl, rfl, Reachable.refl _⟩
    | @cons a b c hab rest ih =>
      intro j₁ j₂ c₁ c₂ v₁ v₂ ha hc
      rcases hb_eq : b.1 with j | ⟨j', c', v'⟩
      · exact False.elim (b.2 (by simp [D, hb_eq]))
      · have hab' : F.Adj (Sum.inr (j₁, c₁, v₁)) (Sum.inr (j', c', v')) := by
          rw [← ha, ← hb_eq]; exact hab
        obtain ⟨rfl, rfl, hv_adj⟩ := hab'
        obtain ⟨rfl, rfl, hreach⟩ := ih j₁ j₂ c₁ c₂ v' v₂ hb_eq hc
        exact ⟨rfl, rfl, hv_adj.reachable.trans hreach⟩
  obtain ⟨c₀, hc₀_odd⟩ := exists_odd_component_of_odd_card H hodd_VH
  obtain ⟨v₀, hv₀⟩ := c₀.exists_rep
  let embed (p : Fin t × Fin q) : F'.ConnectedComponent :=
    F'.connectedComponentMk ⟨Sum.inr (p.1, p.2, v₀), hmem_compl p.1 p.2 v₀⟩
  have hembed_mem : ∀ p : Fin t × Fin q,
      Odd {x : ↥((D : Set V)ᶜ) | F'.connectedComponentMk x = embed p}.ncard := by
    intro ⟨j, c⟩
    classical
    have hcard_eq :
        {x : ↥((D : Set V)ᶜ) | F'.connectedComponentMk x = embed (j, c)}.ncard =
        {v : VH | H.connectedComponentMk v = c₀}.ncard := by
      rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
      refine Finset.card_bij
        (fun x _ ↦ match h : x.1 with
          | .inl _ => False.elim (x.2 (by simp [D, h]))
          | .inr (_, _, v) => v) ?_ ?_ ?_
      · rintro ⟨j₁ | ⟨j₁, c₁, v₁⟩, hxD⟩ hx
        · exact False.elim (hxD (by simp [D]))
        · simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hx ⊢
          obtain ⟨_, _, hHreach⟩ :=
            hreach_same (ConnectedComponent.exact hx) j₁ j c₁ c v₁ v₀ rfl rfl
          exact (ConnectedComponent.eq.mpr hHreach).trans hv₀
      · rintro ⟨j₁ | ⟨j₁, c₁, v₁⟩, hxD₁⟩ hx₁ ⟨j₂ | ⟨j₂, c₂, v₂⟩, hxD₂⟩ hx₂ heq
        · exact False.elim (hxD₁ (by simp [D]))
        · exact False.elim (hxD₁ (by simp [D]))
        · exact False.elim (hxD₂ (by simp [D]))
        · simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hx₁ hx₂
          dsimp only at heq
          obtain ⟨rfl, rfl, _⟩ :=
            hreach_same (ConnectedComponent.exact hx₁) j₁ j c₁ c v₁ v₀ rfl rfl
          obtain ⟨rfl, rfl, _⟩ :=
            hreach_same (ConnectedComponent.exact hx₂) j₂ j₁ c₂ c₁ v₂ v₀ rfl rfl
          subst heq; rfl
      · intro v hv
        simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hv
        refine ⟨⟨Sum.inr (j, c, v), hmem_compl j c v⟩, ?_, rfl⟩
        simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
        obtain ⟨w⟩ := ConnectedComponent.exact (hv.trans hv₀.symm)
        let φ : H →g F' :=
          { toFun := fun z ↦ ⟨Sum.inr (j, c, z), hmem_compl j c z⟩
            map_rel' := fun hadj ↦ ⟨rfl, rfl, hadj⟩ }
        exact ConnectedComponent.eq.mpr ⟨w.map φ⟩
    rw [hcard_eq]
    exact hc₀_odd
  have hembed_inj : Function.Injective embed := by
    intro ⟨j₁, c₁⟩ ⟨j₂, c₂⟩ heq
    obtain ⟨rfl, rfl, _⟩ :=
      hreach_same (ConnectedComponent.exact heq) j₁ j₂ c₁ c₂ v₀ v₀ rfl rfl
    rfl
  have hle_ncard : t * q ≤
      {c : F'.ConnectedComponent |
        Odd {v : ↥((D : Set V)ᶜ) | F'.connectedComponentMk v = c}.ncard}.ncard := by
    have hcard_img : (Set.range embed).ncard = t * q := by
      rw [Set.ncard_range_of_injective hembed_inj, Nat.card_eq_fintype_card,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [← hcard_img]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨p, rfl⟩; exact hembed_mem p
  rw [hD_card]
  exact lt_of_lt_of_le (by rw [Nat.mul_comm t q]; exact Nat.mul_lt_mul_of_pos_right hpq ht)
    hle_ncard

/-- Cyclic shift permutation `j ↦ (j + 1) mod t` on `Fin t` for `t ≥ 2`. -/
private def cyclicShift {t : ℕ} (ht : 2 ≤ t) : Equiv.Perm (Fin t) where
  toFun j := ⟨(j.val + 1) % t, Nat.mod_lt _ (by omega)⟩
  invFun j := ⟨(j.val + t - 1) % t, Nat.mod_lt _ (by omega)⟩
  left_inv j := Fin.ext (by
    dsimp only
    by_cases h : j.val + 1 < t
    · rw [Nat.mod_eq_of_lt h]
      have : j.val + 1 + t - 1 = j.val + t := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    · have hj : j.val + 1 = t := by omega
      rw [hj, Nat.mod_self]
      have h1 : (0 + t - 1) % t = t - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      omega)
  right_inv j := Fin.ext (by
    dsimp only
    by_cases h : j.val = 0
    · rw [h]
      have h1 : (0 + t - 1) % t = t - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have : t - 1 + 1 = t := by omega
      rw [this, Nat.mod_self]
    · have h1 : (j.val + t - 1) % t = j.val - 1 := by
        have : j.val + t - 1 = (j.val - 1) + t := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (show j.val - 1 < t by omega)]
      rw [h1]
      have : j.val - 1 + 1 = j.val := by omega
      rw [this, Nat.mod_eq_of_lt j.isLt])

private lemma cyclicShift_ne {t : ℕ} (ht : 2 ≤ t) (j : Fin t) : cyclicShift ht j ≠ j := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [cyclicShift] at hv
  by_cases hlt : j.val + 1 < t
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have : j.val + 1 = t := by omega
    rw [this, Nat.mod_self] at hv; omega

/-- Existence of an `r`-regular finite graph admitting a `q`-factor and no `p`-factor,
for odd integers `p < q` with `q ≤ r` (if `r` is odd) or `q ≤ r / 2` (if `r` is even). -/
theorem exists_regular_has_kfactor_not_kfactor {p q r : ℕ}
    (hp_odd : Odd p) (hq_odd : Odd q) (hpq : p < q)
    (hr : if Odd r then q ≤ r else q ≤ r / 2) :
    ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V) (_ : DecidableRel F.Adj),
      F.IsRegularOfDegree r ∧
      (∃ Hq : SimpleGraph V, F.IsKFactor Hq q) ∧
      ¬ ∃ Hp : SimpleGraph V, F.IsKFactor Hp p := by
  have hp1 : 1 ≤ p := by obtain ⟨k, rfl⟩ := hp_odd; omega
  have hq1 : 1 ≤ q := by omega
  have hqr : q ≤ r := by split_ifs at hr <;> omega
  have hodd_VH : Odd (Fintype.card (Option (BaseV q r))) := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    exact ⟨(r - q + 1) * r * (q + 1), by ring⟩
  have hH_ne : ∀ v : Option (BaseV q r), v ≠ none → (gadgetH q r).degree v = r := fun v hv ↦ by
    cases v with | none => exact (hv rfl).elim | some w => exact gadgetH_degree_some hqr w
  have hHq_ne : ∀ v : Option (BaseV q r), v ≠ none → (gadgetHq q r).degree v = q := fun v hv ↦ by
    cases v with | none => exact (hv rfl).elim | some w => exact gadgetHq_degree_some q r w
  have hHq_u : (gadgetHq q r).degree none = q - 1 := gadgetHq_degree_none hq_odd (by omega)
  have hH_u : (gadgetH q r).degree none = 2 * ((r - 1) / 2) := gadgetH_degree_none hq1 hqr
  by_cases hr_odd : Odd r
  · simp only [hr_odd, ite_true] at hr
    let t := r - q + 1
    have hmain := assembledGraph_properties (gadgetH q r) (gadgetHq q r) none
      (p := p) (q := q) (r := r) (t := t) (d := 1)
      (gadgetHq_le_gadgetH q r) hodd_VH hH_ne hHq_ne hHq_u
      (by omega) hq1 hp_odd hpq true Eq (fun _ ↦ rfl)
      (fun j ↦ by
        have : Finset.univ.filter (Eq j) = {j} := by ext x; simp [eq_comm]
        rw [this, Finset.card_singleton])
      (fun j' ↦ by simp [Finset.filter_eq'])
      (by simp [t]; omega)
      (by rw [hH_u]; obtain ⟨k, rfl⟩ := hr_odd; omega)
    exact ⟨_, inferInstance, _, inferInstance, hmain⟩
  · simp only [hr_odd, ite_false] at hr
    have hr_even : Even r := Nat.not_odd_iff_even.mp hr_odd
    by_cases h2q : 2 * q < r
    · let t := r - 2 * q + 1
      have ht2 : 2 ≤ t := by omega
      let σ := cyclicShift ht2
      let adjD : Fin t → Fin t → Prop := fun j j' ↦ j' = j ∨ j' = σ j
      have : DecidableRel adjD := fun j j' ↦ by unfold adjD; infer_instance
      have hadjD_out : ∀ j : Fin t, (Finset.univ.filter (adjD j)).card = 2 := by
        intro j
        have hf : Finset.univ.filter (adjD j) = {j, σ j} := by ext j'; simp [adjD]
        rw [hf, Finset.card_pair (cyclicShift_ne ht2 j).symm]
      have hadjD_in : ∀ j' : Fin t, (Finset.univ.filter fun j ↦ adjD j j').card = 2 := by
        intro j'
        have hf : (Finset.univ.filter fun j ↦ adjD j j') = {j', σ.symm j'} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, adjD, Finset.mem_insert,
            Finset.mem_singleton]
          exact ⟨fun h ↦ h.elim (fun e ↦ Or.inl e.symm)
              (fun e ↦ Or.inr (by rw [e, Equiv.symm_apply_apply])),
            fun h ↦ h.elim (fun e ↦ Or.inl e.symm)
              (fun e ↦ Or.inr (by rw [e, Equiv.apply_symm_apply]))⟩
        have hne : j' ≠ σ.symm j' := fun h ↦
          cyclicShift_ne ht2 (σ.symm j') (by rw [Equiv.apply_symm_apply, ← h])
        rw [hf, Finset.card_pair hne]
      have hmain := assembledGraph_properties (gadgetH q r) (gadgetHq q r) none
        (p := p) (q := q) (r := r) (t := t) (d := 2)
        (gadgetHq_le_gadgetH q r) hodd_VH hH_ne hHq_ne hHq_u
        (by omega) hq1 hp_odd hpq true adjD (fun _ ↦ Or.inl rfl) hadjD_out hadjD_in
        (by simp [t]; omega)
        (by rw [hH_u]; obtain ⟨k, rfl⟩ := hr_even; omega)
      exact ⟨_, inferInstance, _, inferInstance, hmain⟩
    · have hr_eq : r = 2 * q := by omega
      have hmain := assembledGraph_properties (gadgetH q r) (gadgetHq q r) none
        (p := p) (q := q) (r := r) (t := 2) (d := 2)
        (gadgetHq_le_gadgetH q r) hodd_VH hH_ne hHq_ne hHq_u
        (by omega) hq1 hp_odd hpq false (fun _ _ ↦ True)
        (fun _ ↦ trivial) (fun _ ↦ by simp) (fun _ ↦ by simp)
        (by simp [hr_eq])
        (by rw [hH_u]; obtain ⟨k, rfl⟩ := hr_even; omega)
      exact ⟨_, inferInstance, _, inferInstance, hmain⟩

end RegularFactors

/-! ### 3. Star Ramsey Arrows, Regular Embeddings, and Theorem on Star Pairs -/

section StarRamsey

private lemma degree_labelGraph_zero_add_one {V : Type*} [Fintype V]
    {F : SimpleGraph V} [F.LocallyFinite] (C : F.EdgeLabeling (Fin 2))
    [DecidableRel (C.labelGraph 0).Adj] [DecidableRel (C.labelGraph 1).Adj] (v : V) :
    (C.labelGraph 0).degree v + (C.labelGraph 1).degree v = F.degree v := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint]
  · congr 1; ext w
    simp only [Finset.mem_union, mem_neighborFinset, EdgeLabeling.labelGraph_adj]
    refine ⟨fun h ↦ h.elim (fun h0 ↦ h0.1) (fun h1 ↦ h1.1), fun h ↦ ?_⟩
    have hlt := (C ⟨s(v, w), h⟩).isLt
    by_cases h0 : (C ⟨s(v, w), h⟩).val = 0
    · exact Or.inl ⟨h, Fin.ext h0⟩
    · exact Or.inr ⟨h, Fin.ext (by omega)⟩
  · rw [Finset.disjoint_left]
    intro w hw0 hw1
    rw [mem_neighborFinset, EdgeLabeling.labelGraph_adj] at hw0 hw1
    exact zero_ne_one (hw0.2.symm.trans hw1.2)

/-- An `(a + b - 2)`-regular finite graph `F` is edge-Ramsey for `(K_{1,a}, K_{1,b})` if and
only if `F` admits no `(a - 1)`-factor. -/
theorem isEdgeRamsey₂_star_iff_not_exists_isKFactor {V : Type*} [Finite V]
    {F : SimpleGraph V} [F.LocallyFinite] {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hreg : F.IsRegularOfDegree (a + b - 2)) :
    F.IsEdgeRamsey₂ (starGraph (0 : Fin (a + 1))) (starGraph (0 : Fin (b + 1))) ↔
      ¬ ∃ R : SimpleGraph V, F.IsKFactor R (a - 1) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [isEdgeRamsey₂_iff]
  constructor
  · rintro hR ⟨R, hRk⟩
    let C : F.EdgeLabeling (Fin 2) := fun e ↦ if e.1 ∈ R.edgeSet then 0 else 1
    have hC0 : C.labelGraph 0 = R := by
      ext u v
      rw [EdgeLabeling.labelGraph_adj]
      simp only [C, mem_edgeSet, ite_eq_left_iff, one_ne_zero, imp_false, Decidable.not_not]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hRk.le h, h⟩⟩
    rcases hR C with h0 | h1
    · rw [hC0, starGraph_isContained_iff_exists_le_degree] at h0
      obtain ⟨v, hv⟩ := h0
      have := hRk.degree_eq v
      omega
    · rw [starGraph_isContained_iff_exists_le_degree] at h1
      obtain ⟨v, hv⟩ := h1
      have hsum := degree_labelGraph_zero_add_one C v
      have hdeg0 : (C.labelGraph 0).degree v = a - 1 := by
        have h := hRk.degree_eq v
        rw [← card_neighborSet_eq_degree, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card'] at h ⊢
        rw [hC0]
        exact h
      have hdegF : F.degree v = a + b - 2 := hreg v
      omega
  · intro hno C
    by_contra hneither
    obtain ⟨h0, h1⟩ := not_or.mp hneither
    rw [starGraph_isContained_iff_exists_le_degree] at h0 h1
    push Not at h0 h1
    refine hno ⟨C.labelGraph 0, ?_⟩
    rw [isKFactor_iff_isRegularOfDegree]
    refine ⟨C.labelGraph_le, fun v ↦ ?_⟩
    have hsum := degree_labelGraph_zero_add_one C v
    have hdegF : F.degree v = a + b - 2 := hreg v
    have := h0 v; have := h1 v
    omega

/-- The star `K_{1, k}` is edge-Ramsey for `(K_{1,x}, K_{1,y})` if and only if
`x + y ≤ k + 1`. -/
theorem star_isEdgeRamsey₂_star_iff {k x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (starGraph (0 : Fin (k + 1))).IsEdgeRamsey₂
        (starGraph (0 : Fin (x + 1))) (starGraph (0 : Fin (y + 1))) ↔
      x + y ≤ k + 1 := by
  classical
  let S := starGraph (0 : Fin (k + 1))
  have hdeg0 : S.degree 0 = k := by
    rw [← card_neighborFinset_eq_degree]
    have hnb : S.neighborFinset 0 = (Finset.univ : Finset (Fin (k + 1))).erase 0 := by
      ext i; simp [S, mem_neighborFinset, starGraph_adj, ne_comm]
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hleaf_le : ∀ (G : SimpleGraph (Fin (k + 1))) [DecidableRel G.Adj],
      G ≤ S → ∀ v : Fin (k + 1), v ≠ 0 → G.degree v ≤ 1 := by
    intro G _ hGS v hv0
    rw [← card_neighborFinset_eq_degree]
    refine le_trans (Finset.card_le_card (t := {0}) fun w hw ↦ ?_) (by simp)
    have hadj : S.Adj v w := hGS ((mem_neighborFinset _ _ _).mp hw)
    rw [starGraph_adj] at hadj
    rcases hadj.2 with rfl | rfl
    · exact (hv0 rfl).elim
    · exact Finset.mem_singleton.mpr rfl
  rw [isEdgeRamsey₂_iff]
  constructor
  · intro hR
    by_contra hlt
    push Not at hlt
    let C : S.EdgeLabeling (Fin 2) := fun e ↦
      if ∃ i : Fin (k + 1), i ≠ 0 ∧ i.val < x ∧ e.1 = s(0, i) then 0 else 1
    rcases hR C with h0 | h1
    · rw [starGraph_isContained_iff_exists_le_degree] at h0
      obtain ⟨v, hv⟩ := h0
      by_cases hv0 : v = 0
      · subst hv0
        have hsub : (C.labelGraph 0).neighborFinset 0 ⊆
            (Finset.univ : Finset (Fin (k + 1))).filter fun i ↦ 1 ≤ i.val ∧ i.val < x := by
          intro i hi
          rw [mem_neighborFinset, EdgeLabeling.labelGraph_adj] at hi
          obtain ⟨hadj, hc0⟩ := hi
          have hcond : ∃ j : Fin (k + 1), j ≠ 0 ∧ j.val < x ∧ s(0, i) = s(0, j) := by
            by_contra hnc
            have h1 : C ⟨s(0, i), hadj⟩ = 1 := ite_eq_right_iff.mpr fun h ↦ (hnc h).elim
            exact zero_ne_one (hc0.symm.trans h1)
          obtain ⟨j, hj0, hjx, heq⟩ := hcond
          rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨h0j, _⟩
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ⟨Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj0), hjx⟩⟩
          · exact (hj0 h0j.symm).elim
        have hcard :
            ((Finset.univ : Finset (Fin (k + 1))).filter fun i ↦ 1 ≤ i.val ∧ i.val < x).card ≤
              x - 1 := by
          rw [← Nat.card_Ico 1 x]
          exact Finset.card_le_card_of_injOn Fin.val
            (fun i hi ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
        have : (C.labelGraph 0).degree 0 ≤ x - 1 := by
          rw [← card_neighborFinset_eq_degree]
          exact le_trans (Finset.card_le_card hsub) hcard
        omega
      · have hle1 := hleaf_le (C.labelGraph 0) C.labelGraph_le v hv0
        by_cases hx1 : x = 1
        · have h0deg : (C.labelGraph 0).degree v = 0 := by
            rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero]
            ext w
            simp only [mem_neighborFinset, EdgeLabeling.labelGraph_adj, Finset.notMem_empty,
              iff_false]
            rintro ⟨hadj, hc0⟩
            have hcond : ∃ j : Fin (k + 1), j ≠ 0 ∧ j.val < x ∧ s(v, w) = s(0, j) := by
              by_contra hnc
              have h1 : C ⟨s(v, w), hadj⟩ = 1 := ite_eq_right_iff.mpr fun h ↦ (hnc h).elim
              exact zero_ne_one (hc0.symm.trans h1)
            obtain ⟨j, hj0, hjx, _⟩ := hcond
            have hj0' : j.val ≠ 0 := by simpa using Fin.val_ne_of_ne hj0
            omega
          omega
        · omega
    · rw [starGraph_isContained_iff_exists_le_degree] at h1
      obtain ⟨v, hv⟩ := h1
      by_cases hv0 : v = 0
      · subst hv0
        have hsub : (C.labelGraph 1).neighborFinset 0 ⊆
            (Finset.univ : Finset (Fin (k + 1))).filter fun i ↦ x ≤ i.val := by
          intro i hi
          rw [mem_neighborFinset, EdgeLabeling.labelGraph_adj] at hi
          obtain ⟨hadj, hc1⟩ := hi
          have hi0 : i ≠ 0 := (S.ne_of_adj hadj).symm
          by_contra hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
          have hc0 : C ⟨s(0, i), hadj⟩ = 0 :=
            ite_eq_left_iff.mpr fun h ↦ (h ⟨i, hi0, hnot, rfl⟩).elim
          exact one_ne_zero (hc1.symm.trans hc0)
        have hcard :
            ((Finset.univ : Finset (Fin (k + 1))).filter fun i ↦ x ≤ i.val).card ≤ y - 1 := by
          have hinj : ((Finset.univ : Finset (Fin (k + 1))).filter fun i ↦ x ≤ i.val).card ≤
              (Finset.Ico x (k + 1)).card :=
            Finset.card_le_card_of_injOn Fin.val
              (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩)
              (fun _ _ _ _ h ↦ Fin.ext h)
          rw [Nat.card_Ico] at hinj; omega
        have : (C.labelGraph 1).degree 0 ≤ y - 1 := by
          rw [← card_neighborFinset_eq_degree]
          exact le_trans (Finset.card_le_card hsub) hcard
        omega
      · have hle1 := hleaf_le (C.labelGraph 1) C.labelGraph_le v hv0
        by_cases hy1 : y = 1
        · have h0deg : (C.labelGraph 1).degree v = 0 := by
            rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero]
            ext w
            simp only [mem_neighborFinset, EdgeLabeling.labelGraph_adj, Finset.notMem_empty,
              iff_false]
            rintro ⟨hadj, hc1⟩
            have hadjS : S.Adj v w := hadj
            rw [starGraph_adj] at hadjS
            rcases hadjS.2 with rfl | rfl
            · exact hv0 rfl
            · have hvx : v.val < x := by have := v.isLt; omega
              have hc0 : C ⟨s(v, 0), hadj⟩ = 0 :=
                ite_eq_left_iff.mpr fun h ↦ (h ⟨v, hv0, hvx, Sym2.eq_swap⟩).elim
              exact one_ne_zero (hc1.symm.trans hc0)
          omega
        · omega
  · intro hle C
    have hsum := degree_labelGraph_zero_add_one C 0
    rw [hdeg0] at hsum
    by_cases hx0 : x ≤ (C.labelGraph 0).degree 0
    · exact Or.inl (starGraph_isContained_iff_exists_le_degree.mpr ⟨0, hx0⟩)
    · exact Or.inr (starGraph_isContained_iff_exists_le_degree.mpr ⟨0, by omega⟩)

private lemma exists_isRegularOfDegree_embedding_aux {r : ℕ} :
    ∀ (k : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v : V, G.degree v ≤ r) → (∀ v : V, r ≤ G.degree v + k) →
      ∃ (W : Type) (_ : Fintype W) (F : SimpleGraph W) (_ : DecidableRel F.Adj),
        F.IsRegularOfDegree r ∧ G ⊑ F := by
  intro k
  induction k with
  | zero =>
    intro V _ G _ hle hge
    exact ⟨V, inferInstance, G, inferInstance,
      fun v ↦ by have := hle v; have := hge v; omega, ⟨Copy.id G⟩⟩
  | succ k ih =>
    intro V _ G _ hle hge
    classical
    let G' : SimpleGraph (V ⊕ V) :=
      { Adj := fun x y ↦ match x, y with
          | .inl u, .inl v => G.Adj u v
          | .inr u, .inr v => G.Adj u v
          | .inl u, .inr v => u = v ∧ G.degree u < r
          | .inr u, .inl v => u = v ∧ G.degree u < r
        symm := ⟨fun {x y} h ↦ by
          rcases x with u | u <;> rcases y with v | v
          exacts [h.symm, ⟨h.1.symm, h.1 ▸ h.2⟩, ⟨h.1.symm, h.1 ▸ h.2⟩, h.symm]⟩
        loopless := ⟨fun x h ↦ by
          rcases x with u | u <;> exact G.loopless.irrefl u h⟩ }
    have hdeg_side : ∀ (b : Bool) (u : V),
        G'.degree (if b then .inl u else .inr u) =
          G.degree u + (if G.degree u < r then 1 else 0) := by
      intro b u
      rw [← card_neighborFinset_eq_degree]
      let inj : V → V ⊕ V := if b then Sum.inl else Sum.inr
      let oth : V ⊕ V := if b then .inr u else .inl u
      let S₁ : Finset (V ⊕ V) := (G.neighborFinset u).image inj
      let S₂ : Finset (V ⊕ V) := if G.degree u < r then {oth} else ∅
      have hinj : Function.Injective inj := by
        cases b <;> [exact Sum.inr_injective; exact Sum.inl_injective]
      have hunion : G'.neighborFinset (if b then .inl u else .inr u) = S₁ ∪ S₂ := by
        ext y; rw [mem_neighborFinset]
        cases b <;> rcases y with v | v
        · simp only [Bool.false_eq_true, ↓reduceIte, G', S₁, S₂, inj, oth, Finset.mem_union,
            Finset.mem_image, reduceCtorEq, and_false, exists_false, false_or]
          split_ifs with hlt <;> simp [hlt, eq_comm]
        · simp only [Bool.false_eq_true, ↓reduceIte, G', S₁, S₂, inj, oth, Finset.mem_union,
            Finset.mem_image, mem_neighborFinset, Sum.inr.injEq, exists_eq_right]
          have hnot : Sum.inr v ∉
              (if G.degree u < r then ({Sum.inl u} : Finset (V ⊕ V)) else ∅) := by
            split_ifs <;> simp
          simp [hnot]
        · simp only [↓reduceIte, G', S₁, S₂, inj, oth, Finset.mem_union, Finset.mem_image,
            mem_neighborFinset, Sum.inl.injEq, exists_eq_right]
          have hnot : Sum.inl v ∉
              (if G.degree u < r then ({Sum.inr u} : Finset (V ⊕ V)) else ∅) := by
            split_ifs <;> simp
          simp [hnot]
        · simp only [↓reduceIte, G', S₁, S₂, inj, oth, Finset.mem_union, Finset.mem_image,
            reduceCtorEq, and_false, exists_false, false_or]
          split_ifs with hlt <;> simp [hlt, eq_comm]
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hy1
        dsimp [S₂, inj, oth] at hy2
        cases b <;> split_ifs at hy2 <;> simp at hy2
      rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
        card_neighborFinset_eq_degree]
      dsimp [S₂]; split_ifs <;> simp
    have hle' : ∀ x : V ⊕ V, G'.degree x ≤ r := by
      rintro (u | u)
      · have hd := hdeg_side true u; change G'.degree (.inl u) = _ at hd
        have := hle u; split_ifs at hd <;> omega
      · have hd := hdeg_side false u; change G'.degree (.inr u) = _ at hd
        have := hle u; split_ifs at hd <;> omega
    have hge' : ∀ x : V ⊕ V, r ≤ G'.degree x + k := by
      rintro (u | u)
      · have hd := hdeg_side true u; change G'.degree (.inl u) = _ at hd
        have := hle u; have := hge u; split_ifs at hd <;> omega
      · have hd := hdeg_side false u; change G'.degree (.inr u) = _ at hd
        have := hle u; have := hge u; split_ifs at hd <;> omega
    obtain ⟨W, hfinW, F, hdecF, hregF, ⟨f⟩⟩ := ih G' hle' hge'
    exact ⟨W, hfinW, F, hdecF, hregF,
      ⟨f.comp ⟨⟨Sum.inl, fun hadj ↦ hadj⟩, Sum.inl_injective⟩⟩⟩

/-- Every finite graph of maximum degree at most `r` embeds as a subgraph of a finite
`r`-regular graph. -/
theorem exists_isRegularOfDegree_embedding {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ r) :
    ∃ (W : Type) (_ : Fintype W) (F : SimpleGraph W) (_ : DecidableRel F.Adj),
      F.IsRegularOfDegree r ∧ G ⊑ F := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G₀ : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  let iso : G ≃g G₀ := Iso.map e G
  have hdeg₀ : ∀ u : Fin (Fintype.card V), G₀.degree u ≤ r := by
    intro u
    have heq := iso.degree_eq (e.symm u)
    have : iso (e.symm u) = u := e.apply_symm_apply u
    rw [this] at heq; rw [heq]; exact hdeg (e.symm u)
  obtain ⟨W, hfinW, F, hdecF, hregF, ⟨f⟩⟩ :=
    exists_isRegularOfDegree_embedding_aux (r := r) r G₀ hdeg₀ (fun _ ↦ by omega)
  exact ⟨W, hfinW, F, hdecF, hregF, ⟨f.comp iso.toCopy⟩⟩

/-- For odd positive integers `a` and `b`, a finite graph `F` is edge-Ramsey for
`(K_{1,a}, K_{1,b})` if and only if `F` contains the star `K_{1, a + b - 1}`. -/
theorem isEdgeRamsey₂_odd_stars_iff {V : Type*} [Finite V] (F : SimpleGraph V)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ha_odd : Odd a) (hb_odd : Odd b) :
    F.IsEdgeRamsey₂ (starGraph (0 : Fin (a + 1))) (starGraph (0 : Fin (b + 1))) ↔
      starGraph (0 : Fin (a + b - 1 + 1)) ⊑ F := by
  classical
  have : Fintype V := Fintype.ofFinite V
  constructor
  · intro hR
    by_contra hno
    have hdeg_le : ∀ v : V, F.degree v ≤ a + b - 2 := by
      have hnot : ¬ ∃ v : V, a + b - 1 ≤ F.degree v := fun hex ↦
        hno (starGraph_isContained_iff_exists_le_degree.mpr hex)
      push Not at hnot
      intro v; have := hnot v; omega
    obtain ⟨W, _, F', _, hreg', hsub⟩ := exists_isRegularOfDegree_embedding F hdeg_le
    have hR' := hsub.isEdgeRamsey₂ hR
    have heven_d : Even (a + b - 2) := by
      obtain ⟨k, rfl⟩ := ha_odd; obtain ⟨l, rfl⟩ := hb_odd; exact ⟨k + l, by omega⟩
    have heven_k : Even (a - 1) := by obtain ⟨k, rfl⟩ := ha_odd; exact ⟨k, by omega⟩
    have hkfac := exists_isKFactor_of_even_of_isRegularOfDegree hreg' heven_d heven_k (by omega)
    exact (isEdgeRamsey₂_star_iff_not_exists_isKFactor ha hb hreg').mp hR' hkfac
  · intro hsub
    exact hsub.isEdgeRamsey₂ ((star_isEdgeRamsey₂_star_iff ha hb).mpr (by omega))

/-- Any two pairs of odd stars with the same total number of edges are Ramsey equivalent. -/
theorem odd_star_ramsey_equiv {a b x y : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hx : 1 ≤ x) (hy : 1 ≤ y)
    (ha_odd : Odd a) (hb_odd : Odd b) (hx_odd : Odd x) (hy_odd : Odd y)
    (hsum : a + b = x + y) :
    AreRamseyEquiv (starGraph (0 : Fin (a + 1))) (starGraph (0 : Fin (b + 1)))
      (starGraph (0 : Fin (x + 1))) (starGraph (0 : Fin (y + 1))) := by
  rw [areRamseyEquiv_iff]
  intro V _ F
  rw [isEdgeRamsey₂_odd_stars_iff F ha hb ha_odd hb_odd,
    isEdgeRamsey₂_odd_stars_iff F hx hy hx_odd hy_odd, hsum]

private lemma not_areRamseyEquiv_of_largest_even {a b x y : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hne : ({a, b} : Finset ℕ) ≠ {x, y}) (hsum : a + b = x + y)
    (ha_even : Even a)
    (hmax_b : Even b → b ≤ a) (hmax_x : Even x → x ≤ a) (hmax_y : Even y → y ≤ a) :
    ¬ AreRamseyEquiv (starGraph (0 : Fin (a + 1))) (starGraph (0 : Fin (b + 1)))
        (starGraph (0 : Fin (x + 1))) (starGraph (0 : Fin (y + 1))) := by
  intro hEq
  let r := a + b - 2
  have ha2 : 2 ≤ a := by obtain ⟨k, rfl⟩ := ha_even; omega
  have ha_sub_odd : Odd (a - 1) := by obtain ⟨k, rfl⟩ := ha_even; exact ⟨k - 1, by omega⟩
  by_cases hxy_odd : Odd x ∧ Odd y
  · have hr_even : Even r := by
      obtain ⟨k, rfl⟩ := hxy_odd.1; obtain ⟨l, rfl⟩ := hxy_odd.2; exact ⟨k + l, by omega⟩
    let F : SimpleGraph (Fin (r + 1)) := ⊤
    have hreg : F.IsRegularOfDegree r := fun v ↦ by simp [F]
    have hno_kfac : ¬ ∃ R : SimpleGraph (Fin (r + 1)), F.IsKFactor R (a - 1) := by
      classical
      rintro ⟨R, hRk⟩
      have hhand := R.sum_degrees_eq_twice_card_edges
      have hsum_deg : ∑ v : Fin (r + 1), R.degree v = (r + 1) * (a - 1) := by
        calc ∑ v : Fin (r + 1), R.degree v
            = ∑ _v : Fin (r + 1), (a - 1) := Finset.sum_congr rfl fun v _ ↦ hRk.degree_eq v
          _ = (r + 1) * (a - 1) := by simp
      rw [hsum_deg] at hhand
      exact Nat.not_even_iff_odd.mpr ((hr_even.add_one).mul ha_sub_odd)
        (hhand ▸ even_two_mul _)
    have hRab := (isEdgeRamsey₂_star_iff_not_exists_isKFactor ha hb hreg).mpr hno_kfac
    have hRxy := (hEq.isEdgeRamsey₂_iff F).mp hRab
    rw [isEdgeRamsey₂_odd_stars_iff F hx hy hxy_odd.1 hxy_odd.2] at hRxy
    obtain ⟨v, hv⟩ := starGraph_isContained_iff_exists_le_degree.mp hRxy
    have hdegv : F.degree v = r := hreg v
    omega
  · have hcase2 : ∀ {x' y' : ℕ}, 1 ≤ x' → 1 ≤ y' →
        ({a, b} : Finset ℕ) ≠ {x', y'} → a + b = x' + y' →
        Even x' → (Even y' → y' ≤ x') → (Even x' → x' ≤ a) →
        AreRamseyEquiv (starGraph (0 : Fin (a + 1))) (starGraph (0 : Fin (b + 1)))
          (starGraph (0 : Fin (x' + 1))) (starGraph (0 : Fin (y' + 1))) →
        False := by
      intro x' y' hx' hy' hne' hsum' hx'_even hy'_le hx'_le hEq'
      have hx'2 : 2 ≤ x' := by obtain ⟨k, rfl⟩ := hx'_even; omega
      have hx'_lt_a : x' < a := by
        have hle := hx'_le hx'_even
        by_contra hge
        have heq : a = x' := by omega
        have heqb : b = y' := by omega
        exact hne' (by rw [heq, heqb])
      by_cases hb_odd : Odd b
      · have hr_odd : Odd r := by
          obtain ⟨k, rfl⟩ := ha_even; obtain ⟨l, rfl⟩ := hb_odd; exact ⟨k + l - 1, by omega⟩
        have hp_odd : Odd (x' - 1) := by obtain ⟨k, rfl⟩ := hx'_even; exact ⟨k - 1, by omega⟩
        have hcond : if Odd r then a - 1 ≤ r else a - 1 ≤ r / 2 := by
          simp only [hr_odd, ite_true, r]; omega
        obtain ⟨V, _, F, _, hregF, hhas, hno⟩ :=
          exists_regular_has_kfactor_not_kfactor hp_odd ha_sub_odd (by omega) hcond
        have hnot_ab : ¬ F.IsEdgeRamsey₂
            (starGraph (0 : Fin (a + 1))) (starGraph (0 : Fin (b + 1))) := by
          rw [isEdgeRamsey₂_star_iff_not_exists_isKFactor ha hb hregF]
          exact not_not.mpr hhas
        have hregF' : F.IsRegularOfDegree (x' + y' - 2) := by
          have : x' + y' - 2 = r := by omega
          exact this ▸ hregF
        have h_xy := (isEdgeRamsey₂_star_iff_not_exists_isKFactor hx' hy' hregF').mpr hno
        exact hnot_ab ((hEq'.isEdgeRamsey₂_iff F).mpr h_xy)
      · have hb_even : Even b := Nat.not_odd_iff_even.mp hb_odd
        have hy'_even : Even y' := by
          obtain ⟨k, rfl⟩ := ha_even; obtain ⟨l, rfl⟩ := hb_even; obtain ⟨m, rfl⟩ := hx'_even
          exact ⟨k + l - m, by omega⟩
        have hb2 : 2 ≤ b := by obtain ⟨k, rfl⟩ := hb_even; omega
        have hy'2 : 2 ≤ y' := by obtain ⟨k, rfl⟩ := hy'_even; omega
        have hy'_le_x' : y' ≤ x' := hy'_le hy'_even
        have hr_even : Even r := by
          obtain ⟨k, rfl⟩ := ha_even; obtain ⟨l, rfl⟩ := hb_even; exact ⟨k + l - 1, by omega⟩
        have hr_not_odd : ¬ Odd r := Nat.not_odd_iff_even.mpr hr_even
        have hp_odd : Odd (b - 1) := by obtain ⟨k, rfl⟩ := hb_even; exact ⟨k - 1, by omega⟩
        have hq_odd : Odd (y' - 1) := by obtain ⟨k, rfl⟩ := hy'_even; exact ⟨k - 1, by omega⟩
        have hcond : if Odd r then y' - 1 ≤ r else y' - 1 ≤ r / 2 := by
          simp only [hr_not_odd, ite_false, r]; omega
        obtain ⟨V, _, F, _, hregF, hhas, hno⟩ :=
          exists_regular_has_kfactor_not_kfactor hp_odd hq_odd (by omega) hcond
        have hreg_ba : F.IsRegularOfDegree (b + a - 2) := by
          have : b + a - 2 = r := by omega
          exact this ▸ hregF
        have hreg_yx : F.IsRegularOfDegree (y' + x' - 2) := by
          have : y' + x' - 2 = r := by omega
          exact this ▸ hregF
        have h_ba := (isEdgeRamsey₂_star_iff_not_exists_isKFactor hb ha hreg_ba).mpr hno
        have hnot_yx : ¬ F.IsEdgeRamsey₂
            (starGraph (0 : Fin (y' + 1))) (starGraph (0 : Fin (x' + 1))) := by
          rw [isEdgeRamsey₂_star_iff_not_exists_isKFactor hy' hx' hreg_yx]
          exact not_not.mpr hhas
        exact hnot_yx (((hEq'.isEdgeRamsey₂_iff F).mp h_ba.symm).symm)
    have heven_xy : Even x ∨ Even y := by
      by_cases hx_e : Even x
      · exact Or.inl hx_e
      · exact Or.inr (Nat.not_odd_iff_even.mp fun hy_o ↦
          hxy_odd ⟨Nat.not_even_iff_odd.mp hx_e, hy_o⟩)
    rcases heven_xy with hx_even | hy_even
    · by_cases hy_gt : Even y ∧ x < y
      · exact hcase2 hy hx (by rwa [Finset.pair_comm y x]) (by omega)
          hy_gt.1 (fun _ ↦ by omega) hmax_y (hEq.trans (areRamseyEquiv_swap _ _))
      · refine hcase2 hx hy hne hsum hx_even (fun hy_e ↦ ?_) hmax_x hEq
        by_contra hlt; exact hy_gt ⟨hy_e, by omega⟩
    · by_cases hx_gt : Even x ∧ y < x
      · exact hcase2 hx hy hne hsum hx_gt.1 (fun _ ↦ by omega) hmax_x hEq
      · refine hcase2 hy hx (by rwa [Finset.pair_comm y x]) (by omega)
          hy_even (fun hx_e ↦ ?_) hmax_y (hEq.trans (areRamseyEquiv_swap _ _))
        by_contra hlt; exact hx_gt ⟨hx_e, by omega⟩

/-- Complete characterization of Ramsey equivalence for distinct pairs of stars:
for positive integers `a, b, x, y` with `{a, b} ≠ {x, y}`, the pairs `(K_{1,a}, K_{1,b})` and
`(K_{1,x}, K_{1,y})` are Ramsey equivalent if and only if `a + b = x + y` and all four
parameters `a, b, x, y` are odd. -/
theorem thm_stars {a b x y : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hne : ({a, b} : Finset ℕ) ≠ {x, y}) :
    AreRamseyEquiv (starGraph (0 : Fin (a + 1))) (starGraph (0 : Fin (b + 1)))
      (starGraph (0 : Fin (x + 1))) (starGraph (0 : Fin (y + 1))) ↔
      a + b = x + y ∧ Odd a ∧ Odd b ∧ Odd x ∧ Odd y := by
  constructor
  · intro hEq
    have hle1 : x + y ≤ a + b := by
      have h1 := (star_isEdgeRamsey₂_star_iff (k := a + b - 1) ha hb).mpr (by omega)
      have h2 := (star_isEdgeRamsey₂_star_iff (k := a + b - 1) hx hy).mp
        ((hEq.isEdgeRamsey₂_iff _).mp h1)
      omega
    have hle2 : a + b ≤ x + y := by
      have h1 := (star_isEdgeRamsey₂_star_iff (k := x + y - 1) hx hy).mpr (by omega)
      have h2 := (star_isEdgeRamsey₂_star_iff (k := x + y - 1) ha hb).mp
        ((hEq.isEdgeRamsey₂_iff _).mpr h1)
      omega
    have hsum : a + b = x + y := le_antisymm hle2 hle1
    refine ⟨hsum, ?_⟩
    by_contra hnot_all
    let val (n : ℕ) : ℕ := if Even n then n else 0
    have hsome_even : Even a ∨ Even b ∨ Even x ∨ Even y := by
      by_contra hnone
      push Not at hnone
      exact hnot_all hnone
    let m := max (max (val a) (val b)) (max (val x) (val y))
    have hmax_pos : 0 < m := by
      rcases hsome_even with he | he | he | he
      · have : 0 < val a := by simp [val, he]; omega
        omega
      · have : 0 < val b := by simp [val, he]; omega
        omega
      · have : 0 < val x := by simp [val, he]; omega
        omega
      · have : 0 < val y := by simp [val, he]; omega
        omega
    have hle_val : ∀ n, Even n → val n ≤ m → n ≤ m := fun n hn h ↦ by simpa [val, hn] using h
    by_cases hma : val a = m
    · have ha_e : Even a := by by_contra h; simp [val, h] at hma; omega
      have ha_eq : a = m := by simpa [val, ha_e] using hma
      exact not_areRamseyEquiv_of_largest_even ha hb hx hy hne hsum ha_e
        (fun h ↦ ha_eq ▸ hle_val b h (by omega))
        (fun h ↦ ha_eq ▸ hle_val x h (by omega))
        (fun h ↦ ha_eq ▸ hle_val y h (by omega)) hEq
    · by_cases hmb : val b = m
      · have hb_e : Even b := by by_contra h; simp [val, h] at hmb; omega
        have hb_eq : b = m := by simpa [val, hb_e] using hmb
        exact not_areRamseyEquiv_of_largest_even hb ha hx hy (by rwa [Finset.pair_comm b a])
          (by omega) hb_e
          (fun h ↦ hb_eq ▸ hle_val a h (by omega))
          (fun h ↦ hb_eq ▸ hle_val x h (by omega))
          (fun h ↦ hb_eq ▸ hle_val y h (by omega)) ((areRamseyEquiv_swap _ _).trans hEq)
      · by_cases hmx : val x = m
        · have hx_e : Even x := by by_contra h; simp [val, h] at hmx; omega
          have hx_eq : x = m := by simpa [val, hx_e] using hmx
          exact not_areRamseyEquiv_of_largest_even hx hy ha hb hne.symm hsum.symm hx_e
            (fun h ↦ hx_eq ▸ hle_val y h (by omega))
            (fun h ↦ hx_eq ▸ hle_val a h (by omega))
            (fun h ↦ hx_eq ▸ hle_val b h (by omega)) hEq.symm
        · have hmy : val y = m := by omega
          have hy_e : Even y := by by_contra h; simp [val, h] at hmy; omega
          have hy_eq : y = m := by simpa [val, hy_e] using hmy
          exact not_areRamseyEquiv_of_largest_even hy hx ha hb
            (by rw [Finset.pair_comm y x]; exact hne.symm) (by omega) hy_e
            (fun h ↦ hy_eq ▸ hle_val x h (by omega))
            (fun h ↦ hy_eq ▸ hle_val a h (by omega))
            (fun h ↦ hy_eq ▸ hle_val b h (by omega))
            ((areRamseyEquiv_swap _ _).trans hEq.symm)
  · rintro ⟨hsum, ha_odd, hb_odd, hx_odd, hy_odd⟩
    exact odd_star_ramsey_equiv ha hb hx hy ha_odd hb_odd hx_odd hy_odd hsum

end StarRamsey

end Papers.arxiv_2206_03898
