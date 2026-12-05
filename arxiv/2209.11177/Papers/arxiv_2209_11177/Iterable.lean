module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Amarilli, "Uniform Reliability for
   Unbounded Homomorphism-Closed Graph Queries", arXiv:2209.11177,
   https://arxiv.org/abs/2209.11177. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11177.GraphCoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Uniform Reliability Hardness for Iterable Critical Models (Section 6, Part V)

Formalizes the bad-subinstance analysis via explosion and the exact polynomial-time `#P`-hardness
reduction from `φ,η-U-ST-CON` to uniform reliability when all critical models of `Q` are iterable,
completing Section 6 and Appendix `apx:iter` (`iter.tex:1–22, 899–915, 1167–1413`) of Antoine
Amarilli, *"Uniform Reliability for Unbounded Homomorphism-Closed Graph Queries"*
(`arXiv:2209.11177`), proved solely under standard Lean axioms:

## Main results

* `CriticalModel.not_query_of_isBadIter`: every bad well-formed subinstance `J ⊆ I_G` violates `Q`
  (**Claim 6.10**, `iter.tex:899–915, 1167–1345`).
* `uniformReliability_sharpPHard_of_forall_iterable`: if `Q` is homomorphism-closed, admits a
  critical model, and all critical models of `Q` are iterable, then `uniformReliability Q` is
  `#P`-hard (**Proposition 6.1**, `iter.tex:8–12, 1350–1397`).
-/

public section

namespace Papers.arxiv_2209_11177

open PaperLib PaperLib.Computability
open Cslib.Complexity Turing.MultiTapeTM

section Iterable

variable {σ : Type} [DecidableEq σ]

/-- **Claim 6.10** (`\label{clm:bad3}`, `iter.tex:899–915, 1167–1345`): for any pure critical model
`M` (`Ξ = 0`) of a homomorphism-closed query `Q`, every bad subinstance `J ⊆ M.graphCoding X`
violates `Q`. -/
theorem CriticalModel.not_query_of_isBadIter {Q : Query σ} (hQ : Q.IsHomClosed)
    (M : CriticalModel Q) (hξ : Q.criticalExtraWeight = 0)
    {X : ProbUSTCONInput} {J : DBInstance σ}
    (hJ : J ⊆ M.graphCoding X) (hbad : M.IsBadIter X J) : ¬ Q J := by
  intro hQJ
  set S := M.graphCodingSpec X
  set SE := M.explosionSpec
  set B := freshBase M.I
  have hu_lt : M.u < B := (lt_freshBase_of_mem_dom M.tight.1.1.fst_mem_dom)
  have hv_lt : M.v < B := (lt_freshBase_of_mem_dom M.tight.1.1.snd_mem_dom)
  obtain ⟨_, _, _, hτ1, hsatT_c⟩ := M.tElem_mem hξ
  obtain ⟨_, _, _, hω1, hsatW_c⟩ := M.wElem_mem hξ
  have full_iff_sub {x y : ℕ} (hxy : (x, y) ∈ S.allEdges) :
      edgeType J x y = M.edgeSig ↔ instantiateEdgeType M.edgeSig x y ⊆ J := by
    have hne := (S.allEdges_irrefl_asym hxy).1
    constructor
    · intro heq F hFp
      obtain ⟨⟨R, b⟩, hlbl, rfl⟩ := Finset.mem_image.mp hFp
      rw [← heq] at hlbl; cases b <;> exact (mem_edgeType.mp hlbl).2
    · intro hsub
      refine Finset.Subset.antisymm ?_ fun ⟨R, b⟩ hlbl ↦
        mem_edgeType.mpr ⟨hne, hsub (by cases b <;> exact Finset.mem_image_of_mem _ hlbl)⟩
      refine (edgeType_mono hJ x y).trans ?_
      have huv : (x ∈ S.U ∨ x ∈ S.V) ∨ (y ∈ S.U ∨ y ∈ S.V) := by
        rcases Finset.mem_union.mp hxy with hUL | hR
        · rcases Finset.mem_union.mp hUL with hE | hL
          · exact Or.inl (Or.inl (S.E_sub hE).1)
          · obtain ⟨a, ha, h⟩ := Finset.mem_biUnion.mp hL
            obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h
            exact Or.inl (Or.inl ((Prod.mk.inj h').1 ▸ ha))
        · obtain ⟨b, hb, h⟩ := Finset.mem_biUnion.mp hR
          obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h
          exact Or.inr (Or.inr ((Prod.mk.inj h').2 ▸ hb))
      have hc := S.coveringFacts_of_UV hne huv
      rw [ite_eq_left hxy] at hc
      exact (edgeType_of_coveringFacts_eq_instantiate hne hc).subset
  -- Stage 2 set `rem₂`: full edges `(u_e, v_{e, β})` where `v_{e, β}` misses some `w ∈ satW`.
  let missR (y : ℕ) : Prop := ∃ w ∈ M.satW, edgeType J w y ≠ M.edgeSig
  classical
  let rem₂ : Finset (ℕ × ℕ) :=
    (X.G.F.biUnion fun e ↦ {(M.uEdge X e, M.vEdgeL X e), (M.uEdge X e, M.vEdgeR X e)}).filter
      fun p ↦ edgeType J p.1 p.2 = M.edgeSig ∧ missR p.2
  have hrem₂_sub : rem₂ ⊆ S.E.filter fun p ↦ edgeType J p.1 p.2 = M.edgeSig := fun p hp ↦ by
    obtain ⟨hbi, hfull, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨e, he, hpe⟩ := Finset.mem_biUnion.mp hbi
    refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e, he, ?_⟩),
      hfull⟩
    rcases Finset.mem_insert.mp hpe with rfl | h'
    · simp
    · rw [Finset.mem_singleton.mp h']; simp
  have huE_inj {e₁ e₂ : ℕ × ℕ} (h1 : e₁ ∈ X.G.F) (h2 : e₂ ∈ X.G.F)
      (he : M.uEdge X e₁ = M.uEdge X e₂) : e₁ = e₂ := M.uEdge_inj h1 h2 he
  have hvL_inj {e₁ e₂ : ℕ × ℕ} (h1 : e₁ ∈ X.G.F) (h2 : e₂ ∈ X.G.F)
      (he : M.vEdgeL X e₁ = M.vEdgeL X e₂) : e₁ = e₂ := M.vEdgeL_inj h1 h2 he
  have hvR_inj {e₁ e₂ : ℕ × ℕ} (h1 : e₁ ∈ X.G.F) (h2 : e₂ ∈ X.G.F)
      (he : M.vEdgeR X e₁ = M.vEdgeR X e₂) : e₁ = e₂ := M.vEdgeR_inj h1 h2 he
  have hrem₂_lex : ∀ p ∈ rem₂,
      let cL := ((S.L p.1).filter fun t ↦ edgeType J p.1 t = M.edgeSig).card +
        (S.V.filter fun b' ↦ b' ≠ p.2 ∧ (p.1, b') ∈ S.E ∧ edgeType J p.1 b' = M.edgeSig).card
      let cR := ((S.R p.2).filter fun w ↦ edgeType J w p.2 = M.edgeSig).card +
        (S.U.filter fun a' ↦ a' ≠ p.1 ∧ (a', p.2) ∈ S.E ∧ edgeType J a' p.2 = M.edgeSig).card
      LexLt (cL, cR) (M.tau, M.omega) := by
    intro p hp
    obtain ⟨hbi, _, w₀, hw₀, hnw₀⟩ := Finset.mem_filter.mp hp
    obtain ⟨e, he, hpe⟩ := Finset.mem_biUnion.mp hbi
    have hue_ne_u : M.uEdge X e ≠ M.u := M.uEdge_ne_u X e
    have hue_ne_uv (a : ℕ) : M.uEdge X e ≠ M.uVert X a := M.uEdge_ne_uVert X e a
    have hvl_ne_vr (e' : ℕ × ℕ) : M.vEdgeL X e ≠ M.vEdgeR X e' := M.vEdgeL_ne_vEdgeR X e e'
    have hvl_ne_v : M.vEdgeL X e ≠ M.v := M.vEdgeL_ne_v X e
    have hvr_ne_v : M.vEdgeR X e ≠ M.v := M.vEdgeR_ne_v X e
    rcases Finset.mem_insert.mp hpe with rfl | hp'
    · have hcL1 : ((S.L (M.uEdge X e)).filter
          fun t ↦ edgeType J (M.uEdge X e) t = M.edgeSig).card ≤ M.tau - 1 :=
        (Finset.card_filter_le _ _).trans_eq (by simp [S, hue_ne_u, hsatT_c])
      have hcL2 : (S.V.filter fun b' ↦ b' ≠ M.vEdgeL X e ∧ (M.uEdge X e, b') ∈ S.E ∧
          edgeType J (M.uEdge X e) b' = M.edgeSig).card ≤ 1 := by
        refine (Finset.card_le_card (t := {M.vEdgeR X e}) fun b' hb' ↦ ?_).trans (by simp)
        obtain ⟨_, hne, hE, _⟩ := Finset.mem_filter.mp hb'
        rcases Finset.mem_insert.mp hE with h0 | hE'
        · exact (hue_ne_uv _ (Prod.mk.inj h0).1).elim
        · obtain ⟨e', he', hpe'⟩ := Finset.mem_biUnion.mp hE'
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpe'
          rcases hpe' with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact (hue_ne_uv _ h1).elim
          · exact absurd (h2.trans (congrArg _ (huE_inj he' he h1.symm))) hne
          · exact Finset.mem_singleton.mpr (h2.trans (congrArg _ (huE_inj he' he h1.symm)))
          · exact (hue_ne_uv _ h1).elim
      have hcR1 : ((S.R (M.vEdgeL X e)).filter
          fun w ↦ edgeType J w (M.vEdgeL X e) = M.edgeSig).card < M.omega - 1 := by
        have hR : S.R (M.vEdgeL X e) = M.satW := by simp [S, hvl_ne_v]
        rw [hR, ← hsatW_c]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
          fun heq ↦ hnw₀ (Finset.mem_filter.mp ((Finset.ext_iff.mp heq w₀).mpr hw₀)).2⟩)
      have hcR2 : (S.U.filter fun a' ↦ a' ≠ M.uEdge X e ∧ (a', M.vEdgeL X e) ∈ S.E ∧
          edgeType J a' (M.vEdgeL X e) = M.edgeSig).card ≤ 1 := by
        refine (Finset.card_le_card (t := {M.uVert X e.1}) fun a' ha' ↦ ?_).trans (by simp)
        obtain ⟨_, hne, hE, _⟩ := Finset.mem_filter.mp ha'
        rcases Finset.mem_insert.mp hE with h0 | hE'
        · exact (hvl_ne_v (Prod.mk.inj h0).2).elim
        · obtain ⟨e', he', hpe'⟩ := Finset.mem_biUnion.mp hE'
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpe'
          rcases hpe' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
          · have r := hvL_inj he he' h2; subst r; exact Finset.mem_singleton.mpr h1
          · have r := hvL_inj he he' h2; subst r; exact absurd h1 hne
          · exact (hvl_ne_vr e' h2).elim
          · exact (hvl_ne_vr e' h2).elim
      dsimp only
      have hτ1 := (M.tElem_mem hξ).2.2.2.1
      have hω1 := (M.wElem_mem hξ).2.2.2.1
      have hcL : _ ≤ M.tau := (Nat.add_le_add hcL1 hcL2).trans (by omega)
      have hcR : _ < M.omega := (Nat.add_lt_add_of_lt_of_le hcR1 hcR2).trans_le (by omega)
      rcases lt_or_eq_of_le hcL with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, hcR⟩
    · rw [Finset.mem_singleton.mp hp'] at hnw₀ ⊢
      have hcL1 : ((S.L (M.uEdge X e)).filter
          fun t ↦ edgeType J (M.uEdge X e) t = M.edgeSig).card ≤ M.tau - 1 :=
        (Finset.card_filter_le _ _).trans_eq (by simp [S, hue_ne_u, hsatT_c])
      have hcL2 : (S.V.filter fun b' ↦ b' ≠ M.vEdgeR X e ∧ (M.uEdge X e, b') ∈ S.E ∧
          edgeType J (M.uEdge X e) b' = M.edgeSig).card ≤ 1 := by
        refine (Finset.card_le_card (t := {M.vEdgeL X e}) fun b' hb' ↦ ?_).trans (by simp)
        obtain ⟨_, hne, hE, _⟩ := Finset.mem_filter.mp hb'
        rcases Finset.mem_insert.mp hE with h0 | hE'
        · exact (hue_ne_uv _ (Prod.mk.inj h0).1).elim
        · obtain ⟨e', he', hpe'⟩ := Finset.mem_biUnion.mp hE'
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpe'
          rcases hpe' with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact (hue_ne_uv _ h1).elim
          · exact Finset.mem_singleton.mpr (h2.trans (congrArg _ (huE_inj he' he h1.symm)))
          · exact absurd (h2.trans (congrArg _ (huE_inj he' he h1.symm))) hne
          · exact (hue_ne_uv _ h1).elim
      have hcR1 : ((S.R (M.vEdgeR X e)).filter
          fun w ↦ edgeType J w (M.vEdgeR X e) = M.edgeSig).card < M.omega - 1 := by
        have hR : S.R (M.vEdgeR X e) = M.satW := by simp [S, hvr_ne_v]
        rw [hR, ← hsatW_c]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
          fun heq ↦ hnw₀ (Finset.mem_filter.mp ((Finset.ext_iff.mp heq w₀).mpr hw₀)).2⟩)
      have hcR2 : (S.U.filter fun a' ↦ a' ≠ M.uEdge X e ∧ (a', M.vEdgeR X e) ∈ S.E ∧
          edgeType J a' (M.vEdgeR X e) = M.edgeSig).card ≤ 1 := by
        refine (Finset.card_le_card (t := {M.uVert X e.2}) fun a' ha' ↦ ?_).trans (by simp)
        obtain ⟨_, hne, hE, _⟩ := Finset.mem_filter.mp ha'
        rcases Finset.mem_insert.mp hE with h0 | hE'
        · exact (hvr_ne_v (Prod.mk.inj h0).2).elim
        · obtain ⟨e', he', hpe'⟩ := Finset.mem_biUnion.mp hE'
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpe'
          rcases hpe' with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (M.vEdgeL_ne_vEdgeR X e' e h2.symm).elim
          · exact (M.vEdgeL_ne_vEdgeR X e' e h2.symm).elim
          · have r := hvR_inj he he' h2; subst r; exact absurd h1 hne
          · have r := hvR_inj he he' h2; subst r; exact Finset.mem_singleton.mpr h1
      dsimp only
      have hτ1 := (M.tElem_mem hξ).2.2.2.1
      have hω1 := (M.wElem_mem hξ).2.2.2.1
      have hcL : _ ≤ M.tau := (Nat.add_le_add hcL1 hcL2).trans (by omega)
      have hcR : _ < M.omega := (Nat.add_lt_add_of_lt_of_le hcR1 hcR2).trans_le (by omega)
      rcases lt_or_eq_of_le hcL with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, hcR⟩
  -- Define the reachability cut `Reach` and homomorphism `(fU, fV)` into `M.explosionSpec`.
  let Reach (a : ℕ) : Prop := graphConn (M.completeVerts X J) (M.completeEdges X J) X.r a
  have hr_reach : Reach X.r := graphConn_refl (Finset.mem_insert_self _ _)
  have hs_nreach : ¬ Reach X.s := hbad
  let keptL (x : ℕ) : Finset ℕ := M.satT.filter fun t ↦ edgeType J x t = M.edgeSig
  let vertImg (a : ℕ) : ℕ :=
    if Reach a then M.u
    else if keptL (M.uVert X a) = M.satT then M.uPrime
    else M.uSub (keptL (M.uVert X a))
  -- For each edge `e ∈ X.G.F`, assign `(fU (uEdge e), fV (vEdgeL e), fV (vEdgeR e))`
  -- (`iter.tex:1263–1323`).
  let edgeTriple (e : ℕ × ℕ) : ℕ × ℕ × ℕ :=
    let x1 := vertImg e.1
    let x2 := vertImg e.2
    if x1 ≠ M.uPrime ∧ x2 ≠ M.uPrime then (M.u, M.vPrime, M.vPrime)
    else if x1 ≠ M.u ∧ x2 ≠ M.u then (M.uPrime, M.v, M.v)
    else if x1 = M.u then
      -- `e.1 ∈ Reach`, `e.2 ∉ Reach` complete → `e` is incomplete!
      if keptL (M.uEdge X e) ≠ M.satT then (M.uSub (keptL (M.uEdge X e)), M.vPrime, M.v)
      else if edgeType J (M.uVert X e.1) (M.vEdgeL X e) ≠ M.edgeSig then (M.uPrime, M.v, M.v)
      else if edgeType J (M.uVert X e.2) (M.vEdgeR X e) ≠ M.edgeSig then (M.u, M.vPrime, M.vPrime)
      else if edgeType J (M.uEdge X e) (M.vEdgeL X e) ≠ M.edgeSig ∨ missR (M.vEdgeL X e) then
        (M.uPrime, M.vPrime, M.v)
      else (M.u, M.vPrime, M.v)
    else
      -- Symmetric: `e.2 ∈ Reach`, `e.1 ∉ Reach` complete → `e` is incomplete!
      if keptL (M.uEdge X e) ≠ M.satT then (M.uSub (keptL (M.uEdge X e)), M.v, M.vPrime)
      else if edgeType J (M.uVert X e.2) (M.vEdgeR X e) ≠ M.edgeSig then (M.uPrime, M.v, M.v)
      else if edgeType J (M.uVert X e.1) (M.vEdgeL X e) ≠ M.edgeSig then (M.u, M.vPrime, M.vPrime)
      else if edgeType J (M.uEdge X e) (M.vEdgeR X e) ≠ M.edgeSig ∨ missR (M.vEdgeR X e) then
        (M.uPrime, M.v, M.vPrime)
      else (M.u, M.v, M.vPrime)
  let fU (x : ℕ) : ℕ :=
    if h : ∃ a ∈ X.G.W, M.uVert X a = x then vertImg h.choose
    else if h' : ∃ e ∈ X.G.F, M.uEdge X e = x then (edgeTriple h'.choose).1
    else M.u
  let fV (y : ℕ) : ℕ :=
    if y = M.v then M.v
    else if h : ∃ e ∈ X.G.F, M.vEdgeL X e = y then (edgeTriple h.choose).2.1
    else if h' : ∃ e ∈ X.G.F, M.vEdgeR X e = y then (edgeTriple h'.choose).2.2
    else M.v
  have hfU_v {a : ℕ} (ha : a ∈ X.G.W) : fU (M.uVert X a) = vertImg a := by
    have hex : ∃ a' ∈ X.G.W, M.uVert X a' = M.uVert X a := ⟨a, ha, rfl⟩
    simp only [fU, dite_eq_left hex, M.uVert_inj hex.choose_spec.2]
  have hfU_e {e : ℕ × ℕ} (he : e ∈ X.G.F) : fU (M.uEdge X e) = (edgeTriple e).1 := by
    have hn : ¬ ∃ a ∈ X.G.W, M.uVert X a = M.uEdge X e := fun ⟨a, _, h⟩ ↦
      M.uEdge_ne_uVert X e a h.symm
    have hex : ∃ e' ∈ X.G.F, M.uEdge X e' = M.uEdge X e := ⟨e, he, rfl⟩
    simp only [fU, dite_eq_right hn, dite_eq_left hex,
      huE_inj hex.choose_spec.1 he hex.choose_spec.2]
  have hfV_L {e : ℕ × ℕ} (he : e ∈ X.G.F) : fV (M.vEdgeL X e) = (edgeTriple e).2.1 := by
    have h1 : M.vEdgeL X e ≠ M.v := M.vEdgeL_ne_v X e
    have hex : ∃ e' ∈ X.G.F, M.vEdgeL X e' = M.vEdgeL X e := ⟨e, he, rfl⟩
    simp only [fV, ite_eq_right h1, dite_eq_left hex,
      hvL_inj hex.choose_spec.1 he hex.choose_spec.2]
  have hfV_R {e : ℕ × ℕ} (he : e ∈ X.G.F) : fV (M.vEdgeR X e) = (edgeTriple e).2.2 := by
    have h1 : M.vEdgeR X e ≠ M.v := M.vEdgeR_ne_v X e
    have hn : ¬ ∃ e' ∈ X.G.F, M.vEdgeL X e' = M.vEdgeR X e := fun ⟨e', _, h⟩ ↦
      M.vEdgeL_ne_vEdgeR X e' e h
    have hex : ∃ e' ∈ X.G.F, M.vEdgeR X e' = M.vEdgeR X e := ⟨e, he, rfl⟩
    simp only [fV, ite_eq_right h1, dite_eq_right hn, dite_eq_left hex,
      hvR_inj hex.choose_spec.1 he hex.choose_spec.2]
  have hstrict_kept {x : ℕ} (hne : keptL x ≠ M.satT) : keptL x ∈ M.strictSatSubs :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  have huSub_E {K : Finset ℕ} (hK : K ∈ M.strictSatSubs) :
      M.uSub K ∈ SE.U ∧ (M.uSub K, M.vPrime) ∈ SE.E ∧ (M.uSub K, M.v) ∈ SE.E :=
    ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hK),
     Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K, hK, by simp⟩),
     Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K, hK, by simp⟩)⟩
  have hvert_ok {a : ℕ} (ha : a ∈ X.G.W) :
      vertImg a ∈ SE.U ∧
      (vertImg a ≠ M.uPrime → (vertImg a, M.vPrime) ∈ SE.E) ∧
      (vertImg a ≠ M.u → (vertImg a, M.v) ∈ SE.E) ∧
      (vertImg a = M.u → Reach a) ∧
      (vertImg a = M.uPrime → ¬ Reach a ∧ a ∈ M.completeVerts X J) := by
    by_cases hRa : Reach a
    · simp only [vertImg, ite_eq_left hRa]
      refine ⟨by simp [SE], fun _ ↦ by simp [SE],
        fun h ↦ (h rfl).elim, fun _ ↦ hRa, fun h ↦ absurd h M.uv_lt_uPrime.1.ne⟩
    · by_cases hk : keptL (M.uVert X a) = M.satT
      · simp only [vertImg, ite_eq_right hRa, ite_eq_left hk]
        have hhar : a ≠ X.r := fun r ↦ hRa (r ▸ hr_reach)
        have hcomp : a ∈ M.completeVerts X J := Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hhar, ha⟩, fun F hFa ↦ by
            obtain ⟨t, ht, hFt⟩ := Finset.mem_biUnion.mp hFa
            have hall_t : (M.uVert X a, t) ∈ S.allEdges :=
              Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨M.uVert X a, Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha),
                  Finset.mem_image.mpr ⟨t, by simp [S,
                    (M.uVert_eq_u_iff X a).not.mpr hhar, ht], rfl⟩⟩))
            exact (full_iff_sub hall_t).mp
              (Finset.mem_filter.mp ((Finset.ext_iff.mp hk t).mpr ht)).2 hFt⟩)
        exact ⟨by simp [SE], fun h ↦ (h rfl).elim,
          fun _ ↦ by simp [SE],
          fun h ↦ absurd h M.uv_lt_uPrime.1.ne', fun _ ↦ ⟨hRa, hcomp⟩⟩
      · simp only [vertImg, ite_eq_right hRa, ite_eq_right hk]
        have huS := huSub_E (hstrict_kept hk)
        have h1 : M.uSub (keptL (M.uVert X a)) ≠ M.u := M.uSub_ne_u _
        have h2 : M.uSub (keptL (M.uVert X a)) ≠ M.uPrime := M.uSub_ne_uPrime _
        exact ⟨huS.1, fun _ ↦ huS.2.1, fun _ ↦ huS.2.2, fun h ↦ (h1 h).elim, fun h ↦ (h2 h).elim⟩
  have hedge_not_comp {e : ℕ × ℕ} (he : e ∈ X.G.F)
      (hL_full : keptL (M.uEdge X e) = M.satT)
      (h1 : edgeType J (M.uVert X e.1) (M.vEdgeL X e) = M.edgeSig)
      (h2 : edgeType J (M.uEdge X e) (M.vEdgeL X e) = M.edgeSig)
      (h3 : edgeType J (M.uEdge X e) (M.vEdgeR X e) = M.edgeSig)
      (h4 : edgeType J (M.uVert X e.2) (M.vEdgeR X e) = M.edgeSig)
      (hR1 : ¬ missR (M.vEdgeL X e)) (hR2 : ¬ missR (M.vEdgeR X e)) :
      e ∈ M.completeEdges X J := by
    have hE_all {q : ℕ × ℕ} (hq : q ∈ ({(M.uVert X e.1, M.vEdgeL X e),
        (M.uEdge X e, M.vEdgeL X e), (M.uEdge X e, M.vEdgeR X e),
        (M.uVert X e.2, M.vEdgeR X e)} : Finset (ℕ × ℕ))) : q ∈ S.allEdges :=
      Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e, he, hq⟩)))
    refine Finset.mem_filter.mpr ⟨he, fun F hF ↦ ?_⟩
    rw [M.mem_iterEdgeFacts] at hF
    rcases hF with (((((g1 | g2) | g3) | g4) | ⟨t, ht, g5⟩) | ⟨w, hw, g6⟩) | ⟨w, hw, g7⟩
    · exact (full_iff_sub (hE_all (by simp))).mp h1 g1
    · exact (full_iff_sub (hE_all (by simp))).mp h2 g2
    · exact (full_iff_sub (hE_all (by simp))).mp h3 g3
    · exact (full_iff_sub (hE_all (by simp))).mp h4 g4
    · have ha : (M.uEdge X e, t) ∈ S.allEdges := Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨M.uEdge X e,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ he),
          Finset.mem_image.mpr ⟨t, by simp [S, ht], rfl⟩⟩))
      exact (full_iff_sub ha).mp
        (Finset.mem_filter.mp ((Finset.ext_iff.mp hL_full t).mpr ht)).2 g5
    · have hfull : edgeType J w (M.vEdgeL X e) = M.edgeSig := by
        by_contra hn; exact hR1 ⟨w, hw, hn⟩
      have ha : (w, M.vEdgeL X e) ∈ S.allEdges := Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨M.vEdgeL X e, Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)),
          Finset.mem_image.mpr ⟨w, by simp [S, hw], rfl⟩⟩)
      exact (full_iff_sub ha).mp hfull g6
    · have hfull : edgeType J w (M.vEdgeR X e) = M.edgeSig := by
        by_contra hn; exact hR2 ⟨w, hw, hn⟩
      have ha : (w, M.vEdgeR X e) ∈ S.allEdges := Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨M.vEdgeR X e, Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)),
          Finset.mem_image.mpr ⟨w, by simp [S, hw], rfl⟩⟩)
      exact (full_iff_sub ha).mp hfull g7
  have hconn_step {x y : ℕ} (hRx : Reach x) (hy : y ∈ M.completeVerts X J)
      (hadj : graphAdj (M.completeEdges X J) x y) : Reach y := by
    obtain ⟨p, hpne, hh, hl, hv, hc⟩ := hRx
    refine ⟨p ++ [y], by simp, by rw [List.head?_append_of_ne_nil p hpne]; exact hh, by simp,
      fun z hz ↦ ?_, hc.append (List.isChain_singleton y) fun a ha b hb ↦ ?_⟩
    · rcases List.mem_append.mp hz with hzp | hzy
      · exact hv z hzp
      · rwa [List.mem_singleton.mp hzy]
    · simp only [Option.mem_def, hl, Option.some.injEq] at ha
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      rwa [← ha, ← hb]
  refine M.not_query_explosion hQ hξ
    (PureBipSpec.query_target_of_cut hQ hξ S SE M.explosionSpec_rich hJ hQJ rem₂ hrem₂_sub
      hrem₂_lex fU fV (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun p hp hfull hnr ↦ ?_))
  · rcases Finset.mem_union.mp hx with hW | hF
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hW
      rw [hfU_v ha]
      refine ⟨(hvert_ok ha).1, fun t ht hft ↦ ?_⟩
      by_cases hRa : Reach a
      · simp only [vertImg, ite_eq_left hRa, SE, explosionSpec_L, ↓reduceIte]
        exact S.L_sub hx ht
      · have har : a ≠ X.r := fun r ↦ hRa (r ▸ hr_reach)
        have hts : t ∈ M.satT := by
          simpa [S, (M.uVert_eq_u_iff X a).not.mpr har] using ht
        by_cases hk : keptL (M.uVert X a) = M.satT
        · simp [vertImg, hRa, hk, SE, M.uv_lt_uPrime.1.ne', hts]
        · simp only [vertImg, ite_eq_right hRa, ite_eq_right hk]
          rw [M.explosionSpec_L_uSub (hstrict_kept hk)]
          exact Finset.mem_filter.mpr ⟨hts, hft⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hF
      rw [hfU_e he]
      have hue_ne : M.uEdge X e ≠ M.u := M.uEdge_ne_u X e
      have htri_ok (e : ℕ × ℕ) :
          ((edgeTriple e).1 = M.u ∨ (edgeTriple e).1 = M.uPrime ∨
            (keptL (M.uEdge X e) ≠ M.satT ∧
              (edgeTriple e).1 = M.uSub (keptL (M.uEdge X e)))) := by
        dsimp only [edgeTriple]
        by_cases c1 : vertImg e.1 ≠ M.uPrime ∧ vertImg e.2 ≠ M.uPrime
        · rw [ite_eq_left c1]; exact Or.inl rfl
        · rw [ite_eq_right c1]
          by_cases c2 : vertImg e.1 ≠ M.u ∧ vertImg e.2 ≠ M.u
          · rw [ite_eq_left c2]; exact Or.inr (Or.inl rfl)
          · rw [ite_eq_right c2]
            by_cases c3 : vertImg e.1 = M.u
            · rw [ite_eq_left c3]
              by_cases c4 : keptL (M.uEdge X e) ≠ M.satT
              · rw [ite_eq_left c4]; exact Or.inr (Or.inr ⟨c4, rfl⟩)
              · rw [ite_eq_right c4]
                by_cases c5 : edgeType J (M.uVert X e.1) (M.vEdgeL X e) ≠ M.edgeSig
                · rw [ite_eq_left c5]; exact Or.inr (Or.inl rfl)
                · rw [ite_eq_right c5]
                  by_cases c6 : edgeType J (M.uVert X e.2) (M.vEdgeR X e) ≠ M.edgeSig
                  · rw [ite_eq_left c6]; exact Or.inl rfl
                  · rw [ite_eq_right c6]
                    by_cases c7 : edgeType J (M.uEdge X e) (M.vEdgeL X e) ≠ M.edgeSig ∨
                        missR (M.vEdgeL X e)
                    · rw [ite_eq_left c7]; exact Or.inr (Or.inl rfl)
                    · rw [ite_eq_right c7]; exact Or.inl rfl
            · rw [ite_eq_right c3]
              by_cases c4 : keptL (M.uEdge X e) ≠ M.satT
              · rw [ite_eq_left c4]; exact Or.inr (Or.inr ⟨c4, rfl⟩)
              · rw [ite_eq_right c4]
                by_cases c5 : edgeType J (M.uVert X e.2) (M.vEdgeR X e) ≠ M.edgeSig
                · rw [ite_eq_left c5]; exact Or.inr (Or.inl rfl)
                · rw [ite_eq_right c5]
                  by_cases c6 : edgeType J (M.uVert X e.1) (M.vEdgeL X e) ≠ M.edgeSig
                  · rw [ite_eq_left c6]; exact Or.inl rfl
                  · rw [ite_eq_right c6]
                    by_cases c7 : edgeType J (M.uEdge X e) (M.vEdgeR X e) ≠ M.edgeSig ∨
                        missR (M.vEdgeR X e)
                    · rw [ite_eq_left c7]; exact Or.inr (Or.inl rfl)
                    · rw [ite_eq_right c7]; exact Or.inl rfl
      rcases htri_ok e with h1 | h2 | ⟨hk, h3⟩
      · rw [h1]; exact ⟨by simp [SE], fun t ht _ ↦ by
          simp only [SE, explosionSpec_L, ↓reduceIte]; exact S.L_sub hx ht⟩
      · rw [h2]; exact ⟨by simp [SE], fun t ht _ ↦ by
          simpa [SE, S, hue_ne, M.uv_lt_uPrime.1.ne'] using ht⟩
      · rw [h3]; exact ⟨(huSub_E (hstrict_kept hk)).1, fun t ht hft ↦ by
          rw [M.explosionSpec_L_uSub (hstrict_kept hk)]
          exact Finset.mem_filter.mpr ⟨by simpa [S, hue_ne] using ht, hft⟩⟩
  · rcases Finset.mem_insert.mp hy with rfl | hy'
    · have hfv0 : fV M.v = M.v := by simp only [fV, ↓reduceIte]
      rw [hfv0]
      exact ⟨by simp [SE], fun w hw _ ↦ by
        simp only [SE, explosionSpec_R, ↓reduceIte]; exact S.R_sub hy hw⟩
    · have htri_v (e : ℕ × ℕ) :
          ((edgeTriple e).2.1 = M.vPrime ∨ (edgeTriple e).2.1 = M.v) ∧
          ((edgeTriple e).2.2 = M.vPrime ∨ (edgeTriple e).2.2 = M.v) := by
        dsimp only [edgeTriple]
        by_cases c1 : vertImg e.1 ≠ M.uPrime ∧ vertImg e.2 ≠ M.uPrime
        · rw [ite_eq_left c1]; exact ⟨Or.inl rfl, Or.inl rfl⟩
        · rw [ite_eq_right c1]
          by_cases c2 : vertImg e.1 ≠ M.u ∧ vertImg e.2 ≠ M.u
          · rw [ite_eq_left c2]; exact ⟨Or.inr rfl, Or.inr rfl⟩
          · rw [ite_eq_right c2]
            by_cases c3 : vertImg e.1 = M.u
            · rw [ite_eq_left c3]
              by_cases c4 : keptL (M.uEdge X e) ≠ M.satT
              · rw [ite_eq_left c4]; exact ⟨Or.inl rfl, Or.inr rfl⟩
              · rw [ite_eq_right c4]
                by_cases c5 : edgeType J (M.uVert X e.1) (M.vEdgeL X e) ≠ M.edgeSig
                · rw [ite_eq_left c5]; exact ⟨Or.inr rfl, Or.inr rfl⟩
                · rw [ite_eq_right c5]
                  by_cases c6 : edgeType J (M.uVert X e.2) (M.vEdgeR X e) ≠ M.edgeSig
                  · rw [ite_eq_left c6]; exact ⟨Or.inl rfl, Or.inl rfl⟩
                  · rw [ite_eq_right c6]
                    by_cases c7 : edgeType J (M.uEdge X e) (M.vEdgeL X e) ≠ M.edgeSig ∨
                        missR (M.vEdgeL X e)
                    · rw [ite_eq_left c7]; exact ⟨Or.inl rfl, Or.inr rfl⟩
                    · rw [ite_eq_right c7]; exact ⟨Or.inl rfl, Or.inr rfl⟩
            · rw [ite_eq_right c3]
              by_cases c4 : keptL (M.uEdge X e) ≠ M.satT
              · rw [ite_eq_left c4]; exact ⟨Or.inr rfl, Or.inl rfl⟩
              · rw [ite_eq_right c4]
                by_cases c5 : edgeType J (M.uVert X e.2) (M.vEdgeR X e) ≠ M.edgeSig
                · rw [ite_eq_left c5]; exact ⟨Or.inr rfl, Or.inr rfl⟩
                · rw [ite_eq_right c5]
                  by_cases c6 : edgeType J (M.uVert X e.1) (M.vEdgeL X e) ≠ M.edgeSig
                  · rw [ite_eq_left c6]; exact ⟨Or.inl rfl, Or.inl rfl⟩
                  · rw [ite_eq_right c6]
                    by_cases c7 : edgeType J (M.uEdge X e) (M.vEdgeR X e) ≠ M.edgeSig ∨
                        missR (M.vEdgeR X e)
                    · rw [ite_eq_left c7]; exact ⟨Or.inr rfl, Or.inl rfl⟩
                    · rw [ite_eq_right c7]; exact ⟨Or.inr rfl, Or.inl rfl⟩
      have hfv : fV y = M.vPrime ∨ fV y = M.v := by
        rcases Finset.mem_union.mp hy' with hL | hR
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hL; rw [hfV_L he]; exact (htri_v e).1
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hR; rw [hfV_R he]; exact (htri_v e).2
      have hyv : y ≠ M.v := by
        rcases Finset.mem_union.mp hy' with hL | hR
        · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hL; exact M.vEdgeL_ne_v X e
        · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hR; exact M.vEdgeR_ne_v X e
      rcases hfv with h1 | h2
      · rw [h1]; exact ⟨by simp [SE], fun w hw _ ↦ by
          simpa [S, SE, hyv,
            (M.uv_lt_uPrime.2.1.trans M.uv_lt_uPrime.2.2).ne'] using hw⟩
      · rw [h2]; exact ⟨by simp [SE], fun w hw _ ↦ by
          simp only [SE, explosionSpec_R, ↓reduceIte]; exact S.R_sub hy hw⟩
  · have hE_uv' : (M.u, M.vPrime) ∈ SE.E := by simp [SE]
    have hE_u'v : (M.uPrime, M.v) ∈ SE.E := by simp [SE]
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · dsimp only; rw [hfU_v X.s_mem, show fV M.v = M.v by simp [fV]]
      exact (hvert_ok X.s_mem).2.2.1 fun h ↦ hs_nreach ((hvert_ok X.s_mem).2.2.2.1 h)
    · obtain ⟨e, he, hpe⟩ := Finset.mem_biUnion.mp hp'
      obtain ⟨he1, he2, _⟩ := X.G.valid he
      have ok1 := hvert_ok he1
      have ok2 := hvert_ok he2
      by_cases hc1 : vertImg e.1 ≠ M.uPrime ∧ vertImg e.2 ≠ M.uPrime
      · have htr : edgeTriple e = (M.u, M.vPrime, M.vPrime) := ite_eq_left hc1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpe
        rcases hpe with rfl | rfl | rfl | rfl <;>
          simp only [hfU_v he1, hfU_v he2, hfU_e he, hfV_L he, hfV_R he, htr]
        · exact ok1.2.1 hc1.1
        · exact hE_uv'
        · exact hE_uv'
        · exact ok2.2.1 hc1.2
      · by_cases hc2 : vertImg e.1 ≠ M.u ∧ vertImg e.2 ≠ M.u
        · have htr : edgeTriple e = (M.uPrime, M.v, M.v) := by simp [edgeTriple, hc1, hc2]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpe
          rcases hpe with rfl | rfl | rfl | rfl <;>
            simp only [hfU_v he1, hfU_v he2, hfU_e he, hfV_L he, hfV_R he, htr]
          · exact ok1.2.2.1 hc2.1
          · exact hE_u'v
          · exact hE_u'v
          · exact ok2.2.2.1 hc2.2
        · by_cases hx1 : vertImg e.1 = M.u
          · have hx2 : vertImg e.2 = M.uPrime := by
              by_contra h2; exact hc1 ⟨by rw [hx1]; exact M.uv_lt_uPrime.1.ne, h2⟩
            have hR1 := ok1.2.2.2.1 hx1
            obtain ⟨hnR2, hcomp2⟩ := ok2.2.2.2.2 hx2
            have hncomp_e : e ∉ M.completeEdges X J := fun hce ↦
              hnR2 (hconn_step hR1 hcomp2 (Or.inl hce))
            simp only [Finset.mem_insert, Finset.mem_singleton] at hpe
            by_cases b1 : keptL (M.uEdge X e) ≠ M.satT
            · have htr : edgeTriple e = (M.uSub (keptL (M.uEdge X e)), M.vPrime, M.v) := by
                dsimp only [edgeTriple]
                rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_left hx1, ite_eq_left b1]
              have huS := huSub_E (hstrict_kept b1)
              rcases hpe with rfl | rfl | rfl | rfl <;>
                simp [hfU_v he1, hfU_v he2, hfU_e he, hfV_L he, hfV_R he, htr, hx1, hx2,
                  hE_uv', hE_u'v, huS.2.1, huS.2.2]
            · by_cases b2 : edgeType J (M.uVert X e.1) (M.vEdgeL X e) ≠ M.edgeSig
              · have htr : edgeTriple e = (M.uPrime, M.v, M.v) := by
                  dsimp only [edgeTriple]
                  rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_left hx1, ite_eq_right b1,
                    ite_eq_left b2]
                rcases hpe with rfl | rfl | rfl | rfl
                · exact (b2 hfull).elim
                · simp [hfU_e he, hfV_L he, htr, hE_u'v]
                · simp [hfU_e he, hfV_R he, htr, hE_u'v]
                · simp [hfU_v he2, hfV_R he, htr, hx2, hE_u'v]
              · by_cases b3 : edgeType J (M.uVert X e.2) (M.vEdgeR X e) ≠ M.edgeSig
                · have htr : edgeTriple e = (M.u, M.vPrime, M.vPrime) := by
                    dsimp only [edgeTriple]
                    rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_left hx1, ite_eq_right b1,
                      ite_eq_right b2, ite_eq_left b3]
                  rcases hpe with rfl | rfl | rfl | rfl
                  · simp [hfU_v he1, hfV_L he, htr, hx1, hE_uv']
                  · simp [hfU_e he, hfV_L he, htr, hE_uv']
                  · simp [hfU_e he, hfV_R he, htr, hE_uv']
                  · exact (b3 hfull).elim
                · by_cases b4 : edgeType J (M.uEdge X e) (M.vEdgeL X e) ≠ M.edgeSig ∨
                      missR (M.vEdgeL X e)
                  · have htr : edgeTriple e = (M.uPrime, M.vPrime, M.v) := by
                      dsimp only [edgeTriple]
                      rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_left hx1, ite_eq_right b1,
                        ite_eq_right b2, ite_eq_right b3, ite_eq_left b4]
                    rcases hpe with rfl | rfl | rfl | rfl
                    · simp [hfU_v he1, hfV_L he, htr, hx1, hE_uv']
                    · exfalso; rcases b4 with hnf | hm
                      · exact hnf hfull
                      · exact hnr (Finset.mem_filter.mpr
                          ⟨Finset.mem_biUnion.mpr ⟨e, he, by simp⟩, hfull, hm⟩)
                    · simp [hfU_e he, hfV_R he, htr, hE_u'v]
                    · simp [hfU_v he2, hfV_R he, htr, hx2, hE_u'v]
                  · have htr : edgeTriple e = (M.u, M.vPrime, M.v) := by
                      dsimp only [edgeTriple]
                      rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_left hx1, ite_eq_right b1,
                        ite_eq_right b2, ite_eq_right b3, ite_eq_right b4]
                    push Not at b1 b2 b3 b4
                    rcases hpe with rfl | rfl | rfl | rfl
                    · simp [hfU_v he1, hfV_L he, htr, hx1, hE_uv']
                    · simp [hfU_e he, hfV_L he, htr, hE_uv']
                    · exfalso
                      have hm : missR (M.vEdgeR X e) := by
                        by_contra hnm
                        exact hncomp_e (hedge_not_comp he b1 b2 b4.1 hfull b3 b4.2 hnm)
                      exact hnr (Finset.mem_filter.mpr
                        ⟨Finset.mem_biUnion.mpr ⟨e, he, by simp⟩, hfull, hm⟩)
                    · simp [hfU_v he2, hfV_R he, htr, hx2, hE_u'v]
          · have hx2 : vertImg e.2 = M.u := by by_contra h2; exact hc2 ⟨hx1, h2⟩
            have hx1' : vertImg e.1 = M.uPrime := by
              by_contra h1; exact hc1 ⟨h1, by rw [hx2]; exact M.uv_lt_uPrime.1.ne⟩
            have hR2 := ok2.2.2.2.1 hx2
            obtain ⟨hnR1, hcomp1⟩ := ok1.2.2.2.2 hx1'
            have hncomp_e : e ∉ M.completeEdges X J := fun hce ↦
              hnR1 (hconn_step hR2 hcomp1 (Or.inr hce))
            simp only [Finset.mem_insert, Finset.mem_singleton] at hpe
            by_cases b1 : keptL (M.uEdge X e) ≠ M.satT
            · have htr : edgeTriple e = (M.uSub (keptL (M.uEdge X e)), M.v, M.vPrime) := by
                dsimp only [edgeTriple]
                rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hx1, ite_eq_left b1]
              have huS := huSub_E (hstrict_kept b1)
              rcases hpe with rfl | rfl | rfl | rfl <;>
                simp [hfU_v he1, hfU_v he2, hfU_e he, hfV_L he, hfV_R he, htr, hx1', hx2,
                  hE_uv', hE_u'v, huS.2.1, huS.2.2]
            · by_cases b2 : edgeType J (M.uVert X e.2) (M.vEdgeR X e) ≠ M.edgeSig
              · have htr : edgeTriple e = (M.uPrime, M.v, M.v) := by
                  dsimp only [edgeTriple]
                  rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hx1, ite_eq_right b1,
                    ite_eq_left b2]
                rcases hpe with rfl | rfl | rfl | rfl
                · simp [hfU_v he1, hfV_L he, htr, hx1', hE_u'v]
                · simp [hfU_e he, hfV_L he, htr, hE_u'v]
                · simp [hfU_e he, hfV_R he, htr, hE_u'v]
                · exact (b2 hfull).elim
              · by_cases b3 : edgeType J (M.uVert X e.1) (M.vEdgeL X e) ≠ M.edgeSig
                · have htr : edgeTriple e = (M.u, M.vPrime, M.vPrime) := by
                    dsimp only [edgeTriple]
                    rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hx1, ite_eq_right b1,
                      ite_eq_right b2, ite_eq_left b3]
                  rcases hpe with rfl | rfl | rfl | rfl
                  · exact (b3 hfull).elim
                  · simp [hfU_e he, hfV_L he, htr, hE_uv']
                  · simp [hfU_e he, hfV_R he, htr, hE_uv']
                  · simp [hfU_v he2, hfV_R he, htr, hx2, hE_uv']
                · by_cases b4 : edgeType J (M.uEdge X e) (M.vEdgeR X e) ≠ M.edgeSig ∨
                      missR (M.vEdgeR X e)
                  · have htr : edgeTriple e = (M.uPrime, M.v, M.vPrime) := by
                      dsimp only [edgeTriple]
                      rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hx1, ite_eq_right b1,
                        ite_eq_right b2, ite_eq_right b3, ite_eq_left b4]
                    rcases hpe with rfl | rfl | rfl | rfl
                    · simp [hfU_v he1, hfV_L he, htr, hx1', hE_u'v]
                    · simp [hfU_e he, hfV_L he, htr, hE_u'v]
                    · exfalso; rcases b4 with hnf | hm
                      · exact hnf hfull
                      · exact hnr (Finset.mem_filter.mpr
                          ⟨Finset.mem_biUnion.mpr ⟨e, he, by simp⟩, hfull, hm⟩)
                    · simp [hfU_v he2, hfV_R he, htr, hx2, hE_uv']
                  · have htr : edgeTriple e = (M.u, M.v, M.vPrime) := by
                      dsimp only [edgeTriple]
                      rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hx1, ite_eq_right b1,
                        ite_eq_right b2, ite_eq_right b3, ite_eq_right b4]
                    push Not at b1 b2 b3 b4
                    rcases hpe with rfl | rfl | rfl | rfl
                    · simp [hfU_v he1, hfV_L he, htr, hx1', hE_u'v]
                    · exfalso
                      have hm : missR (M.vEdgeL X e) := by
                        by_contra hnm
                        exact hncomp_e (hedge_not_comp he b1 b3 hfull b4.1 b2 hnm b4.2)
                      exact hnr (Finset.mem_filter.mpr
                        ⟨Finset.mem_biUnion.mpr ⟨e, he, by simp⟩, hfull, hm⟩)
                    · simp [hfU_e he, hfV_R he, htr, hE_uv']
                    · simp [hfU_v he2, hfV_R he, htr, hx2, hE_uv']

/-! ### Exact counting identity and Proposition 6.1 (`iter.tex:8–12, 1350–1397`) -/

private theorem card_powerset_with_full_blocks {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (blk : α → Finset β)
    (hdisj : ∀ a₁ ∈ S, ∀ a₂ ∈ S, a₁ ≠ a₂ → Disjoint (blk a₁) (blk a₂))
    (S' : Finset α) (hS' : S' ⊆ S) :
    ((S.biUnion blk).powerset.filter
      fun A ↦ S.filter (fun a ↦ blk a ⊆ A) = S').card =
    ∏ a ∈ S \ S', (2 ^ (blk a).card - 1) := by
  revert S'
  induction S using Finset.induction_on with
  | empty =>
    intro S' hS'
    rw [Finset.subset_empty.mp hS']
    simp
  | @insert a₀ S ha₀ ih =>
    intro S' hS'
    have hdisjS : ∀ a₁ ∈ S, ∀ a₂ ∈ S, a₁ ≠ a₂ → Disjoint (blk a₁) (blk a₂) := fun a₁ h1 a₂ h2 ↦
      hdisj a₁ (Finset.mem_insert_of_mem h1) a₂ (Finset.mem_insert_of_mem h2)
    have hd₀ : Disjoint (blk a₀) (S.biUnion blk) := Finset.disjoint_right.mpr fun x hx hx0 ↦ by
      obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hx
      exact Finset.disjoint_left.mp
        (hdisj a₀ (Finset.mem_insert_self _ _) a (Finset.mem_insert_of_mem ha)
          fun r ↦ ha₀ (r ▸ ha)) hx0 hxa
    set B₀ := blk a₀
    set BS := S.biUnion blk
    have hflt_eq (A₀ A₁ : Finset β) (h₀ : A₀ ⊆ B₀) (h₁ : A₁ ⊆ BS) :
        (insert a₀ S).filter (fun a ↦ blk a ⊆ A₀ ∪ A₁) =
          (if B₀ ⊆ A₀ then {a₀} else ∅) ∪ S.filter (fun a ↦ blk a ⊆ A₁) := by
      rw [Finset.filter_insert]
      have h0_iff : B₀ ⊆ A₀ ∪ A₁ ↔ B₀ ⊆ A₀ :=
        ⟨fun h x hx ↦ (Finset.mem_union.mp (h hx)).resolve_right fun h' ↦
           Finset.disjoint_left.mp hd₀ hx (h₁ h'),
         fun h ↦ h.trans Finset.subset_union_left⟩
      have hS_congr : S.filter (fun a ↦ blk a ⊆ A₀ ∪ A₁) = S.filter (fun a ↦ blk a ⊆ A₁) :=
        Finset.filter_congr fun a ha ↦
          ⟨fun h x hx ↦ (Finset.mem_union.mp (h hx)).resolve_left fun h' ↦
             Finset.disjoint_right.mp hd₀ (Finset.mem_biUnion.mpr ⟨a, ha, hx⟩) (h₀ h'),
           fun h ↦ h.trans Finset.subset_union_right⟩
      rw [hS_congr]
      by_cases h : B₀ ⊆ A₀
      · rw [ite_eq_left (h0_iff.mpr h), ite_eq_left h, Finset.singleton_union]
      · rw [ite_eq_right (h0_iff.not.mpr h), ite_eq_right h, Finset.empty_union]
    let L0 : Finset (Finset β) :=
      if a₀ ∈ S' then {B₀} else B₀.powerset.erase B₀
    let LS : Finset (Finset β) :=
      BS.powerset.filter fun A₁ ↦ S.filter (fun a ↦ blk a ⊆ A₁) = S'.erase a₀
    have hbij : ((insert a₀ S).biUnion blk).powerset.filter
        (fun A ↦ (insert a₀ S).filter (fun a ↦ blk a ⊆ A) = S') =
        (L0 ×ˢ LS).image (fun p ↦ p.1 ∪ p.2) := by
      ext A
      simp only [Finset.biUnion_insert, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image,
        Finset.mem_product]
      constructor
      · rintro ⟨hA, heq⟩
        refine ⟨(A ∩ B₀, A ∩ BS), ⟨?_, ?_⟩, ?_⟩
        · have hsub : A ∩ B₀ ⊆ B₀ := Finset.inter_subset_right
          have hmem_iff : a₀ ∈ S' ↔ B₀ ⊆ A ∩ B₀ := by
            rw [← heq, Finset.mem_filter]
            exact ⟨fun ⟨_, h⟩ x hx ↦ Finset.mem_inter.mpr ⟨h hx, hx⟩,
              fun h ↦ ⟨Finset.mem_insert_self _ _, h.trans Finset.inter_subset_left⟩⟩
          by_cases ha' : a₀ ∈ S'
          · simp [L0, ha', Finset.Subset.antisymm hsub (hmem_iff.mp ha')]
          · simp only [L0, ite_eq_right ha', Finset.mem_erase, Finset.mem_powerset]
            exact ⟨fun r ↦ ha' (hmem_iff.mpr r.symm.subset), hsub⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
          rw [← heq]
          ext a
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert]
          refine ⟨fun ⟨ha, h⟩ ↦ ⟨fun r ↦ ha₀ (r ▸ ha), Or.inr ha,
            h.trans Finset.inter_subset_left⟩,
            fun ⟨hne, ha, h⟩ ↦ ⟨ha.resolve_left hne, fun x hx ↦
              Finset.mem_inter.mpr ⟨h hx, Finset.mem_biUnion.mpr ⟨a, ha.resolve_left hne, hx⟩⟩⟩⟩
        · rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hA]
      · rintro ⟨⟨A₀, A₁⟩, ⟨h0, h1⟩, rfl⟩
        obtain ⟨h1p, h1eq⟩ := Finset.mem_filter.mp h1
        have h1s := Finset.mem_powerset.mp h1p
        have h0s : A₀ ⊆ B₀ := by
          dsimp [L0] at h0; split_ifs at h0
          · rw [Finset.mem_singleton.mp h0]
          · exact Finset.mem_powerset.mp (Finset.mem_erase.mp h0).2
        refine ⟨Finset.union_subset_union h0s h1s, ?_⟩
        rw [hflt_eq A₀ A₁ h0s h1s, h1eq]
        by_cases ha' : a₀ ∈ S'
        · simp only [L0, ite_eq_left ha', Finset.mem_singleton] at h0
          subst h0; simp [Finset.insert_erase ha']
        · simp only [L0, ite_eq_right ha', Finset.mem_erase] at h0
          have hns : ¬ B₀ ⊆ A₀ := fun h ↦ h0.1 (Finset.Subset.antisymm h0s h)
          simp [hns, Finset.erase_eq_of_notMem ha']
    have hinj : Set.InjOn (fun p : Finset β × Finset β ↦ p.1 ∪ p.2) (L0 ×ˢ LS : Finset _) := by
      rintro ⟨A₀, A₁⟩ hA ⟨C₀, C₁⟩ hC heq
      have sA0 : A₀ ⊆ B₀ := by
        have h := (Finset.mem_product.mp hA).1; dsimp [L0] at h; split_ifs at h
        · rw [Finset.mem_singleton.mp h]
        · exact Finset.mem_powerset.mp (Finset.mem_erase.mp h).2
      have sC0 : C₀ ⊆ B₀ := by
        have h := (Finset.mem_product.mp hC).1; dsimp [L0] at h; split_ifs at h
        · rw [Finset.mem_singleton.mp h]
        · exact Finset.mem_powerset.mp (Finset.mem_erase.mp h).2
      have sA1 := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hA).2).1
      have sC1 := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hC).2).1
      have e0 : A₀ = C₀ := by
        have h := congrArg (· ∩ B₀) heq
        dsimp at h
        have i1 : (A₀ ∪ A₁) ∩ B₀ = A₀ := by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr sA0,
            Finset.disjoint_iff_inter_eq_empty.mp (hd₀.symm.mono_left sA1), Finset.union_empty]
        have i2 : (C₀ ∪ C₁) ∩ B₀ = C₀ := by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr sC0,
            Finset.disjoint_iff_inter_eq_empty.mp (hd₀.symm.mono_left sC1), Finset.union_empty]
        rwa [i1, i2] at h
      have e1 : A₁ = C₁ := by
        have h := congrArg (· ∩ BS) heq
        dsimp at h
        have i1 : (A₀ ∪ A₁) ∩ BS = A₁ := by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr sA1,
            Finset.disjoint_iff_inter_eq_empty.mp (hd₀.mono_left sA0), Finset.empty_union]
        have i2 : (C₀ ∪ C₁) ∩ BS = C₁ := by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr sC1,
            Finset.disjoint_iff_inter_eq_empty.mp (hd₀.mono_left sC0), Finset.empty_union]
        rwa [i1, i2] at h
      exact Prod.ext e0 e1
    have hS'_er : S'.erase a₀ ⊆ S := fun x hx ↦
      (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hx).2)).resolve_left
        (Finset.mem_erase.mp hx).1
    have hsdiff_er : S \ S'.erase a₀ = S \ S' := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
      exact ⟨fun ⟨hx, hn⟩ ↦ ⟨hx, fun hx' ↦ hn ⟨fun r ↦ ha₀ (r ▸ hx), hx'⟩⟩,
        fun ⟨hx, hn⟩ ↦ ⟨hx, fun h ↦ hn h.2⟩⟩
    rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_product,
      show LS.card = ∏ a ∈ S \ S', (2 ^ (blk a).card - 1) by
        dsimp [LS]; rw [ih hdisjS _ hS'_er, hsdiff_er]]
    by_cases ha' : a₀ ∈ S'
    · have hsd : insert a₀ S \ S' = S \ S' := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨fun ⟨h, hn⟩ ↦ ⟨h.resolve_left fun r ↦ hn (r ▸ ha'), hn⟩,
          fun ⟨h, hn⟩ ↦ ⟨Or.inr h, hn⟩⟩
      simp [L0, ha', hsd]
    · have hsd : insert a₀ S \ S' = insert a₀ (S \ S') := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨fun ⟨h, hn⟩ ↦ h.elim Or.inl fun hS ↦ Or.inr ⟨hS, hn⟩,
          fun h ↦ h.elim (fun r ↦ ⟨Or.inl r, r ▸ ha'⟩) fun ⟨hS, hn⟩ ↦ ⟨Or.inr hS, hn⟩⟩
      have hc0 : (B₀.powerset.erase B₀).card = 2 ^ B₀.card - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr Finset.Subset.rfl),
          Finset.card_powerset]
      simp [L0, B₀, ha', hc0, hsd, Finset.prod_insert (show a₀ ∉ S \ S' by simp [ha₀])]

/-- Exact identity relating `ustconProb φ η X` and `uniformReliability Q (M.graphCoding X)` when
all critical models of `Q` are iterable (`iter.tex:1352–1392`). -/
theorem CriticalModel.ustconProb_eq_uniformReliability {Q : Query σ} (hQ : Q.IsHomClosed)
    (hall : ∀ M' : CriticalModel Q, M'.IsIterable) (M : CriticalModel Q)
    (X : ProbUSTCONInput) :
    let Θ := Q.criticalWeight
    let kV := Θ * (M.tau - 1)
    let kE := Θ * (4 + (M.tau - 1) + 2 * (M.omega - 1))
    let phi : ℚ := (1 / 2 : ℚ) ^ kV
    let eta : ℚ := (1 / 2 : ℚ) ^ kE
    ustconProb phi eta X =
      (uniformReliability Q (M.graphCoding X) : ℚ) /
        (2 : ℚ) ^ ((M.iterActiveFacts X).card + kV) := by
  intro Θ kV kE phi eta
  classical
  have hξ := criticalExtraWeight_eq_zero_of_forall_iterable hQ M hall
  obtain ⟨hd_FA, hd_VE, hd_VV, hd_EE, hcV, hcE, hcAct⟩ := M.graphCoding_disjoint_cards hξ X
  set Wr := X.G.W.erase X.r
  set BV := Wr.biUnion (M.iterVertexFacts X)
  set BE := X.G.F.biUnion (M.iterEdgeFacts X)
  set Fix := M.iterFixedFacts X
  -- Step 1: `uniformReliability Q (M.graphCoding X)` counts `(AV, AE) ∈ BV.powerset × BE.powerset`
  -- such that `Fix ∪ AV ∪ AE` is good.
  have hrel_eq : uniformReliability Q (M.graphCoding X) =
      ((BV.powerset ×ˢ BE.powerset).filter
        fun p ↦ graphConn (insert X.r (Wr.filter fun a ↦ M.iterVertexFacts X a ⊆ p.1))
          (X.G.F.filter fun e ↦ M.iterEdgeFacts X e ⊆ p.2) X.r X.s).card := by
    let mkJ (p : DBInstance σ × DBInstance σ) : DBInstance σ := Fix ∪ (p.1 ∪ p.2)
    have hflt : (M.graphCoding X).powerset.filter (fun J ↦ Q J) =
        ((BV.powerset ×ˢ BE.powerset).filter
          fun p ↦ graphConn (insert X.r (Wr.filter fun a ↦ M.iterVertexFacts X a ⊆ p.1))
            (X.G.F.filter fun e ↦ M.iterEdgeFacts X e ⊆ p.2) X.r X.s).image mkJ := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image, Finset.mem_product]
      have hcv (AV AE : DBInstance σ) (hAV : AV ⊆ BV) (hAE : AE ⊆ BE) :
          M.completeVerts X (Fix ∪ (AV ∪ AE)) =
            insert X.r (Wr.filter fun a ↦ M.iterVertexFacts X a ⊆ AV) ∧
          M.completeEdges X (Fix ∪ (AV ∪ AE)) =
            X.G.F.filter fun e ↦ M.iterEdgeFacts X e ⊆ AE := by
        refine ⟨congrArg (insert X.r) (Finset.filter_congr fun a ha ↦
          ⟨fun h F hF ↦ ?_, fun h ↦ h.trans (Finset.subset_union_left.trans
            Finset.subset_union_right)⟩),
          Finset.filter_congr fun e he ↦
          ⟨fun h F hF ↦ ?_, fun h ↦ h.trans (Finset.subset_union_right.trans
            Finset.subset_union_right)⟩⟩
        · have hBV : F ∈ BV := Finset.mem_biUnion.mpr ⟨a, ha, hF⟩
          rcases Finset.mem_union.mp (h hF) with hFx | hAct
          · exact (Finset.disjoint_left.mp hd_FA hFx (Finset.mem_union_left _ hBV)).elim
          · exact (Finset.mem_union.mp hAct).resolve_right fun h2 ↦
              Finset.disjoint_left.mp hd_VE hBV (hAE h2)
        · have hBE : F ∈ BE := Finset.mem_biUnion.mpr ⟨e, he, hF⟩
          rcases Finset.mem_union.mp (h hF) with hFx | hAct
          · exact (Finset.disjoint_left.mp hd_FA hFx (Finset.mem_union_right _ hBE)).elim
          · exact (Finset.mem_union.mp hAct).resolve_left fun h1 ↦
              Finset.disjoint_right.mp hd_VE hBE (hAV h1)
      constructor
      · rintro ⟨hJG, hQJ⟩
        have hFix : Fix ⊆ J := by
          by_contra hn; exact M.not_query_of_isIllFormedIter hQ hall X hJG hn hQJ
        have hgood : M.IsGoodIter X J := by
          by_contra hb; exact M.not_query_of_isBadIter hQ hξ hJG hb hQJ
        have hdecomp : mkJ (J ∩ BV, J ∩ BE) = J := by
          dsimp [mkJ]
          rw [← Finset.inter_union_distrib_left]
          refine Finset.Subset.antisymm
            (Finset.union_subset hFix Finset.inter_subset_left) fun F hFJ ↦ ?_
          have h0 := hJG hFJ; rw [M.graphCoding_eq_partition X] at h0
          rcases Finset.mem_union.mp h0 with h1 | h2
          · exact Finset.mem_union_left _ h1
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hFJ, h2⟩)
        refine ⟨(J ∩ BV, J ∩ BE), ⟨⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, ?_⟩,
          hdecomp⟩
        obtain ⟨e1, e2⟩ := hcv (J ∩ BV) (J ∩ BE) Finset.inter_subset_right
          Finset.inter_subset_right
        rw [← e1, ← e2]; change M.IsGoodIter X (mkJ (J ∩ BV, J ∩ BE)); rwa [hdecomp]
      · rintro ⟨⟨AV, AE⟩, ⟨⟨hAV, hAE⟩, hconn⟩, rfl⟩
        have hsub : mkJ (AV, AE) ⊆ M.graphCoding X := by
          rw [M.graphCoding_eq_partition X]
          exact Finset.union_subset_union Finset.Subset.rfl (Finset.union_subset_union hAV hAE)
        obtain ⟨e1, e2⟩ := hcv AV AE hAV hAE
        exact ⟨hsub, M.query_of_isGoodIter hQ hall ⟨hsub, Finset.subset_union_left⟩
          (by rw [M.isGoodIter_iff]; dsimp [mkJ]; rwa [e1, e2])⟩
    have hinj : Set.InjOn mkJ ((BV.powerset ×ˢ BE.powerset).filter
        fun p ↦ graphConn (insert X.r (Wr.filter fun a ↦ M.iterVertexFacts X a ⊆ p.1))
          (X.G.F.filter fun e ↦ M.iterEdgeFacts X e ⊆ p.2) X.r X.s) := by
      rintro ⟨A₁, E₁⟩ h1 ⟨A₂, E₂⟩ h2 heq
      obtain ⟨sA1, sE1⟩ := Finset.mem_product.mp (Finset.mem_filter.mp h1).1
      obtain ⟨sA2, sE2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp h2).1
      rw [Finset.mem_powerset] at sA1 sE1 sA2 sE2
      have hd_FA' : Disjoint Fix (BV ∪ BE) := hd_FA
      have iV (A E : DBInstance σ) (sA : A ⊆ BV) (sE : E ⊆ BE) : mkJ (A, E) ∩ BV = A := by
        dsimp [mkJ]
        rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (hd_FA'.mono_right Finset.subset_union_left),
          Finset.inter_eq_left.mpr sA,
          Finset.disjoint_iff_inter_eq_empty.mp (hd_VE.symm.mono_left sE),
          Finset.empty_union, Finset.union_empty]
      have iE (A E : DBInstance σ) (sA : A ⊆ BV) (sE : E ⊆ BE) : mkJ (A, E) ∩ BE = E := by
        dsimp [mkJ]
        rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (hd_FA'.mono_right Finset.subset_union_right),
          Finset.disjoint_iff_inter_eq_empty.mp (hd_VE.mono_left sA),
          Finset.inter_eq_left.mpr sE, Finset.empty_union, Finset.empty_union]
      exact Prod.ext (by rw [← iV A₁ E₁ sA1 sE1, ← iV A₂ E₂ sA2 sE2, heq])
        (by rw [← iE A₁ E₁ sA1 sE1, ← iE A₂ E₂ sA2 sE2, heq])
    rw [uniformReliability_eq_card_filter, hflt, Finset.card_image_of_injOn hinj]
  -- Step 2: group by `(V₀, E') ∈ Wr.powerset × X.G.F.powerset` using
  -- `card_powerset_with_full_blocks`.
  have hgroup : (((BV.powerset ×ˢ BE.powerset).filter
        fun p ↦ graphConn (insert X.r (Wr.filter fun a ↦ M.iterVertexFacts X a ⊆ p.1))
          (X.G.F.filter fun e ↦ M.iterEdgeFacts X e ⊆ p.2) X.r X.s).card : ℚ) =
      ∑ V₀ ∈ Wr.powerset, ∑ E' ∈ X.G.F.powerset,
        if graphConn (insert X.r V₀) E' X.r X.s then
          ((2 : ℚ) ^ kV - 1) ^ (Wr \ V₀).card * ((2 : ℚ) ^ kE - 1) ^ (X.G.F \ E').card
        else 0 := by
    let goodP : Finset (Finset ℕ × Finset (ℕ × ℕ)) :=
      (Wr.powerset ×ˢ X.G.F.powerset).filter fun q ↦ graphConn (insert X.r q.1) q.2 X.r X.s
    let fib (q : Finset ℕ × Finset (ℕ × ℕ)) :=
      (BV.powerset.filter fun A ↦ Wr.filter (fun a ↦ M.iterVertexFacts X a ⊆ A) = q.1) ×ˢ
      (BE.powerset.filter fun E ↦ X.G.F.filter (fun e ↦ M.iterEdgeFacts X e ⊆ E) = q.2)
    have hbi : ((BV.powerset ×ˢ BE.powerset).filter
        fun p ↦ graphConn (insert X.r (Wr.filter fun a ↦ M.iterVertexFacts X a ⊆ p.1))
          (X.G.F.filter fun e ↦ M.iterEdgeFacts X e ⊆ p.2) X.r X.s) =
        goodP.biUnion fib := by
      ext ⟨A, E⟩
      simp only [goodP, fib, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
        Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hA, hE⟩, hc⟩
        exact ⟨(_, _), ⟨⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩, hc⟩,
          ⟨hA, rfl⟩, ⟨hE, rfl⟩⟩
      · rintro ⟨⟨V₀, E'⟩, ⟨_, hc⟩, ⟨hA, rfl⟩, ⟨hE, rfl⟩⟩
        exact ⟨⟨hA, hE⟩, hc⟩
    have hfib_card {q : Finset ℕ × Finset (ℕ × ℕ)} (hq : q ∈ Wr.powerset ×ˢ X.G.F.powerset) :
        ((fib q).card : ℚ) =
          ((2 : ℚ) ^ kV - 1) ^ (Wr \ q.1).card * ((2 : ℚ) ^ kE - 1) ^ (X.G.F \ q.2).card := by
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
      rw [Finset.mem_powerset] at hq1 hq2
      have c1 := card_powerset_with_full_blocks Wr (M.iterVertexFacts X) hd_VV q.1 hq1
      have c2 := card_powerset_with_full_blocks X.G.F (M.iterEdgeFacts X) hd_EE q.2 hq2
      have p1 : (∏ a ∈ Wr \ q.1, (2 ^ (M.iterVertexFacts X a).card - 1) : ℕ) =
          (2 ^ kV - 1) ^ (Wr \ q.1).card := by
        rw [Finset.prod_congr rfl fun a ha ↦ by rw [hcV a (Finset.mem_sdiff.mp ha).1],
          Finset.prod_const]
      have p2 : (∏ e ∈ X.G.F \ q.2, (2 ^ (M.iterEdgeFacts X e).card - 1) : ℕ) =
          (2 ^ kE - 1) ^ (X.G.F \ q.2).card := by
        rw [Finset.prod_congr rfl fun e he ↦ by rw [hcE e (Finset.mem_sdiff.mp he).1],
          Finset.prod_const]
      have hcast (k : ℕ) : ((2 ^ k - 1 : ℕ) : ℚ) = (2 : ℚ) ^ k - 1 := by
        rw [Nat.cast_sub (Nat.one_le_two_pow)]; simp
      dsimp [fib]
      rw [Finset.card_product, c1, c2, p1, p2]
      push_cast [hcast kV, hcast kE]
      rfl
    rw [hbi, Finset.card_biUnion fun q₁ _ q₂ _ hne ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦
      hne (Prod.ext ((Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2)
        ((Finset.mem_filter.mp (Finset.mem_product.mp h1).2).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_product.mp h2).2).2))]
    push_cast
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun V₀ hV₀ ↦ Finset.sum_congr rfl fun E' hE' ↦ ?_
    split_ifs with hc
    · exact hfib_card (Finset.mem_product.mpr ⟨hV₀, hE'⟩)
    · rfl
  -- Step 3: divide by `2 ^ (|iterActiveFacts X| + kV)` and match `ustconProb phi eta X`.
  have hpow_split : (2 : ℚ) ^ ((M.iterActiveFacts X).card + kV) =
      (2 : ℚ) ^ kV * ((2 : ℚ) ^ kV) ^ Wr.card * ((2 : ℚ) ^ kE) ^ X.G.F.card := by
    rw [hcAct, show Wr.card = X.G.W.card - 1 from Finset.card_erase_of_mem X.r_mem,
      ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1; ring
  have hterm (V₀ : Finset ℕ) (hV₀ : V₀ ⊆ Wr) (E' : Finset (ℕ × ℕ)) (hE' : E' ⊆ X.G.F) :
      ((2 : ℚ) ^ kV - 1) ^ (Wr \ V₀).card * ((2 : ℚ) ^ kE - 1) ^ (X.G.F \ E').card /
        ((2 : ℚ) ^ kV * ((2 : ℚ) ^ kV) ^ Wr.card * ((2 : ℚ) ^ kE) ^ X.G.F.card) =
      phi ^ (insert X.r V₀).card * (1 - phi) ^ (X.G.W.card - (insert X.r V₀).card) *
        (eta ^ E'.card * (1 - eta) ^ (X.G.F.card - E'.card)) := by
    have hr_nV : X.r ∉ V₀ := fun h ↦ (Finset.mem_erase.mp (hV₀ h)).1 rfl
    have hc_ins : (insert X.r V₀).card = V₀.card + 1 := Finset.card_insert_of_notMem hr_nV
    have hc_Wr : Wr.card + 1 = X.G.W.card := Finset.card_erase_add_one X.r_mem
    have hsV : (Wr \ V₀).card = X.G.W.card - (insert X.r V₀).card := by
      rw [Finset.card_sdiff_of_subset hV₀, hc_ins]; have := Finset.card_le_card hV₀; omega
    have hsE : (X.G.F \ E').card = X.G.F.card - E'.card := Finset.card_sdiff_of_subset hE'
    have hV_split : ((2 : ℚ) ^ kV) ^ Wr.card =
        ((2 : ℚ) ^ kV) ^ V₀.card * ((2 : ℚ) ^ kV) ^ (Wr \ V₀).card := by
      rw [← pow_add, Finset.card_sdiff_of_subset hV₀,
        Nat.add_sub_of_le (Finset.card_le_card hV₀)]
    have hE_split : ((2 : ℚ) ^ kE) ^ X.G.F.card =
        ((2 : ℚ) ^ kE) ^ E'.card * ((2 : ℚ) ^ kE) ^ (X.G.F \ E').card := by
      rw [← pow_add, Finset.card_sdiff_of_subset hE',
        Nat.add_sub_of_le (Finset.card_le_card hE')]
    have h1sub (k m : ℕ) : (1 - (1 / 2 : ℚ) ^ k) ^ m =
        ((2 : ℚ) ^ k - 1) ^ m / ((2 : ℚ) ^ k) ^ m := by
      rw [← div_pow]; congr 1
      have hne : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      rw [sub_div, div_self hne, one_div, inv_pow, one_div]
    have hphi_p (m : ℕ) : ((1 / 2 : ℚ) ^ kV) ^ m = 1 / ((2 : ℚ) ^ kV) ^ m := by
      rw [one_div, inv_pow, inv_pow, one_div]
    have heta_p (m : ℕ) : ((1 / 2 : ℚ) ^ kE) ^ m = 1 / ((2 : ℚ) ^ kE) ^ m := by
      rw [one_div, inv_pow, inv_pow, one_div]
    dsimp only [phi, eta]
    rw [← hsV, ← hsE, hc_ins, hphi_p, heta_p, h1sub kV, h1sub kE, hV_split, hE_split, pow_succ]
    ring
  rw [hrel_eq, hgroup, hpow_split, Finset.sum_div]
  simp_rw [Finset.sum_div]
  rw [ustconProb_eq_sum_erase_source]
  refine Finset.sum_congr rfl fun V₀ hV₀ ↦ Finset.sum_congr rfl fun E' hE' ↦ ?_
  split_ifs with hc
  · exact (hterm V₀ (Finset.mem_powerset.mp hV₀) E' (Finset.mem_powerset.mp hE')).symm
  · simp

/-- Batch counting reduction from `SharpTwoSAT` to `uniformReliability Q` in the iterable case
(**Proposition 6.1**, `iter.tex:8–12, 1350–1397`). -/
theorem batchReducible_sharpTwoSAT_uniformReliability_of_forall_iterable {Q : Query σ} [Finite σ]
    (hQ : Q.IsHomClosed) (M : CriticalModel Q) (hall : ∀ M' : CriticalModel Q, M'.IsIterable) :
    PolyTimeBatchReducible encCNF encNat (encDBInstance σ) encNat Nat.size
      SharpTwoSAT (uniformReliability Q) := by
  have hξ := criticalExtraWeight_eq_zero_of_forall_iterable hQ M hall
  let Θ := Q.criticalWeight
  let kV := Θ * (M.tau - 1)
  let kE := Θ * (4 + (M.tau - 1) + 2 * (M.omega - 1))
  let phi : ℚ := (1 / 2 : ℚ) ^ kV
  let eta : ℚ := (1 / 2 : ℚ) ^ kE
  have hΘ_pos : 0 < Θ := M.weight_pos
  have hkE_pos : 0 < kE := Nat.mul_pos hΘ_pos (by omega)
  have hphi0 : 0 < phi := by positivity
  have hphi1 : phi ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have heta0 : 0 < eta := by positivity
  have heta1 : eta < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hkE_pos.ne'
  -- Single-query polynomial-time batch reduction from `ustconProb phi eta` to
  -- `uniformReliability Q`.
  let expOf (X : ProbUSTCONInput) : ℕ :=
    (X.G.W.card - 1) * kV + X.G.F.card * kE + kV
  let bound (X : ProbUSTCONInput) : ℕ := (M.graphCoding X).card + 1
  let recover (p : ProbUSTCONInput × ℕ) : ℚ := (p.2 : ℚ) / (2 : ℚ) ^ expOf p.1
  have hG : ComputableInPolyTime (fun X : ProbUSTCONInput ↦ X.G) encProbUSTCON
      encFinSimpleGraph :=
    ((ComputableInPolyTime.fst encFinSimpleGraph (encPair encNat encNat)).comp
      ((ComputableInPolyTime.id' (encIn := encProbUSTCON)).of_enc_eq fun _ ↦ rfl)).of_enc_eq
      fun _ ↦ rfl
  have hcW : ComputableInPolyTime (fun X : ProbUSTCONInput ↦ X.G.W.card) encProbUSTCON encUnary :=
    ((ComputableInPolyTime.length encNat).comp
      (computableInPolyTime_graphVertices.comp hG)).of_enc_eq fun _ ↦ by simp
  have hcF : ComputableInPolyTime (fun X : ProbUSTCONInput ↦ X.G.F.card) encProbUSTCON encUnary :=
    ((ComputableInPolyTime.length (encPair encNat encNat)).comp
      (computableInPolyTime_graphEdges.comp hG)).of_enc_eq fun _ ↦ by simp
  have hexp : ComputableInPolyTime expOf encProbUSTCON encUnary :=
    (ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const (encOut := encUnary) kV).prod
          (ComputableInPolyTime.unary_sub.comp
            (hcW.prod (ComputableInPolyTime.const (encOut := encUnary) 1))))).prod
       (ComputableInPolyTime.unary_add.comp
         ((ComputableInPolyTime.unary_mul.comp
           ((ComputableInPolyTime.const (encOut := encUnary) kE).prod hcF)).prod
          (ComputableInPolyTime.const (encOut := encUnary) kV))))).of_enc_eq
      fun X ↦ congrArg encUnary (by dsimp [expOf]; ring)
  have hbound : ComputableInPolyTime bound encProbUSTCON encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((computableInPolyTime_instanceCard.comp M.computableInPolyTime_graphCoding).prod
        (ComputableInPolyTime.const (encOut := encUnary) 1))
  have hrecover : ComputableInPolyTime recover (encPair encProbUSTCON encNat) encRat :=
    ComputableInPolyTime.rat_div'
      (ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.snd encProbUSTCON encNat))
      (ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const (encOut := encRat) (2 : ℚ))
        (hexp.comp (ComputableInPolyTime.fst encProbUSTCON encNat)))
  have hred : PolyTimeBatchReducible encProbUSTCON encRat (encDBInstance σ) encNat Nat.size
      (ustconProb phi eta) (uniformReliability Q) :=
    PolyTimeBatchReducible.of_single 0 M.graphCoding bound recover
      M.computableInPolyTime_graphCoding hbound hrecover
      (fun X ↦ (Nat.size_le.mpr ((uniformReliability_le_two_pow Q _).trans_lt
        (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)))))
      (fun X ↦ by
        have hact := (M.graphCoding_disjoint_cards hξ X).2.2.2.2.2.2
        have hexp_eq : expOf X = (M.iterActiveFacts X).card + kV := by
          dsimp [expOf, kV, kE, Θ]; rw [hact]
        dsimp [recover, phi, eta, kV, kE, Θ]
        rw [hexp_eq]
        exact (M.ustconProb_eq_uniformReliability hQ hall X).symm)
  exact (batchReducible_sharpTwoSAT_ustconProb hphi0 hphi1 heta0 heta1.le (Or.inr heta1)).trans hred

/-- **Proposition 6.1** (`\label{prp:ustcon}`, `iter.tex:8–12, 1350–1397`): if `Q` is a
homomorphism-closed Boolean graph query over a finite signature `σ`, has a critical model, and all
critical models of `Q` are iterable, then the uniform reliability problem for `Q` is `#P`-hard
(`CountingTuringHard`). Proved solely under standard Lean axioms. -/
theorem uniformReliability_sharpPHard_of_forall_iterable {Q : Query σ} [Finite σ]
    (hQ : Q.IsHomClosed) (M : CriticalModel Q) (hall : ∀ M' : CriticalModel Q, M'.IsIterable) :
    CountingTuringHard (encDBInstance σ) (uniformReliability Q) :=
  countingTuringHard_of_batch_sharpTwoSAT
    (batchReducible_sharpTwoSAT_uniformReliability_of_forall_iterable hQ M hall)


end Iterable

end Papers.arxiv_2209_11177
