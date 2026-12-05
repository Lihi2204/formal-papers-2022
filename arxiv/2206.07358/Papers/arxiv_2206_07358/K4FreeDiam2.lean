module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Krithika, Roohani Sharma, Prafullkumar
   Tale, "The Complexity of Contracting Bipartite Graphs into Small Cycles", arXiv:2206.07358,
   https://arxiv.org/abs/2206.07358, DOI: https://doi.org/10.46298/dmtcs.14658. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07358.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Tactic.FinCases

/-!
# C₄- and K_{p,q}-Contractibility on K₄-Free Diameter-2 Graphs (Section 5, Theorem 3)

Formalizes Section 5 ( and ), proving
Theorem 3 and the concluding Remark (`main-arXiv.tex:658`) of
Krithika, Sharma, and Tale (`arXiv:2206.07358`): `C_4`-Contractibility—and more generally
`K_{p,q}`-Contractibility for all `p, q ≥ 2`—is `NP`-complete on `K_4`-free graphs of diameter `2`.

## Main definitions

* `Papers.arxiv_2206_07358.K4FreeSideVert`, `Papers.arxiv_2206_07358.K4FreeVert`,
  `Papers.arxiv_2206_07358.k4FreeGraph`: the `K_4`-free diameter-`2` reduction graph `G` with
  vertex tripartition `{X, S^+, S^-}` (for `p = q = 2`, the exact Section 5.1 graph; for general
  `p, q ≥ 2`, the blown-up graph of the Remark at `main-arXiv.tex:658`).
* `Papers.arxiv_2206_07358.toK4FreeDiam2`, `Papers.arxiv_2206_07358.toK4FreeDiam2C4`:
  polynomial-time reductions `CNF ℕ → Graph`.

## Main results

* `Papers.arxiv_2206_07358.cliqueFree_four_k4FreeGraph`,
  `Papers.arxiv_2206_07358.ediam_k4FreeGraph_eq_two`,
  `Papers.arxiv_2206_07358.diam_k4FreeGraph_eq_two`: `G` is `K_4`-free and has diameter `2`
  (`main-arXiv.tex:643`).
* `Papers.arxiv_2206_07358.k4FreeGraph_contractible_iff_posNAESat`,
  `Papers.arxiv_2206_07358.k4FreeC4Graph_contractible_iff_posNAESat`: exact reduction equivalence
  (`main-arXiv.tex:643-658`).
* `Papers.arxiv_2206_07358.k4Free_diam2_c4_contractibility_npComplete`,
  `Papers.arxiv_2206_07358.k4Free_diam2_c4_contractibility_promise_npHard`: Theorem 3.
* `Papers.arxiv_2206_07358.k4Free_diam2_biclique_contractibility_npComplete`,
  `Papers.arxiv_2206_07358.k4Free_diam2_biclique_contractibility_promise_npHard`: Remark
  generalization to `K_{p,q}` for all `p, q ≥ 2` (`main-arXiv.tex:658`).
-/

public section

namespace Papers.arxiv_2206_07358

open PaperLib.SimpleGraph PaperLib.Computability _root_.SimpleGraph Cslib.Complexity Cslib.Logic.PL
  Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Construction and Graph-Class Properties of `G` (Section 5.1) -/

/-- Vertices within one side `S^+` or `S^-` of the Section 5.1 construction
(`main-arXiv.tex:635-641, 658`): anchor `t` (resp. `f`), `r = p - 1` (resp. `q - 1`) extra base
vertices (`t'` when `p = 2`, resp. `f'` when `q = 2`), and clause twin pairs `c^±_j, b^±_j`. -/
inductive K4FreeSideVert (r M : ℕ) : Type
  /-- Anchor base vertex (`t ∈ S^+` or `f ∈ S^-`). -/
  | anchor
  /-- Extra base vertex (`t' ∈ S^+` or `f' ∈ S^-`, plus `p - 2` / `q - 2` blow-up vertices). -/
  | extra (a : Fin r)
  /-- First clause vertex (`c^+_j ∈ S^+` or `c^-_j ∈ S^-`). -/
  | c (j : Fin M)
  /-- Second clause vertex (`b^+_j ∈ S^+` or `b^-_j ∈ S^-`). -/
  | b (j : Fin M)
  deriving DecidableEq, Fintype

/-- Vertex set `X ⊔ S^+ ⊔ S^-` of the Section 5.1 graph `G` (`main-arXiv.tex:634-641, 658`). -/
inductive K4FreeVert (p q N M : ℕ) : Type
  /-- Variable vertex `x_i ∈ X` (`i ∈ [N]`). -/
  | x (i : Fin N)
  /-- Positive-side vertex in `S^+`. -/
  | sPlus (u : K4FreeSideVert (p - 1) M)
  /-- Negative-side vertex in `S^-`. -/
  | sMinus (v : K4FreeSideVert (q - 1) M)
  deriving DecidableEq, Fintype

private def k4FreeSideHit {N M r : ℕ} (app : Fin N → Fin M → Prop) (i : Fin N) :
    K4FreeSideVert r M → Prop
  | .anchor => True
  | .extra _ => False
  | .c j => app i j
  | .b j => app i j

private def k4FreeHalf {N M : ℕ} (p q : ℕ) (app : Fin N → Fin M → Prop) :
    K4FreeVert p q N M → K4FreeVert p q N M → Prop
  | .sPlus _, .sMinus _ => True
  | .x i, .sPlus u => k4FreeSideHit app i u
  | .x i, .sMinus v => k4FreeSideHit app i v
  | _, _ => False

/-- The `K_4`-free diameter-`2` graph `G` constructed from `app` for target `K_{p,q}` (Section 5.1,
`main-arXiv.tex:634-641, 658`; for `p = q = 2`, the exact `C_4` reduction graph). -/
def k4FreeGraph {N M : ℕ} (p q : ℕ) (app : Fin N → Fin M → Prop) :
    _root_.SimpleGraph (K4FreeVert p q N M) :=
  _root_.SimpleGraph.fromRel (k4FreeHalf p q app)

private lemma k4FreeAdj_iff {N M p q : ℕ} {app : Fin N → Fin M → Prop}
    {u v : K4FreeVert p q N M} :
    (k4FreeGraph p q app).Adj u v ↔ k4FreeHalf p q app u v ∨ k4FreeHalf p q app v u := by
  change u ≠ v ∧ (k4FreeHalf p q app u v ∨ k4FreeHalf p q app v u) ↔ _
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  rcases h with h | h <;> cases u <;> simp [k4FreeHalf] at h

/-- `k4FreeGraph p q app` is `3`-colorable (via partition `{X, S^+, S^-}`), hence `K_4`-free
(`main-arXiv.tex:643`). -/
theorem cliqueFree_four_k4FreeGraph {N M : ℕ} (p q : ℕ) (app : Fin N → Fin M → Prop) :
    (k4FreeGraph p q app).CliqueFree 4 := by
  have hcol : (k4FreeGraph p q app).Colorable 3 :=
    ⟨Coloring.mk (fun | .x _ => 0 | .sPlus _ => 1 | .sMinus _ => 2) fun {u v} huv ↦ by
      rw [k4FreeAdj_iff] at huv
      cases u <;> cases v <;> simp [k4FreeHalf] at huv ⊢⟩
  exact hcol.cliqueFree (by decide : 3 < 4)

/-- For `p ≥ 2` (and any `q`), `k4FreeGraph p q app` has extended diameter exactly `2`, since every
pair of distinct non-adjacent vertices shares `t` or `f` as a common neighbor while `t` and `t'`
are distinct and non-adjacent (`main-arXiv.tex:643`). -/
theorem ediam_k4FreeGraph_eq_two {N M p q : ℕ} (hp : 2 ≤ p) (app : Fin N → Fin M → Prop) :
    (k4FreeGraph p q app).ediam = 2 := by
  let G := k4FreeGraph p q app
  have hcommon : ∀ u v : K4FreeVert p q N M, u ≠ v → ¬ G.Adj u v →
      ∃ w : K4FreeVert p q N M, G.Adj u w ∧ G.Adj v w := by
    intro u v hne hnadj
    cases u <;> cases v
    · exact ⟨.sPlus .anchor, k4FreeAdj_iff.mpr (Or.inl trivial),
        k4FreeAdj_iff.mpr (Or.inl trivial)⟩
    · exact ⟨.sMinus .anchor, k4FreeAdj_iff.mpr (Or.inl trivial),
        k4FreeAdj_iff.mpr (Or.inl trivial)⟩
    · exact ⟨.sPlus .anchor, k4FreeAdj_iff.mpr (Or.inl trivial),
        k4FreeAdj_iff.mpr (Or.inr trivial)⟩
    · exact ⟨.sMinus .anchor, k4FreeAdj_iff.mpr (Or.inl trivial),
        k4FreeAdj_iff.mpr (Or.inl trivial)⟩
    · exact ⟨.sMinus .anchor, k4FreeAdj_iff.mpr (Or.inl trivial),
        k4FreeAdj_iff.mpr (Or.inl trivial)⟩
    · exact (hnadj (k4FreeAdj_iff.mpr (Or.inl trivial))).elim
    · exact ⟨.sPlus .anchor, k4FreeAdj_iff.mpr (Or.inr trivial),
        k4FreeAdj_iff.mpr (Or.inl trivial)⟩
    · exact (hnadj (k4FreeAdj_iff.mpr (Or.inr trivial))).elim
    · exact ⟨.sPlus .anchor, k4FreeAdj_iff.mpr (Or.inr trivial),
        k4FreeAdj_iff.mpr (Or.inr trivial)⟩
  refine le_antisymm (ediam_le_iff.mpr fun u v ↦ ?_) ?_
  · by_cases heq : u = v
    · subst heq; simp
    · by_cases hadj : G.Adj u v
      · rw [G.edist_eq_one_iff_adj.mpr hadj]; decide
      · obtain ⟨w, huw, hvw⟩ := hcommon u v heq hadj
        exact G.edist_le (Walk.cons huw (Walk.cons hvw.symm Walk.nil))
  · let u₀ : K4FreeVert p q N M := .sPlus .anchor
    let v₀ : K4FreeVert p q N M := .sPlus (.extra ⟨0, by omega⟩)
    have hne : u₀ ≠ v₀ := by simp [u₀, v₀]
    have hnadj : ¬ G.Adj u₀ v₀ := by simp [G, u₀, v₀, k4FreeAdj_iff, k4FreeHalf]
    obtain ⟨w, huw, hvw⟩ := hcommon u₀ v₀ hne hnadj
    have hed : G.edist u₀ v₀ = 2 := G.edist_eq_two_iff.mpr ⟨hne, hnadj, ⟨w, huw, hvw⟩⟩
    exact hed ▸ edist_le_ediam

/-- Natural-number diameter `diam = 2` corollary for `k4FreeGraph p q app` (`p ≥ 2`). -/
theorem diam_k4FreeGraph_eq_two {N M p q : ℕ} (hp : 2 ≤ p) (app : Fin N → Fin M → Prop) :
    (k4FreeGraph p q app).diam = 2 :=
  (ENat.toNat_eq_iff (by decide)).mpr (ediam_k4FreeGraph_eq_two hp app)

/-! ### 2. Combinatorial Equivalence of `G` and `ψ` (Section 5.1 & Remark) -/

/-- Forward direction (`main-arXiv.tex:643, 658`): if `app` is positive NAE-satisfiable and
`p, q ≥ 2`, then `k4FreeGraph p q app` is contractible to `K_{p,q}`. -/
theorem k4FreeGraph_contractible_of_posNAESat {N M p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {app : Fin N → Fin M → Prop} (hsat : PosNAESatisfiable app) :
    IsContractibleTo (k4FreeGraph p q app) (completeBipartiteGraph (Fin p) (Fin q)) := by
  obtain ⟨π, hπ⟩ := hsat
  let G := k4FreeGraph p q app
  let H := completeBipartiteGraph (Fin p) (Fin q)
  let sideMap : ∀ r : ℕ, 2 ≤ r → K4FreeSideVert (r - 1) M → Fin r
    | r, hr, .anchor => ⟨0, by omega⟩
    | r, _, .extra a => ⟨a.1 + 1, by omega⟩
    | r, hr, .c _ => ⟨0, by omega⟩
    | r, hr, .b _ => ⟨0, by omega⟩
  let Φ : K4FreeVert p q N M → Fin p ⊕ Fin q
    | .x i => if π i then .inl ⟨0, by omega⟩ else .inr ⟨0, by omega⟩
    | .sPlus u => .inl (sideMap p hp u)
    | .sMinus v => .inr (sideMap q hq v)
  have hrepL : ∀ a : Fin p, ∃ u : K4FreeSideVert (p - 1) M, sideMap p hp u = a := fun a ↦ by
    rcases Nat.eq_zero_or_pos a.1 with h0 | hpos
    · exact ⟨.anchor, Fin.ext h0.symm⟩
    · exact ⟨.extra ⟨a.1 - 1, by omega⟩, Fin.ext (by dsimp only [sideMap]; omega)⟩
  have hrepR : ∀ b : Fin q, ∃ v : K4FreeSideVert (q - 1) M, sideMap q hq v = b := fun b ↦ by
    rcases Nat.eq_zero_or_pos b.1 with h0 | hpos
    · exact ⟨.anchor, Fin.ext h0.symm⟩
    · exact ⟨.extra ⟨b.1 - 1, by omega⟩, Fin.ext (by dsimp only [sideMap]; omega)⟩
  refine ⟨Φ, (isContractionMap_iff_forall_ne G H Φ).mpr ⟨?_, ?_, ?_⟩⟩
  · rintro (a | b)
    · obtain ⟨u, rfl⟩ := hrepL a; exact ⟨.sPlus u, rfl⟩
    · obtain ⟨v, rfl⟩ := hrepR b; exact ⟨.sMinus v, rfl⟩
  · rintro (a | b)
    · by_cases ha0 : a.1 = 0
      · have ha : a = ⟨0, by omega⟩ := Fin.ext ha0
        rw [ha, connected_iff]
        let t₀ : ↥(Φ ⁻¹' {.inl ⟨0, by omega⟩}) := ⟨.sPlus .anchor, rfl⟩
        refine ⟨fun u v ↦ ?_, ⟨t₀⟩⟩
        have hto : ∀ w : ↥(Φ ⁻¹' {.inl ⟨0, by omega⟩}),
            (G.induce (Φ ⁻¹' {.inl ⟨0, by omega⟩})).Reachable w t₀ := by
          rintro ⟨i | u | v, hw⟩
          · exact Adj.reachable (k4FreeAdj_iff.mpr (Or.inl trivial))
          · cases u with
            | anchor => exact .refl _
            | extra e =>
              have := congrArg Fin.val (Sum.inl.inj hw)
              dsimp only [sideMap] at this; omega
            | c j =>
              obtain ⟨⟨i, hij, hπi⟩, _⟩ := hπ j
              have hxi : Φ (.x i) = .inl ⟨0, by omega⟩ := by simp [Φ, hπi]
              have h1 : (G.induce _).Adj ⟨.sPlus (.c j), hw⟩ ⟨.x i, hxi⟩ :=
                k4FreeAdj_iff.mpr (Or.inr hij)
              have h2 : (G.induce _).Adj ⟨.x i, hxi⟩ t₀ :=
                k4FreeAdj_iff.mpr (Or.inl trivial)
              exact h1.reachable.trans h2.reachable
            | b j =>
              obtain ⟨⟨i, hij, hπi⟩, _⟩ := hπ j
              have hxi : Φ (.x i) = .inl ⟨0, by omega⟩ := by simp [Φ, hπi]
              have h1 : (G.induce _).Adj ⟨.sPlus (.b j), hw⟩ ⟨.x i, hxi⟩ :=
                k4FreeAdj_iff.mpr (Or.inr hij)
              have h2 : (G.induce _).Adj ⟨.x i, hxi⟩ t₀ :=
                k4FreeAdj_iff.mpr (Or.inl trivial)
              exact h1.reachable.trans h2.reachable
          · cases hw
        exact (hto u).trans (hto v).symm
      · let e₀ : Fin (p - 1) := ⟨a.1 - 1, by omega⟩
        have hsing : ∀ w : ↥(Φ ⁻¹' {.inl a}), w.1 = .sPlus (.extra e₀) := by
          rintro ⟨i | u | v, hw⟩
          · dsimp only [Set.mem_preimage, Set.mem_singleton_iff, Φ] at hw
            cases hπi : π i <;> simp [hπi] at hw
            exact (ha0 (congrArg Fin.val hw.symm)).elim
          · cases u with
            | anchor => exact (ha0 (congrArg Fin.val (Sum.inl.inj hw).symm)).elim
            | extra e =>
              have hv : e.1 + 1 = a.1 := congrArg Fin.val (Sum.inl.inj hw)
              exact congrArg (K4FreeVert.sPlus ∘ K4FreeSideVert.extra)
                (Fin.ext (by dsimp only [e₀]; omega))
            | c _ => exact (ha0 (congrArg Fin.val (Sum.inl.inj hw).symm)).elim
            | b _ => exact (ha0 (congrArg Fin.val (Sum.inl.inj hw).symm)).elim
          · cases hw
        rw [connected_iff]
        refine ⟨fun u v ↦ (Subtype.ext ((hsing u).trans (hsing v).symm)) ▸ .refl _,
          ⟨⟨.sPlus (.extra e₀), congrArg Sum.inl (Fin.ext (by dsimp only [sideMap, e₀]; omega))⟩⟩⟩
    · by_cases hb0 : b.1 = 0
      · have hb : b = ⟨0, by omega⟩ := Fin.ext hb0
        rw [hb, connected_iff]
        let f₀ : ↥(Φ ⁻¹' {.inr ⟨0, by omega⟩}) := ⟨.sMinus .anchor, rfl⟩
        refine ⟨fun u v ↦ ?_, ⟨f₀⟩⟩
        have hto : ∀ w : ↥(Φ ⁻¹' {.inr ⟨0, by omega⟩}),
            (G.induce (Φ ⁻¹' {.inr ⟨0, by omega⟩})).Reachable w f₀ := by
          rintro ⟨i | u | v, hw⟩
          · exact Adj.reachable (k4FreeAdj_iff.mpr (Or.inl trivial))
          · cases hw
          · cases v with
            | anchor => exact .refl _
            | extra e =>
              have := congrArg Fin.val (Sum.inr.inj hw)
              dsimp only [sideMap] at this; omega
            | c j =>
              obtain ⟨_, ⟨i', hij', hπi'⟩⟩ := hπ j
              have hxi' : Φ (.x i') = .inr ⟨0, by omega⟩ := by simp [Φ, hπi']
              have h1 : (G.induce _).Adj ⟨.sMinus (.c j), hw⟩ ⟨.x i', hxi'⟩ :=
                k4FreeAdj_iff.mpr (Or.inr hij')
              have h2 : (G.induce _).Adj ⟨.x i', hxi'⟩ f₀ :=
                k4FreeAdj_iff.mpr (Or.inl trivial)
              exact h1.reachable.trans h2.reachable
            | b j =>
              obtain ⟨_, ⟨i', hij', hπi'⟩⟩ := hπ j
              have hxi' : Φ (.x i') = .inr ⟨0, by omega⟩ := by simp [Φ, hπi']
              have h1 : (G.induce _).Adj ⟨.sMinus (.b j), hw⟩ ⟨.x i', hxi'⟩ :=
                k4FreeAdj_iff.mpr (Or.inr hij')
              have h2 : (G.induce _).Adj ⟨.x i', hxi'⟩ f₀ :=
                k4FreeAdj_iff.mpr (Or.inl trivial)
              exact h1.reachable.trans h2.reachable
        exact (hto u).trans (hto v).symm
      · let e₀ : Fin (q - 1) := ⟨b.1 - 1, by omega⟩
        have hsing : ∀ w : ↥(Φ ⁻¹' {.inr b}), w.1 = .sMinus (.extra e₀) := by
          rintro ⟨i | u | v, hw⟩
          · dsimp only [Set.mem_preimage, Set.mem_singleton_iff, Φ] at hw
            cases hπi : π i <;> simp [hπi] at hw
            exact (hb0 (congrArg Fin.val hw.symm)).elim
          · cases hw
          · cases v with
            | anchor => exact (hb0 (congrArg Fin.val (Sum.inr.inj hw).symm)).elim
            | extra e =>
              have hv : e.1 + 1 = b.1 := congrArg Fin.val (Sum.inr.inj hw)
              exact congrArg (K4FreeVert.sMinus ∘ K4FreeSideVert.extra)
                (Fin.ext (by dsimp only [e₀]; omega))
            | c _ => exact (hb0 (congrArg Fin.val (Sum.inr.inj hw).symm)).elim
            | b _ => exact (hb0 (congrArg Fin.val (Sum.inr.inj hw).symm)).elim
        rw [connected_iff]
        refine ⟨fun u v ↦ (Subtype.ext ((hsing u).trans (hsing v).symm)) ▸ .refl _,
          ⟨⟨.sMinus (.extra e₀),
            congrArg Sum.inr (Fin.ext (by dsimp only [sideMap, e₀]; omega))⟩⟩⟩
  · rintro (a₁ | b₁) (a₂ | b₂) hne
    · refine ⟨fun h ↦ by simp [H, completeBipartiteGraph] at h, ?_⟩
      rintro ⟨u, hu, v, hv, huv⟩
      have hne_zero : ¬ (a₁.1 = 0 ∧ a₂.1 = 0) := fun ⟨h1, h2⟩ ↦
        hne (congrArg Sum.inl (Fin.ext (h1.trans h2.symm)))
      have hhalf : ∀ {c₁ c₂ : Fin p} {w₁ w₂ : K4FreeVert p q N M}, k4FreeHalf p q app w₁ w₂ →
          Φ w₁ = .inl c₁ → Φ w₂ = .inl c₂ → c₁.1 = 0 ∧ c₂.1 = 0 := by
        intro c₁ c₂ w₁ w₂ hw h1 h2
        cases w₁ <;> cases w₂ <;> simp only [k4FreeHalf] at hw
        · rename_i i u₂
          have hc₁ : c₁.1 = 0 := by
            dsimp only [Φ] at h1
            cases hπi : π i <;> simp [hπi] at h1
            exact congrArg Fin.val h1.symm
          have hc₂ : c₂.1 = 0 := by
            cases u₂ <;> simp only [k4FreeSideHit] at hw <;>
              exact congrArg Fin.val (Sum.inl.inj h2).symm
          exact ⟨hc₁, hc₂⟩
        · cases h2
        · cases h2
      rcases k4FreeAdj_iff.mp huv with h | h
      · exact (hne_zero (hhalf h hu hv)).elim
      · exact (hne_zero (hhalf h hv hu).symm).elim
    · refine ⟨fun _ ↦ ?_, fun _ ↦ by simp [H, completeBipartiteGraph]⟩
      obtain ⟨u, rfl⟩ := hrepL a₁
      obtain ⟨v, rfl⟩ := hrepR b₂
      exact ⟨.sPlus u, rfl, .sMinus v, rfl, k4FreeAdj_iff.mpr (Or.inl trivial)⟩
    · refine ⟨fun _ ↦ ?_, fun _ ↦ by simp [H, completeBipartiteGraph]⟩
      obtain ⟨v, rfl⟩ := hrepR b₁
      obtain ⟨u, rfl⟩ := hrepL a₂
      exact ⟨.sMinus v, rfl, .sPlus u, rfl, k4FreeAdj_iff.mpr (Or.inr trivial)⟩
    · refine ⟨fun h ↦ by simp [H, completeBipartiteGraph] at h, ?_⟩
      rintro ⟨u, hu, v, hv, huv⟩
      have hne_zero : ¬ (b₁.1 = 0 ∧ b₂.1 = 0) := fun ⟨h1, h2⟩ ↦
        hne (congrArg Sum.inr (Fin.ext (h1.trans h2.symm)))
      have hhalf : ∀ {d₁ d₂ : Fin q} {w₁ w₂ : K4FreeVert p q N M}, k4FreeHalf p q app w₁ w₂ →
          Φ w₁ = .inr d₁ → Φ w₂ = .inr d₂ → d₁.1 = 0 ∧ d₂.1 = 0 := by
        intro d₁ d₂ w₁ w₂ hw h1 h2
        cases w₁ <;> cases w₂ <;> simp only [k4FreeHalf] at hw
        · cases h2
        · rename_i i v₂
          have hd₁ : d₁.1 = 0 := by
            dsimp only [Φ] at h1
            cases hπi : π i <;> simp [hπi] at h1
            exact congrArg Fin.val h1.symm
          have hd₂ : d₂.1 = 0 := by
            cases v₂ <;> simp only [k4FreeSideHit] at hw <;>
              exact congrArg Fin.val (Sum.inr.inj h2).symm
          exact ⟨hd₁, hd₂⟩
        · cases h1
      rcases k4FreeAdj_iff.mp huv with h | h
      · exact (hne_zero (hhalf h hu hv)).elim
      · exact (hne_zero (hhalf h hv hu).symm).elim

private lemma k4Free_dominating_pairs {N M p q : ℕ} (app : Fin N → Fin M → Prop) :
    let G := k4FreeGraph p q app
    IsDominatingSet G {.sPlus .anchor, .sMinus .anchor} ∧
    (∀ a : Fin (p - 1), IsDominatingSet G {.sPlus (.extra a), .sMinus .anchor}) ∧
    (∀ b : Fin (q - 1), IsDominatingSet G {.sPlus .anchor, .sMinus (.extra b)}) := by
  refine ⟨?_, fun a ↦ ?_, fun b ↦ ?_⟩
  · rintro (i | u | v)
    · exact Or.inr ⟨.sPlus .anchor, by simp, k4FreeAdj_iff.mpr (Or.inl trivial)⟩
    · exact Or.inr ⟨.sMinus .anchor, by simp, k4FreeAdj_iff.mpr (Or.inl trivial)⟩
    · exact Or.inr ⟨.sPlus .anchor, by simp, k4FreeAdj_iff.mpr (Or.inr trivial)⟩
  · rintro (i | u | v)
    · exact Or.inr ⟨.sMinus .anchor, by simp, k4FreeAdj_iff.mpr (Or.inl trivial)⟩
    · exact Or.inr ⟨.sMinus .anchor, by simp, k4FreeAdj_iff.mpr (Or.inl trivial)⟩
    · exact Or.inr ⟨.sPlus (.extra a), by simp, k4FreeAdj_iff.mpr (Or.inr trivial)⟩
  · rintro (i | u | v)
    · exact Or.inr ⟨.sPlus .anchor, by simp, k4FreeAdj_iff.mpr (Or.inl trivial)⟩
    · exact Or.inr ⟨.sMinus (.extra b), by simp, k4FreeAdj_iff.mpr (Or.inl trivial)⟩
    · exact Or.inr ⟨.sPlus .anchor, by simp, k4FreeAdj_iff.mpr (Or.inr trivial)⟩

private lemma k4Free_not_same_witness_of_dom {V : Type*} {G : _root_.SimpleGraph V} {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) {Φ : V → Fin p ⊕ Fin q}
    (hΦ : IsContractionMap G (completeBipartiteGraph (Fin p) (Fin q)) Φ)
    {u v : V} (hdom : IsDominatingSet G {u, v}) :
    Φ u ≠ Φ v := by
  intro heq
  have hsub : ({u, v} : Set V) ⊆ Φ ⁻¹' {Φ u} := by
    rintro w (rfl | rfl) <;> [exact rfl; exact heq.symm]
  have hW := hΦ.isWitnessStructure_preimage
  rcases h : Φ u with a | b
  · let a' : Fin p := ⟨if a.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
    have hne : (Sum.inl a' : Fin p ⊕ Fin q) ≠ Sum.inl a := fun hc ↦ by
      have hv := congrArg Fin.val (Sum.inl.inj hc); dsimp only [a'] at hv; split_ifs at hv <;> omega
    have hadj := hdom.adj_of_subset_witness hW (h ▸ hsub) hne
    simp [completeBipartiteGraph] at hadj
  · let b' : Fin q := ⟨if b.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
    have hne : (Sum.inr b' : Fin p ⊕ Fin q) ≠ Sum.inr b := fun hc ↦ by
      have hv := congrArg Fin.val (Sum.inr.inj hc); dsimp only [b'] at hv; split_ifs at hv <;> omega
    have hadj := hdom.adj_of_subset_witness hW (h ▸ hsub) hne
    simp [completeBipartiteGraph] at hadj

private def k4FreeSymmIso (p q : ℕ) :
    completeBipartiteGraph (Fin p) (Fin q) ≃g completeBipartiteGraph (Fin q) (Fin p) where
  toEquiv := Equiv.sumComm (Fin p) (Fin q)
  map_rel_iff' := by rintro (a | b) (c | d) <;> simp [completeBipartiteGraph]

private lemma posNAESat_of_k4FreeGraph_normalized {N M p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {app : Fin N → Fin M → Prop} {Φ : K4FreeVert p q N M → Fin p ⊕ Fin q}
    (hΦ : IsContractionMap (k4FreeGraph p q app) (completeBipartiteGraph (Fin p) (Fin q)) Φ)
    {r₀ : Fin p} (ht : Φ (.sPlus .anchor) = .inl r₀) :
    PosNAESatisfiable app := by
  have ⟨hdom_tf, hdom_t'f, hdom_tf'⟩ := k4Free_dominating_pairs (p := p) (q := q) app
  -- `f` lies on the right side `.inr s₀`.
  have hf_ne : Φ (.sMinus .anchor) ≠ .inl r₀ :=
    ht ▸ (k4Free_not_same_witness_of_dom hp hq hΦ hdom_tf).symm
  obtain ⟨s₀, hf⟩ : ∃ s₀ : Fin q, Φ (.sMinus .anchor) = .inr s₀ := by
    have hadj := hΦ.adj_of_adj (x := .sPlus .anchor) (y := .sMinus .anchor)
      (k4FreeAdj_iff.mpr (Or.inl trivial)) (by rw [ht]; exact hf_ne.symm)
    rw [ht] at hadj
    rcases h : Φ (.sMinus .anchor) with a | b
    · rw [h] at hadj; simp [completeBipartiteGraph] at hadj
    · exact ⟨b, rfl⟩
  -- Every `t'_a` lies on the left side; every `f'_b` lies on the right side.
  have ht'_left : ∀ a : Fin (p - 1), ∃ r : Fin p, Φ (.sPlus (.extra a)) = .inl r := by
    intro a
    have hne := k4Free_not_same_witness_of_dom hp hq hΦ (hdom_t'f a)
    have hadj := hΦ.adj_of_adj (x := .sPlus (.extra a)) (y := .sMinus .anchor)
      (k4FreeAdj_iff.mpr (Or.inl trivial)) hne
    rw [hf] at hadj
    rcases h : Φ (.sPlus (.extra a)) with r | s
    · exact ⟨r, rfl⟩
    · rw [h] at hadj; simp [completeBipartiteGraph] at hadj
  have hf'_right : ∀ b : Fin (q - 1), ∃ s : Fin q, Φ (.sMinus (.extra b)) = .inr s := by
    intro b
    have hne := (k4Free_not_same_witness_of_dom hp hq hΦ (hdom_tf' b)).symm
    have hadj := hΦ.adj_of_adj (x := .sMinus (.extra b)) (y := .sPlus .anchor)
      (k4FreeAdj_iff.mpr (Or.inr trivial)) hne
    rw [ht] at hadj
    rcases h : Φ (.sMinus (.extra b)) with r | s
    · rw [h] at hadj; simp [completeBipartiteGraph] at hadj
    · exact ⟨s, rfl⟩
  let baseL : Fin p → K4FreeVert p q N M := fun k ↦
    if _ : k.1 = 0 then .sPlus .anchor else .sPlus (.extra ⟨k.1 - 1, by omega⟩)
  have hbaseL_inj : Function.Injective baseL := by
    intro k₁ k₂ heq
    dsimp only [baseL] at heq
    split_ifs at heq with h1 h2 h2
    · exact Fin.ext (h1.trans h2.symm)
    · cases heq
    · cases heq
    · injection heq with h; injection h with h
      have hv : k₁.1 - 1 = k₂.1 - 1 := congrArg Fin.val h
      exact Fin.ext (by omega)
  let mapL : Fin p → Fin p := fun k ↦
    if _ : k.1 = 0 then r₀ else (ht'_left ⟨k.1 - 1, by omega⟩).choose
  have hmapL_spec : ∀ k : Fin p, Φ (baseL k) = .inl (mapL k) := by
    intro k
    dsimp only [baseL, mapL]
    split_ifs with hk
    · exact ht
    · exact (ht'_left ⟨k.1 - 1, by omega⟩).choose_spec
  -- All `p` left base vertices occupy distinct left witness sets!
  have hmapL_inj : Function.Injective mapL := by
    by_contra hni
    have hns : ¬ Function.Surjective mapL := fun hs ↦
      hni (Finite.injective_iff_surjective.mpr hs)
    rw [Function.Surjective, not_forall] at hns
    obtain ⟨r₂, hr₂⟩ := hns
    have hmiss : ∀ k : Fin p, mapL k ≠ r₂ := fun k hk ↦ hr₂ ⟨k, hk⟩
    have hr₂_ne_r₀ : r₂ ≠ r₀ := fun h ↦ hmiss ⟨0, by omega⟩ (by simp [mapL, h])
    obtain ⟨w, hwr₂⟩ := hΦ.surjective (.inl r₂)
    have hw_plus : ∃ u : K4FreeSideVert (p - 1) M, w = .sPlus u := by
      rcases w with i | u | v
      · have hadj := hΦ.adj_of_adj (x := .x i) (y := .sPlus .anchor)
          (k4FreeAdj_iff.mpr (Or.inl trivial))
          (by rw [hwr₂, ht]; exact fun h ↦ hr₂_ne_r₀ (Sum.inl.inj h))
        rw [hwr₂, ht] at hadj; simp [completeBipartiteGraph] at hadj
      · exact ⟨u, rfl⟩
      · have hadj := hΦ.adj_of_adj (x := .sMinus v) (y := .sPlus .anchor)
          (k4FreeAdj_iff.mpr (Or.inr trivial))
          (by rw [hwr₂, ht]; exact fun h ↦ hr₂_ne_r₀ (Sum.inl.inj h))
        rw [hwr₂, ht] at hadj; simp [completeBipartiteGraph] at hadj
    obtain ⟨u₂, rfl⟩ := hw_plus
    -- Since `mapL` is not injective, two distinct `k₁ ≠ k₂` share `r⋆ = mapL k₁ = mapL k₂`,
    -- and at least one of them is an `.extra a` vertex (with `k > 0`)!
    obtain ⟨k₁, k₂, hkeq, hkne⟩ : ∃ k₁ k₂, mapL k₁ = mapL k₂ ∧ k₁ ≠ k₂ := by
      by_contra! h; exact hni fun _ _ he ↦ h _ _ he
    obtain ⟨a, ha_eq, hother, hother_ne, hother_mem⟩ :
        ∃ (a : Fin (p - 1)), mapL ⟨a.1 + 1, by omega⟩ = mapL k₁ ∧
          ∃ y : K4FreeVert p q N M, y ≠ .sPlus (.extra a) ∧ Φ y = .inl (mapL k₁) := by
      by_cases hk₁0 : k₁.1 = 0
      · have hk₂_pos : 0 < k₂.1 := by
          have : k₁.1 ≠ k₂.1 := fun h ↦ hkne (Fin.ext h); omega
        let a : Fin (p - 1) := ⟨k₂.1 - 1, by omega⟩
        have hka : (⟨a.1 + 1, by omega⟩ : Fin p) = k₂ := Fin.ext (by dsimp only [a]; omega)
        refine ⟨a, by rw [hka, hkeq], baseL k₁, ?_, hmapL_spec k₁⟩
        intro he; apply hkne; apply hbaseL_inj; rw [he, ← hka]; simp [baseL]
      · let a : Fin (p - 1) := ⟨k₁.1 - 1, by omega⟩
        have hka : (⟨a.1 + 1, by omega⟩ : Fin p) = k₁ := Fin.ext (by dsimp only [a]; omega)
        refine ⟨a, by rw [hka], baseL k₂, ?_, hkeq ▸ hmapL_spec k₂⟩
        intro he; apply hkne.symm; apply hbaseL_inj; rw [he, ← hka]; simp [baseL]
    set rStar := mapL k₁
    have hΦa : Φ (.sPlus (.extra a)) = .inl rStar := by
      simpa [baseL, ← ha_eq] using hmapL_spec ⟨a.1 + 1, by omega⟩
    have hrStar_ne : rStar ≠ r₂ := fun h ↦ hmiss k₁ h
    have hW := hΦ.isWitnessStructure_preimage
    obtain ⟨z, hzr, haz⟩ := hW.exists_adj_mem_of_nontrivial (h := .inl rStar) hΦa
      ⟨.sPlus (.extra a), hΦa, hother, hother_mem, hother_ne.symm⟩
    -- Every neighbor `z` of `.sPlus (.extra a)` lies in `S^-`, hence is adjacent to `.sPlus u₂` in
    -- `𝒲 (.inl r₂)`, contradicting `rStar ≠ r₂`!
    have hz_minus : ∃ v : K4FreeSideVert (q - 1) M, z = .sMinus v := by
      rw [k4FreeAdj_iff] at haz
      cases z <;> simp [k4FreeHalf, k4FreeSideHit] at haz
      exact ⟨_, rfl⟩
    obtain ⟨v, rfl⟩ := hz_minus
    have hadj := hΦ.adj_of_adj (x := .sMinus v) (y := .sPlus u₂)
      (k4FreeAdj_iff.mpr (Or.inr trivial))
      (by rw [hzr, hwr₂]; exact fun h ↦ hrStar_ne (Sum.inl.inj h))
    rw [hzr, hwr₂] at hadj; simp [completeBipartiteGraph] at hadj
  -- Symmetrically, all `q` right base vertices occupy distinct right witness sets!
  let baseR : Fin q → K4FreeVert p q N M := fun k ↦
    if _ : k.1 = 0 then .sMinus .anchor else .sMinus (.extra ⟨k.1 - 1, by omega⟩)
  have hbaseR_inj : Function.Injective baseR := by
    intro k₁ k₂ heq
    dsimp only [baseR] at heq
    split_ifs at heq with h1 h2 h2
    · exact Fin.ext (h1.trans h2.symm)
    · cases heq
    · cases heq
    · injection heq with h; injection h with h
      have hv : k₁.1 - 1 = k₂.1 - 1 := congrArg Fin.val h
      exact Fin.ext (by omega)
  let mapR : Fin q → Fin q := fun k ↦
    if _ : k.1 = 0 then s₀ else (hf'_right ⟨k.1 - 1, by omega⟩).choose
  have hmapR_spec : ∀ k : Fin q, Φ (baseR k) = .inr (mapR k) := by
    intro k
    dsimp only [baseR, mapR]
    split_ifs with hk
    · exact hf
    · exact (hf'_right ⟨k.1 - 1, by omega⟩).choose_spec
  have hmapR_inj : Function.Injective mapR := by
    by_contra hni
    have hns : ¬ Function.Surjective mapR := fun hs ↦
      hni (Finite.injective_iff_surjective.mpr hs)
    rw [Function.Surjective, not_forall] at hns
    obtain ⟨s₂, hs₂⟩ := hns
    have hmiss : ∀ k : Fin q, mapR k ≠ s₂ := fun k hk ↦ hs₂ ⟨k, hk⟩
    have hs₂_ne_s₀ : s₂ ≠ s₀ := fun h ↦ hmiss ⟨0, by omega⟩ (by simp [mapR, h])
    obtain ⟨w, hws₂⟩ := hΦ.surjective (.inr s₂)
    have hw_minus : ∃ v : K4FreeSideVert (q - 1) M, w = .sMinus v := by
      rcases w with i | u | v
      · have hadj := hΦ.adj_of_adj (x := .x i) (y := .sMinus .anchor)
          (k4FreeAdj_iff.mpr (Or.inl trivial))
          (by rw [hws₂, hf]; exact fun h ↦ hs₂_ne_s₀ (Sum.inr.inj h))
        rw [hws₂, hf] at hadj; simp [completeBipartiteGraph] at hadj
      · have hadj := hΦ.adj_of_adj (x := .sPlus u) (y := .sMinus .anchor)
          (k4FreeAdj_iff.mpr (Or.inl trivial))
          (by rw [hws₂, hf]; exact fun h ↦ hs₂_ne_s₀ (Sum.inr.inj h))
        rw [hws₂, hf] at hadj; simp [completeBipartiteGraph] at hadj
      · exact ⟨v, rfl⟩
    obtain ⟨v₂, rfl⟩ := hw_minus
    obtain ⟨k₁, k₂, hkeq, hkne⟩ : ∃ k₁ k₂, mapR k₁ = mapR k₂ ∧ k₁ ≠ k₂ := by
      by_contra! h; exact hni fun _ _ he ↦ h _ _ he
    obtain ⟨b, hb_eq, hother, hother_ne, hother_mem⟩ :
        ∃ (b : Fin (q - 1)), mapR ⟨b.1 + 1, by omega⟩ = mapR k₁ ∧
          ∃ y : K4FreeVert p q N M, y ≠ .sMinus (.extra b) ∧ Φ y = .inr (mapR k₁) := by
      by_cases hk₁0 : k₁.1 = 0
      · have hk₂_pos : 0 < k₂.1 := by
          have : k₁.1 ≠ k₂.1 := fun h ↦ hkne (Fin.ext h); omega
        let b : Fin (q - 1) := ⟨k₂.1 - 1, by omega⟩
        have hkb : (⟨b.1 + 1, by omega⟩ : Fin q) = k₂ := Fin.ext (by dsimp only [b]; omega)
        refine ⟨b, by rw [hkb, hkeq], baseR k₁, ?_, hmapR_spec k₁⟩
        intro he; apply hkne; apply hbaseR_inj; rw [he, ← hkb]; simp [baseR]
      · let b : Fin (q - 1) := ⟨k₁.1 - 1, by omega⟩
        have hkb : (⟨b.1 + 1, by omega⟩ : Fin q) = k₁ := Fin.ext (by dsimp only [b]; omega)
        refine ⟨b, by rw [hkb], baseR k₂, ?_, hkeq ▸ hmapR_spec k₂⟩
        intro he; apply hkne.symm; apply hbaseR_inj; rw [he, ← hkb]; simp [baseR]
    set sStar := mapR k₁
    have hΦb : Φ (.sMinus (.extra b)) = .inr sStar := by
      simpa [baseR, ← hb_eq] using hmapR_spec ⟨b.1 + 1, by omega⟩
    have hsStar_ne : sStar ≠ s₂ := fun h ↦ hmiss k₁ h
    have hW := hΦ.isWitnessStructure_preimage
    obtain ⟨z, hzs, hbz⟩ := hW.exists_adj_mem_of_nontrivial (h := .inr sStar) hΦb
      ⟨.sMinus (.extra b), hΦb, hother, hother_mem, hother_ne.symm⟩
    have hz_plus : ∃ u : K4FreeSideVert (p - 1) M, z = .sPlus u := by
      rw [k4FreeAdj_iff] at hbz
      cases z <;> simp [k4FreeHalf, k4FreeSideHit] at hbz
      exact ⟨_, rfl⟩
    obtain ⟨u, rfl⟩ := hz_plus
    have hadj := hΦ.adj_of_adj (x := .sPlus u) (y := .sMinus v₂)
      (k4FreeAdj_iff.mpr (Or.inl trivial))
      (by rw [hzs, hws₂]; exact fun h ↦ hsStar_ne (Sum.inr.inj h))
    rw [hzs, hws₂] at hadj; simp [completeBipartiteGraph] at hadj
  -- Now `S^+ ⊆ Φ ⁻¹' (range inl)` and `S^- ⊆ Φ ⁻¹' (range inr)`, every extra fiber is a
  -- singleton, so every `c^+_j ∈ Φ ⁻¹' {.inl r₀}` and every `c^-_j ∈ Φ ⁻¹' {.inr s₀}`!
  have hsMinus_right : ∀ v : K4FreeSideVert (q - 1) M, ∃ s : Fin q, Φ (.sMinus v) = .inr s := by
    intro v
    rcases h : Φ (.sMinus v) with r | s
    · exfalso
      let k : Fin p := if r = r₀ then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hne : r ≠ mapL k := by
        dsimp only [k]
        split_ifs with hr
        · subst hr
          exact fun heq ↦ absurd (hmapL_inj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩)
            (by simpa [mapL] using heq))
              (by intro hf; exact Nat.zero_ne_one (congrArg Fin.val hf))
        · simpa [mapL] using hr
      have hadj := hΦ.adj_of_adj (x := .sMinus v) (y := baseL k)
        (by dsimp only [baseL]; split_ifs <;> exact k4FreeAdj_iff.mpr (Or.inr trivial))
        (by rw [h, hmapL_spec k]; exact fun hc ↦ hne (Sum.inl.inj hc))
      rw [h, hmapL_spec k] at hadj; simp [completeBipartiteGraph] at hadj
    · exact ⟨s, rfl⟩
  have hsPlus_left : ∀ u : K4FreeSideVert (p - 1) M, ∃ r : Fin p, Φ (.sPlus u) = .inl r := by
    intro u
    rcases h : Φ (.sPlus u) with r | s
    · exact ⟨r, rfl⟩
    · exfalso
      let k : Fin q := if s = s₀ then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hne : s ≠ mapR k := by
        dsimp only [k]
        split_ifs with hs
        · subst hs
          exact fun heq ↦ absurd (hmapR_inj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩)
            (by simpa [mapR] using heq))
              (by intro hf; exact Nat.zero_ne_one (congrArg Fin.val hf))
        · simpa [mapR] using hs
      have hadj := hΦ.adj_of_adj (x := .sPlus u) (y := baseR k)
        (by dsimp only [baseR]; split_ifs <;> exact k4FreeAdj_iff.mpr (Or.inl trivial))
        (by rw [h, hmapR_spec k]; exact fun hc ↦ hne (Sum.inr.inj hc))
      rw [h, hmapR_spec k] at hadj; simp [completeBipartiteGraph] at hadj
  have hW := hΦ.isWitnessStructure_preimage
  have hcPlus : ∀ j : Fin M, Φ (.sPlus (.c j)) = .inl r₀ := by
    intro j
    obtain ⟨r, hr⟩ := hsPlus_left (.c j)
    obtain ⟨k, rfl⟩ := (Finite.injective_iff_bijective.mp hmapL_inj).2 r
    by_cases hk0 : k.1 = 0
    · simpa [mapL, hk0] using hr
    · exfalso
      let a : Fin (p - 1) := ⟨k.1 - 1, by omega⟩
      have hΦa : Φ (.sPlus (.extra a)) = .inl (mapL k) := by
        simpa [baseL, hk0, a] using hmapL_spec k
      obtain ⟨z, hzr, haz⟩ := hW.exists_adj_mem_of_nontrivial (h := .inl (mapL k)) hΦa
        ⟨.sPlus (.extra a), hΦa, .sPlus (.c j), hr, by simp⟩
      rw [k4FreeAdj_iff] at haz
      cases z <;> simp [k4FreeHalf, k4FreeSideHit] at haz
      rename_i v
      obtain ⟨s, hs⟩ := hsMinus_right v
      have hzr' : Φ (.sMinus v) = .inl (mapL k) := hzr
      exact absurd (hs.symm.trans hzr') (by simp)
  have hcMinus : ∀ j : Fin M, Φ (.sMinus (.c j)) = .inr s₀ := by
    intro j
    obtain ⟨s, hs⟩ := hsMinus_right (.c j)
    obtain ⟨k, rfl⟩ := (Finite.injective_iff_bijective.mp hmapR_inj).2 s
    by_cases hk0 : k.1 = 0
    · simpa [mapR, hk0] using hs
    · exfalso
      let b : Fin (q - 1) := ⟨k.1 - 1, by omega⟩
      have hΦb : Φ (.sMinus (.extra b)) = .inr (mapR k) := by
        simpa [baseR, hk0, b] using hmapR_spec k
      obtain ⟨z, hzs, hbz⟩ := hW.exists_adj_mem_of_nontrivial (h := .inr (mapR k)) hΦb
        ⟨.sMinus (.extra b), hΦb, .sMinus (.c j), hs, by simp⟩
      rw [k4FreeAdj_iff] at hbz
      cases z <;> simp [k4FreeHalf, k4FreeSideHit] at hbz
      rename_i u
      obtain ⟨r, hr⟩ := hsPlus_left u
      have hzs' : Φ (.sPlus u) = .inr (mapR k) := hzs
      exact absurd (hr.symm.trans hzs') (by simp)
  refine ⟨fun i ↦ decide (Φ (.x i) = .inl r₀), fun j ↦ ⟨?_, ?_⟩⟩
  · have hcj := hcPlus j
    obtain ⟨z, hzr, hcz⟩ := hW.exists_adj_mem_of_nontrivial (h := .inl r₀) hcj
      ⟨.sPlus (.c j), hcj, .sPlus .anchor, ht, by simp⟩
    rw [k4FreeAdj_iff] at hcz
    cases z <;> simp only [k4FreeHalf, k4FreeSideHit, false_or, or_false] at hcz
    · exact ⟨_, hcz, decide_eq_true hzr⟩
    · rename_i v
      obtain ⟨s, hs⟩ := hsMinus_right v
      have hzr' : Φ (.sMinus v) = .inl r₀ := hzr
      exact absurd (hs.symm.trans hzr') (by simp)
  · have hcj := hcMinus j
    obtain ⟨z, hzs, hcz⟩ := hW.exists_adj_mem_of_nontrivial (h := .inr s₀) hcj
      ⟨.sMinus (.c j), hcj, .sMinus .anchor, hf, by simp⟩
    rw [k4FreeAdj_iff] at hcz
    cases z <;> simp only [k4FreeHalf, k4FreeSideHit, false_or, or_false] at hcz
    · rename_i i
      have hzs' : Φ (.x i) = .inr s₀ := hzs
      exact ⟨i, hcz, decide_eq_false (by rw [hzs']; simp)⟩
    · rename_i u
      obtain ⟨r, hr⟩ := hsPlus_left u
      have hzs' : Φ (.sPlus u) = .inr s₀ := hzs
      exact absurd (hr.symm.trans hzs') (by simp)

/-- **Exact combinatorial equivalence for `K_{p,q}` (`p, q ≥ 2`)** (`main-arXiv.tex:643-658`):
`k4FreeGraph p q app` is contractible to `K_{p,q}` iff `app` is positive NAE-satisfiable. -/
theorem k4FreeGraph_contractible_iff_posNAESat {N M p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {app : Fin N → Fin M → Prop} :
    IsContractibleTo (k4FreeGraph p q app) (completeBipartiteGraph (Fin p) (Fin q)) ↔
      PosNAESatisfiable app := by
  refine ⟨fun ⟨Φ, hΦ⟩ ↦ ?_, k4FreeGraph_contractible_of_posNAESat hp hq⟩
  rcases ht : Φ (.sPlus .anchor) with r₀ | s₀
  · exact posNAESat_of_k4FreeGraph_normalized hp hq hΦ ht
  · let e : completeBipartiteGraph (Fin p) (Fin q) ≃g completeBipartiteGraph (Fin q) (Fin p) :=
      k4FreeSymmIso p q
    have hΦ' : IsContractionMap (k4FreeGraph p q app) (completeBipartiteGraph (Fin q) (Fin p))
        (e ∘ Φ) := hΦ.comp (isContractionMap_of_iso e)
    have ht' : (e ∘ Φ) (.sPlus .anchor) = .inl s₀ := by simp [e, k4FreeSymmIso, ht]
    let swapG : k4FreeGraph q p app ≃g k4FreeGraph p q app :=
      { toEquiv :=
          { toFun
              | .x i => .x i
              | .sPlus u => .sMinus u
              | .sMinus v => .sPlus v
            invFun
              | .x i => .x i
              | .sPlus u => .sMinus u
              | .sMinus v => .sPlus v
            left_inv := fun w ↦ by cases w <;> rfl
            right_inv := fun w ↦ by cases w <;> rfl }
        map_rel_iff' := by
          intro a b; cases a <;> cases b <;>
            simp [k4FreeAdj_iff, k4FreeHalf, or_comm] }
    have hdom_tf := (k4Free_dominating_pairs (p := p) (q := q) app).1
    have hne := (k4Free_not_same_witness_of_dom hp hq hΦ hdom_tf).symm
    have hadj := hΦ.adj_of_adj (x := .sMinus .anchor) (y := .sPlus .anchor)
      (k4FreeAdj_iff.mpr (Or.inr trivial)) hne
    rw [ht] at hadj
    rcases hf' : Φ (.sMinus .anchor) with r₁ | s₁
    · by_cases hpq : p = q
      · subst hpq
        exact posNAESat_of_k4FreeGraph_normalized hp hq hΦ' ht'
      · exfalso
        -- Show `sPlus` injects into `Fin q` (`p ≤ q`) AND `sMinus` injects into `Fin p` (`q ≤ p`)!
        have hle : ∀ {p' q' : ℕ}, 2 ≤ p' → 2 ≤ q' →
            ∀ {Ψ : K4FreeVert p' q' N M → Fin q' ⊕ Fin p'},
            IsContractionMap (k4FreeGraph p' q' app)
              (completeBipartiteGraph (Fin q') (Fin p')) Ψ →
            ∀ {c₀ : Fin q'}, Ψ (.sPlus .anchor) = .inl c₀ →
            ∀ {d₀ : Fin p'}, Ψ (.sMinus .anchor) = .inr d₀ → p' ≤ q' := by
          intro p' q' hp' hq' Ψ hΨ c₀ hc₀ d₀ hd₀
          by_contra hgt
          have ⟨_, hdt'f, _⟩ := k4Free_dominating_pairs (p := p') (q := q') app
          have ht'L : ∀ a : Fin (p' - 1), ∃ c : Fin q', Ψ (.sPlus (.extra a)) = .inl c := by
            intro a
            have hne' : Ψ (.sPlus (.extra a)) ≠ Ψ (.sMinus .anchor) :=
              k4Free_not_same_witness_of_dom (p := q') (q := p') hq' hp' hΨ (hdt'f a)
            have ha' := hΨ.adj_of_adj (x := .sPlus (.extra a)) (y := .sMinus .anchor)
              (k4FreeAdj_iff.mpr (Or.inl trivial)) hne'
            rw [hd₀] at ha'
            rcases hx : Ψ (.sPlus (.extra a)) with c | d
            · exact ⟨c, rfl⟩
            · rw [hx] at ha'; simp [completeBipartiteGraph] at ha'
          let bL : Fin p' → K4FreeVert p' q' N M := fun k ↦
            if _ : k.1 = 0 then .sPlus .anchor else .sPlus (.extra ⟨k.1 - 1, by omega⟩)
          let mL : Fin p' → Fin q' := fun k ↦
            if _ : k.1 = 0 then c₀ else (ht'L ⟨k.1 - 1, by omega⟩).choose
          have hmL_spec : ∀ k : Fin p', Ψ (bL k) = .inl (mL k) := fun k ↦ by
            dsimp only [bL, mL]; split_ifs with hk
            · exact hc₀
            · exact (ht'L _).choose_spec
          have hmL_not_inj : ¬ Function.Injective mL := fun hi ↦
            hgt (by simpa using Fintype.card_le_of_injective mL hi)
          obtain ⟨k₁, k₂, hkeq, hkne⟩ : ∃ k₁ k₂, mL k₁ = mL k₂ ∧ k₁ ≠ k₂ := by
            by_contra! h; exact hmL_not_inj fun _ _ he ↦ h _ _ he
          have hbL_inj : Function.Injective bL := by
            intro i₁ i₂ he; dsimp only [bL] at he; split_ifs at he with h1 h2 h2
            · exact Fin.ext (h1.trans h2.symm)
            · cases he
            · cases he
            · injection he with h; injection h with h
              have hv : i₁.1 - 1 = i₂.1 - 1 := congrArg Fin.val h
              exact Fin.ext (by omega)
          obtain ⟨a, ha_m, y, hy_ne, hy_m⟩ :
              ∃ a : Fin (p' - 1), Ψ (.sPlus (.extra a)) = .inl (mL k₁) ∧
                ∃ y, y ≠ .sPlus (.extra a) ∧ Ψ y = .inl (mL k₁) := by
            by_cases hk₁0 : k₁.1 = 0
            · let a : Fin (p' - 1) := ⟨k₂.1 - 1, by
                have : k₁.1 ≠ k₂.1 := fun h ↦ hkne (Fin.ext h); omega⟩
              have hka : (⟨a.1 + 1, by omega⟩ : Fin p') = k₂ := Fin.ext (by dsimp only [a]; omega)
              have hbl : bL ⟨a.1 + 1, by omega⟩ = .sPlus (.extra a) := by simp [bL]
              have hΨa : Ψ (.sPlus (.extra a)) = .inl (mL k₁) := by
                have hs := hmL_spec ⟨a.1 + 1, by omega⟩
                rwa [hbl, hka, ← hkeq] at hs
              refine ⟨a, hΨa,
                bL k₁, fun he ↦ hkne (hbL_inj (by rw [he, ← hbl, hka])), hmL_spec k₁⟩
            · let a : Fin (p' - 1) := ⟨k₁.1 - 1, by omega⟩
              have hka : (⟨a.1 + 1, by omega⟩ : Fin p') = k₁ := Fin.ext (by dsimp only [a]; omega)
              have hbl : bL ⟨a.1 + 1, by omega⟩ = .sPlus (.extra a) := by simp [bL]
              have hΨa : Ψ (.sPlus (.extra a)) = .inl (mL k₁) := by
                have hs := hmL_spec ⟨a.1 + 1, by omega⟩
                rwa [hbl, hka] at hs
              refine ⟨a, hΨa,
                bL k₂, fun he ↦ hkne.symm (hbL_inj (by rw [he, ← hbl, hka])),
                hkeq ▸ hmL_spec k₂⟩
          -- Pick any `c₂ : Fin q'` with `c₂ ≠ mL k₁` (exists since `q' ≥ 2`).
          let c₂ : Fin q' := ⟨if (mL k₁).1 = 0 then 1 else 0, by split_ifs <;> omega⟩
          have hc₂_ne : c₂ ≠ mL k₁ := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp only [c₂] at hv; split_ifs at hv <;> omega
          obtain ⟨z, hzm, haz⟩ := hΨ.isWitnessStructure_preimage.exists_adj_mem_of_nontrivial
            ha_m ⟨.sPlus (.extra a), ha_m, y, hy_m, hy_ne.symm⟩
          have hz_minus : ∃ v, z = .sMinus v := by
            rw [k4FreeAdj_iff] at haz; cases z <;> simp [k4FreeHalf, k4FreeSideHit] at haz
            exact ⟨_, rfl⟩
          obtain ⟨v, rfl⟩ := hz_minus
          -- Then `.sMinus v ∈ Ψ ⁻¹' {.inl (mL k₁)}` is adjacent to EVERY `.sPlus u`, so NO
          -- `.sPlus u` is in `Ψ ⁻¹' {.inl c₂}`; in particular `c₂ ≠ c₀`, so NO `.sMinus` or `.x`
          -- is in `Ψ ⁻¹' {.inl c₂}` either, contradicting surjectivity at `.inl c₂`!
          obtain ⟨w, hwc₂⟩ := hΨ.surjective (.inl c₂)
          have hc₂_ne_c₀ : c₂ ≠ c₀ := fun h ↦ by
            have ha' := hΨ.adj_of_adj (x := .sMinus v) (y := .sPlus .anchor)
              (k4FreeAdj_iff.mpr (Or.inr trivial))
              (by rw [hzm, hc₀, ← h]; exact fun hc ↦ hc₂_ne.symm (Sum.inl.inj hc))
            rw [hzm, hc₀] at ha'; simp [completeBipartiteGraph] at ha'
          rcases w with i | u | v'
          · have ha' := hΨ.adj_of_adj (x := .x i) (y := .sPlus .anchor)
              (k4FreeAdj_iff.mpr (Or.inl trivial))
              (by rw [hwc₂, hc₀]; exact fun hc ↦ hc₂_ne_c₀ (Sum.inl.inj hc))
            rw [hwc₂, hc₀] at ha'; simp [completeBipartiteGraph] at ha'
          · have ha' := hΨ.adj_of_adj (x := .sMinus v) (y := .sPlus u)
              (k4FreeAdj_iff.mpr (Or.inr trivial))
              (by rw [hzm, hwc₂]; exact fun hc ↦ hc₂_ne.symm (Sum.inl.inj hc))
            rw [hzm, hwc₂] at ha'; simp [completeBipartiteGraph] at ha'
          · have ha' := hΨ.adj_of_adj (x := .sMinus v') (y := .sPlus .anchor)
              (k4FreeAdj_iff.mpr (Or.inr trivial))
              (by rw [hwc₂, hc₀]; exact fun hc ↦ hc₂_ne_c₀ (Sum.inl.inj hc))
            rw [hwc₂, hc₀] at ha'; simp [completeBipartiteGraph] at ha'
        have hp_le_q : p ≤ q := hle hp hq hΦ' ht'
          (show e (Φ (.sMinus .anchor)) = .inr r₁ by rw [hf']; rfl)
        have hq_le_p : q ≤ p := hle hq hp ((isContractionMap_of_iso swapG).comp hΦ) hf' ht
        exact hpq (Nat.le_antisymm hp_le_q hq_le_p)
    · rw [hf'] at hadj; simp [completeBipartiteGraph] at hadj

/-- **Exact combinatorial equivalence for `C_4`** (Section 5.1, `main-arXiv.tex:643-656`):
`k4FreeGraph 2 2 app` is contractible to `C_4` iff `app` is positive NAE-satisfiable. -/
theorem k4FreeC4Graph_contractible_iff_posNAESat {N M : ℕ} {app : Fin N → Fin M → Prop} :
    IsContractibleTo (k4FreeGraph 2 2 app) (cycleGraph 4) ↔ PosNAESatisfiable app :=
  (isContractibleTo_congr_right bicliqueTwoTwoIsoCycleFour).symm.trans
    (k4FreeGraph_contractible_iff_posNAESat (by omega) (by omega))

/-! ### 3. Polynomial-Time Reduction and Proofs of Theorem 3 and Remark -/

private def k4FreeCodeSide {r M : ℕ} (base : ℕ) : K4FreeSideVert r M → ℕ
  | .anchor => Nat.pair base 0
  | .extra a => Nat.pair (base + 1) a.1
  | .c j => Nat.pair (base + 2) j.1
  | .b j => Nat.pair (base + 3) j.1

private def k4FreeCode {p q N M : ℕ} : K4FreeVert p q N M → ℕ
  | .x i => Nat.pair 0 i.1
  | .sPlus u => k4FreeCodeSide 1 u
  | .sMinus v => k4FreeCodeSide 5 v

private lemma k4FreeCode_injective {p q N M : ℕ} :
    Function.Injective (k4FreeCode (p := p) (q := q) (N := N) (M := M)) := by
  have htag : ∀ a b c d : ℕ, Nat.pair a b = Nat.pair c d → a = c ∧ b = d :=
    fun _ _ _ _ h ↦ Nat.pair_eq_pair.mp h
  have hside : ∀ {b₁ b₂ r₁ r₂ : ℕ} (u : K4FreeSideVert r₁ M) (v : K4FreeSideVert r₂ M),
      b₁ + 4 ≤ b₂ → k4FreeCodeSide b₁ u ≠ k4FreeCodeSide b₂ v := by
    intro b₁ b₂ r₁ r₂ u v hb heq
    cases u <;> cases v <;> (have := (htag _ _ _ _ heq).1; omega)
  have hside_inj : ∀ {b r : ℕ}, Function.Injective (k4FreeCodeSide (r := r) (M := M) b) := by
    intro b r u v heq
    cases u <;> cases v <;> (have ⟨h1, h2⟩ := htag _ _ _ _ heq; try omega)
    · rfl
    · exact congrArg K4FreeSideVert.extra (Fin.ext h2)
    · exact congrArg K4FreeSideVert.c (Fin.ext h2)
    · exact congrArg K4FreeSideVert.b (Fin.ext h2)
  rintro (i | u | v) (i' | u' | v') hab
  · exact congrArg K4FreeVert.x (Fin.ext (htag _ _ _ _ hab).2)
  · cases u' <;> (dsimp only [k4FreeCode, k4FreeCodeSide] at hab; have :=
    (htag _ _ _ _ hab).1; omega)
  · cases v' <;> (dsimp only [k4FreeCode, k4FreeCodeSide] at hab; have :=
    (htag _ _ _ _ hab).1; omega)
  · cases u <;> (dsimp only [k4FreeCode, k4FreeCodeSide] at hab; have :=
    (htag _ _ _ _ hab).1; omega)
  · exact congrArg K4FreeVert.sPlus (hside_inj (b := 1) hab)
  · exact (hside (b₁ := 1) (b₂ := 5) u v' (by omega) hab).elim
  · cases v <;> (dsimp only [k4FreeCode, k4FreeCodeSide] at hab; have :=
    (htag _ _ _ _ hab).1; omega)
  · exact (hside (b₁ := 1) (b₂ := 5) u' v (by omega) hab.symm).elim
  · exact congrArg K4FreeVert.sMinus (hside_inj (b := 5) hab)

private def k4FreeSideList (base r M : ℕ) : List ℕ :=
  [Nat.pair base 0] ++
  ((List.range r).map fun a ↦ Nat.pair (base + 1) a) ++
  ((List.range M).map fun j ↦ Nat.pair (base + 2) j) ++
  ((List.range M).map fun j ↦ Nat.pair (base + 3) j)

private def k4FreeBuildVertices (p q : ℕ) (φ : CNF ℕ) : List ℕ :=
  ((List.range φ.distinctVars.length).map fun i ↦ Nat.pair 0 i) ++
  k4FreeSideList 1 (p - 1) φ.length ++
  k4FreeSideList 5 (q - 1) φ.length

private def k4FreeHasVar (c : Clause ℕ) (v : ℕ) : Bool :=
  c.any fun l ↦ decide (l.1 = v)

private def k4FreeBuildEdges (p q : ℕ) (φ : CNF ℕ) : List (ℕ × ℕ) :=
  ((k4FreeSideList 1 (p - 1) φ.length).flatMap fun u ↦
    (k4FreeSideList 5 (q - 1) φ.length).map fun v ↦ (u, v)) ++
  ((List.range φ.distinctVars.length).flatMap fun i ↦
    [(Nat.pair 0 i, Nat.pair 1 0), (Nat.pair 0 i, Nat.pair 5 0)]) ++
  (φ.zipIdx.flatMap fun cj ↦
    φ.distinctVars.zipIdx.flatMap fun vi ↦
      if k4FreeHasVar cj.1 vi.1 then
        [(Nat.pair 0 vi.2, Nat.pair 3 cj.2), (Nat.pair 0 vi.2, Nat.pair 4 cj.2),
         (Nat.pair 0 vi.2, Nat.pair 7 cj.2), (Nat.pair 0 vi.2, Nat.pair 8 cj.2)]
      else [])

/-- Fixed `K_4`-free diameter-`2` rejected graph `P_3` (`3` vertices, not contractible to `K_{p,q}`
for any `p, q ≥ 2` since `3 < p + q`). -/
private def k4FreeRejectP3 : Graph :=
  { vertices := [0, 1, 2], edges := [(0, 1), (1, 2)] }

/-- Polynomial-time reduction from `PositiveNAESAT` to `K_{p,q}`-Contractibility on `K_4`-free
graphs of diameter `2` (Section 5.1 & Remark, `main-arXiv.tex:633-643, 658`). -/
def toK4FreeDiam2 (p q : ℕ) (φ : CNF ℕ) : Graph :=
  if OneSAT.positiveCheck φ then
    { vertices := k4FreeBuildVertices p q φ, edges := k4FreeBuildEdges p q φ }
  else
    k4FreeRejectP3

/-- Specialization `toK4FreeDiam2 2 2` for `C_4`-Contractibility on `K_4`-free graphs of diameter
`2` (Theorem 3, `main-arXiv.tex:613-616`). -/
abbrev toK4FreeDiam2C4 : CNF ℕ → Graph :=
  toK4FreeDiam2 2 2

private lemma computableInPolyTime_k4FreeSideList (base r : ℕ) :
    ComputableInPolyTime (fun φ : CNF ℕ ↦ k4FreeSideList base r φ.length)
      encCNF (encList encNat) := by
  let encC := encList (encPair encNat encBool)
  have hlen : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) (encList encC) encUnary :=
    length encC
  have hrmap : ∀ c : ℕ, ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range φ.length).map fun i ↦ Nat.pair c i)
      (encList encC) (encList encNat) := fun c ↦
    mapWithInput (range.comp hlen)
      (unary_to_binary.comp (unary_pair.comp ((const (encOut := encUnary) c).pair (snd _ _))))
  have := hrmap (base + 2)
  have := hrmap (base + 3)
  have : ComputableInPolyTime (fun _ : CNF ℕ ↦ [Nat.pair base 0])
      (encList encC) (encList encNat) := const _
  have : ComputableInPolyTime
      (fun _ : CNF ℕ ↦ (List.range r).map fun a ↦ Nat.pair (base + 1) a)
      (encList encC) (encList encNat) := const _
  unfold k4FreeSideList encCNF
  fun_prop

private lemma computableInPolyTime_k4FreeBuildVertices (p q : ℕ) :
    ComputableInPolyTime (k4FreeBuildVertices p q) encCNF (encList encNat) := by
  have hdv := CNF.computableInPolyTime_distinctVars encNat
  have h0 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range φ.distinctVars.length).map fun i ↦ Nat.pair 0 i)
      encCNF (encList encNat) :=
    mapWithInput (range.comp ((length encNat).comp hdv))
      (unary_to_binary.comp (unary_pair.comp ((const (encOut := encUnary) 0).pair (snd _ _))))
  have hsP := computableInPolyTime_k4FreeSideList 1 (p - 1)
  have hsM := computableInPolyTime_k4FreeSideList 5 (q - 1)
  unfold k4FreeBuildVertices encCNF at *
  fun_prop

private lemma computableInPolyTime_k4FreeHasVar :
    ComputableInPolyTime (fun x : Clause ℕ × ℕ ↦ k4FreeHasVar x.1 x.2)
      (encPair (encList (encPair encNat encBool)) encNat) encBool := by
  unfold k4FreeHasVar; fun_prop

private lemma computableInPolyTime_k4FreeAnchorEdges :
    ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range φ.distinctVars.length).flatMap fun i ↦
        [(Nat.pair 0 i, Nat.pair 1 0), (Nat.pair 0 i, Nat.pair 5 0)])
      (encList (encList (encPair encNat encBool))) (encList (encPair encNat encNat)) := by
  have := CNF.computableInPolyTime_distinctVars encNat
  have : ComputableInPolyTime (fun x : ℕ × ℕ ↦ Nat.pair x.1 x.2)
      (encPair encUnary encUnary) encNat := unary_to_binary.comp unary_pair
  fun_prop

private lemma computableInPolyTime_k4FreeIncEdges :
    ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.zipIdx.flatMap fun cj ↦
        φ.distinctVars.zipIdx.flatMap fun vi ↦
          if k4FreeHasVar cj.1 vi.1 then
            [(Nat.pair 0 vi.2, Nat.pair 3 cj.2), (Nat.pair 0 vi.2, Nat.pair 4 cj.2),
             (Nat.pair 0 vi.2, Nat.pair 7 cj.2), (Nat.pair 0 vi.2, Nat.pair 8 cj.2)]
          else [])
      (encList (encList (encPair encNat encBool))) (encList (encPair encNat encNat)) := by
  have := CNF.computableInPolyTime_distinctVars encNat
  have : ComputableInPolyTime (fun x : ℕ × ℕ ↦ Nat.pair x.1 x.2)
      (encPair encUnary encUnary) encNat := unary_to_binary.comp unary_pair
  have := computableInPolyTime_k4FreeHasVar
  fun_prop

private lemma computableInPolyTime_k4FreeBuildEdges (p q : ℕ) :
    ComputableInPolyTime (k4FreeBuildEdges p q) encCNF (encList (encPair encNat encNat)) :=
  have he1 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (k4FreeSideList 1 (p - 1) φ.length).flatMap fun u ↦
        (k4FreeSideList 5 (q - 1) φ.length).map fun v ↦ (u, v))
      encCNF (encList (encPair encNat encNat)) :=
    flatMapWithInput (computableInPolyTime_k4FreeSideList 1 (p - 1)) <|
      mapWithInput ((computableInPolyTime_k4FreeSideList 5 (q - 1)).comp (fst _ _))
        (((snd _ _).comp (fst _ _)).pair (snd _ _))
  (listAppend (encPair encNat encNat)).comp
    (((listAppend (encPair encNat encNat)).comp
      (he1.pair computableInPolyTime_k4FreeAnchorEdges)).pair computableInPolyTime_k4FreeIncEdges)

/-- `toK4FreeDiam2 p q` is computable in polynomial time for all fixed `p, q : ℕ`. -/
@[fun_prop]
theorem computableInPolyTime_toK4FreeDiam2 (p q : ℕ) :
    ComputableInPolyTime (toK4FreeDiam2 p q) encCNF encGraph := by
  let encF := encList (encList (encPair encNat encBool))
  have hV : ComputableInPolyTime (k4FreeBuildVertices p q) encF (encList encNat) :=
    computableInPolyTime_k4FreeBuildVertices p q
  have hE : ComputableInPolyTime (k4FreeBuildEdges p q)
      encF (encList (encPair encNat encNat)) :=
    computableInPolyTime_k4FreeBuildEdges p q
  have hpos : ComputableInPolyTime OneSAT.positiveCheck encF encBool :=
    OneSAT.computableInPolyTime_positiveCheck
  have hmain : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        ({ vertices := k4FreeBuildVertices p q φ, edges := k4FreeBuildEdges p q φ } : Graph))
      encF encGraph := by fun_prop
  unfold toK4FreeDiam2 encCNF
  exact hpos.ite hmain (.const _)

private lemma mem_k4FreeSideList_iff {base r M n : ℕ} :
    n ∈ k4FreeSideList base r M ↔ ∃ u : K4FreeSideVert r M, k4FreeCodeSide base u = n := by
  simp only [k4FreeSideList, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range]
  constructor
  · rintro (((rfl | ⟨a, ha, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
    · exact ⟨.anchor, rfl⟩
    · exact ⟨.extra ⟨a, ha⟩, rfl⟩
    · exact ⟨.c ⟨j, hj⟩, rfl⟩
    · exact ⟨.b ⟨j, hj⟩, rfl⟩
  · rintro ⟨anchor | a | j | j, rfl⟩
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr ⟨a.1, a.2, rfl⟩))
    · exact Or.inl (Or.inr ⟨j.1, j.2, rfl⟩)
    · exact Or.inr ⟨j.1, j.2, rfl⟩

private noncomputable def k4FreeBuildIso (p q : ℕ) {φ : CNF ℕ}
    (hpos : OneSAT.positiveCheck φ = true) :
    k4FreeGraph p q (cnfApp φ) ≃g
      ({ vertices := k4FreeBuildVertices p q φ, edges := k4FreeBuildEdges p q φ } :
        Graph).induced := by
  set dv := φ.distinctVars
  have hzip : ∀ {α : Type} {l : List α} {a : α} {i : ℕ},
      (a, i) ∈ l.zipIdx ↔ ∃ h : i < l.length, l[i] = a := fun {_ _ _ _} ↦ by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
  have hinj := @k4FreeCode_injective p q dv.length φ.length
  refine inducedIsoOfCode k4FreeCode hinj (fun n ↦ ?_) (fun u v ↦ ?_)
  · simp only [k4FreeBuildVertices, List.mem_append, List.mem_map, List.mem_range,
      mem_k4FreeSideList_iff]
    constructor
    · rintro ((⟨i, hi, rfl⟩ | ⟨u, rfl⟩) | ⟨v, rfl⟩)
      · exact ⟨.x ⟨i, hi⟩, rfl⟩
      · exact ⟨.sPlus u, rfl⟩
      · exact ⟨.sMinus v, rfl⟩
    · rintro ⟨i | u | v, rfl⟩
      · exact Or.inl (Or.inl ⟨i.1, i.2, rfl⟩)
      · exact Or.inl (Or.inr ⟨u, rfl⟩)
      · exact Or.inr ⟨v, rfl⟩
  · have hmem_half : ∀ a b : K4FreeVert p q dv.length φ.length,
        (k4FreeCode a, k4FreeCode b) ∈ k4FreeBuildEdges p q φ ↔
          k4FreeHalf p q (cnfApp φ) a b := by
      intro a b
      simp only [k4FreeBuildEdges, List.mem_append, List.mem_flatMap, List.mem_map,
        mem_k4FreeSideList_iff, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
        Prod.exists]
      constructor
      · rintro ((⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, he⟩ | ⟨i, hi, he | he⟩) |
            ⟨c, j, hcj, w, i, hwi, hif⟩)
        · obtain ⟨ha, hb⟩ := Prod.mk.inj he
          obtain rfl := hinj (a₁ := a) (a₂ := .sPlus u) ha.symm
          obtain rfl := hinj (a₁ := b) (a₂ := .sMinus v) hb.symm
          trivial
        · obtain ⟨ha, hb⟩ := Prod.mk.inj he
          obtain rfl := hinj (a₁ := a) (a₂ := .x ⟨i, hi⟩) ha
          obtain rfl := hinj (a₁ := b) (a₂ := .sPlus .anchor) hb
          trivial
        · obtain ⟨ha, hb⟩ := Prod.mk.inj he
          obtain rfl := hinj (a₁ := a) (a₂ := .x ⟨i, hi⟩) ha
          obtain rfl := hinj (a₁ := b) (a₂ := .sMinus .anchor) hb
          trivial
        · obtain ⟨hj, rfl⟩ := hzip.mp hcj
          obtain ⟨hi, rfl⟩ := hzip.mp hwi
          split_ifs at hif with hc
          · have hij := (cnfApp_iff_any hpos ⟨i, hi⟩ ⟨j, hj⟩).mpr hc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hif
            rcases hif with he | he | he | he
            · obtain ⟨ha, hb⟩ := Prod.mk.inj he
              obtain rfl := hinj (a₁ := a) (a₂ := .x ⟨i, hi⟩) ha
              obtain rfl := hinj (a₁ := b) (a₂ := .sPlus (.c ⟨j, hj⟩)) hb
              exact hij
            · obtain ⟨ha, hb⟩ := Prod.mk.inj he
              obtain rfl := hinj (a₁ := a) (a₂ := .x ⟨i, hi⟩) ha
              obtain rfl := hinj (a₁ := b) (a₂ := .sPlus (.b ⟨j, hj⟩)) hb
              exact hij
            · obtain ⟨ha, hb⟩ := Prod.mk.inj he
              obtain rfl := hinj (a₁ := a) (a₂ := .x ⟨i, hi⟩) ha
              obtain rfl := hinj (a₁ := b) (a₂ := .sMinus (.c ⟨j, hj⟩)) hb
              exact hij
            · obtain ⟨ha, hb⟩ := Prod.mk.inj he
              obtain rfl := hinj (a₁ := a) (a₂ := .x ⟨i, hi⟩) ha
              obtain rfl := hinj (a₁ := b) (a₂ := .sMinus (.b ⟨j, hj⟩)) hb
              exact hij
          · cases hif
      · intro hh
        cases a <;> cases b <;> simp only [k4FreeHalf] at hh
        · rename_i i u
          cases u <;> simp only [k4FreeSideHit] at hh
          · exact Or.inl (Or.inr ⟨i.1, i.2, Or.inl rfl⟩)
          · rename_i j
            right; refine ⟨φ[j.1], j.1, hzip.mpr ⟨j.2, rfl⟩, dv[i.1], i.1, hzip.mpr ⟨i.2, rfl⟩, ?_⟩
            rw [List.mem_ite_nil_right]
            exact ⟨(cnfApp_iff_any hpos i j).mp hh, by simp [k4FreeCode, k4FreeCodeSide]⟩
          · rename_i j
            right; refine ⟨φ[j.1], j.1, hzip.mpr ⟨j.2, rfl⟩, dv[i.1], i.1, hzip.mpr ⟨i.2, rfl⟩, ?_⟩
            rw [List.mem_ite_nil_right]
            exact ⟨(cnfApp_iff_any hpos i j).mp hh, by simp [k4FreeCode, k4FreeCodeSide]⟩
        · rename_i i v
          cases v <;> simp only [k4FreeSideHit] at hh
          · exact Or.inl (Or.inr ⟨i.1, i.2, Or.inr rfl⟩)
          · rename_i j
            right; refine ⟨φ[j.1], j.1, hzip.mpr ⟨j.2, rfl⟩, dv[i.1], i.1, hzip.mpr ⟨i.2, rfl⟩, ?_⟩
            rw [List.mem_ite_nil_right]
            exact ⟨(cnfApp_iff_any hpos i j).mp hh, by simp [k4FreeCode, k4FreeCodeSide]⟩
          · rename_i j
            right; refine ⟨φ[j.1], j.1, hzip.mpr ⟨j.2, rfl⟩, dv[i.1], i.1, hzip.mpr ⟨i.2, rfl⟩, ?_⟩
            rw [List.mem_ite_nil_right]
            exact ⟨(cnfApp_iff_any hpos i j).mp hh, by simp [k4FreeCode, k4FreeCodeSide]⟩
        · rename_i u v
          exact Or.inl (Or.inl ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩)
    rw [Graph.toSimpleGraph_adj, hmem_half u v, hmem_half v u, ← k4FreeAdj_iff]
    exact ⟨And.right, fun h ↦ ⟨hinj.ne h.ne, h⟩⟩

/-- For `p ≥ 2`, every graph emitted by `toK4FreeDiam2 p q` is `K_4`-free and has diameter `2`. -/
theorem cliqueFree_and_ediam_toK4FreeDiam2 {p q : ℕ} (hp : 2 ≤ p) (φ : CNF ℕ) :
    (toK4FreeDiam2 p q φ).induced.CliqueFree 4 ∧ (toK4FreeDiam2 p q φ).induced.ediam = 2 := by
  by_cases hpos : OneSAT.positiveCheck φ = true
  · let Gφ : Graph := { vertices := k4FreeBuildVertices p q φ, edges := k4FreeBuildEdges p q φ }
    have hG : toK4FreeDiam2 p q φ = Gφ := by unfold toK4FreeDiam2; simp [Gφ, hpos]
    rw [hG]
    have hiso : k4FreeGraph p q (cnfApp φ) ≃g Gφ.induced := k4FreeBuildIso p q hpos
    have hcf : (k4FreeGraph p q (cnfApp φ)).CliqueFree 4 :=
      cliqueFree_four_k4FreeGraph p q (cnfApp φ)
    have hed : (k4FreeGraph p q (cnfApp φ)).ediam = 2 :=
      ediam_k4FreeGraph_eq_two hp (cnfApp φ)
    have hcf' : Gφ.induced.CliqueFree 4 := by
      rw [cliqueFree_iff_isEmpty_copy_top_fin] at hcf ⊢
      exact ⟨fun f ↦ hcf.false
        ⟨hiso.symm.toHom.comp f.toHom, hiso.symm.injective.comp f.injective⟩⟩
    have hed_le : ∀ {U₁ U₂ : Type} {G₁ : _root_.SimpleGraph U₁} {G₂ : _root_.SimpleGraph U₂},
        G₁ ≃g G₂ → G₂.ediam ≤ G₁.ediam := fun {U₁ U₂ G₁ G₂} e ↦
      ediam_le_iff.mpr fun a b ↦
        (show G₂.edist a b ≤ G₁.edist (e.symm a) (e.symm b) by
          refine le_sInf ?_
          rintro _ ⟨w, rfl⟩
          have hw := G₂.edist_le (w.map e.toHom)
          simpa using hw).trans edist_le_ediam
    exact ⟨hcf', (le_antisymm (hed_le hiso) (hed_le hiso.symm)).trans hed⟩
  · have hG : toK4FreeDiam2 p q φ = k4FreeRejectP3 := by
      unfold toK4FreeDiam2; simp [hpos]
    rw [hG]
    exact ⟨(cliqueFreeFourBool_eq_true_iff k4FreeRejectP3).mp (by decide),
      (diamTwoBool_eq_true_iff k4FreeRejectP3).mp (by decide)⟩

/-- Exact reduction correctness of `toK4FreeDiam2 p q` for `p, q ≥ 2`: `φ ∈ PositiveNAESAT` iff
`(toK4FreeDiam2 p q φ).induced` is contractible to `K_{p,q}`. -/
theorem toK4FreeDiam2_contractible_iff {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (φ : CNF ℕ) :
    φ ∈ PositiveNAESAT ↔
      IsContractibleTo (toK4FreeDiam2 p q φ).induced (completeBipartiteGraph (Fin p) (Fin q)) := by
  by_cases hpos : OneSAT.positiveCheck φ = true
  · have hG : toK4FreeDiam2 p q φ =
        { vertices := k4FreeBuildVertices p q φ, edges := k4FreeBuildEdges p q φ } := by
      unfold toK4FreeDiam2; simp [hpos]
    rw [hG, ← posNAESatisfiable_cnfApp_iff hpos, ← k4FreeGraph_contractible_iff_posNAESat hp hq]
    exact isContractibleTo_congr_left (k4FreeBuildIso p q hpos)
  · have hG : toK4FreeDiam2 p q φ = k4FreeRejectP3 := by
      unfold toK4FreeDiam2; simp [hpos]
    rw [hG]
    refine ⟨fun h ↦ (hpos h.1).elim, fun hc ↦ ?_⟩
    have hle : Fintype.card (Fin p ⊕ Fin q) ≤
        Fintype.card {v // v ∈ k4FreeRejectP3.vertices} := hc.card_le
    rw [Graph.card_vertexSubtype, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle
    have h3 : k4FreeRejectP3.vertices.toFinset.card = 3 := by decide
    omega

/-- Exact reduction correctness of `toK4FreeDiam2C4` for `C_4`-Contractibility. -/
theorem toK4FreeDiam2C4_contractible_iff (φ : CNF ℕ) :
    φ ∈ PositiveNAESAT ↔ IsContractibleTo (toK4FreeDiam2C4 φ).induced (cycleGraph 4) :=
  (toK4FreeDiam2_contractible_iff (by omega) (by omega) φ).trans
    (isContractibleTo_congr_right bicliqueTwoTwoIsoCycleFour)

/-- **Remark generalization** (`main-arXiv.tex:658`): for all `p, q ≥ 2`, `K_{p,q}`-Contractibility
is `NP`-complete on `K_4`-free graphs of diameter `2`. -/
theorem k4Free_diam2_biclique_contractibility_npComplete {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    NPComplete encGraph (K4FreeDiam2BicliqueContractibility p q) := by
  have hclass_NP : {G : Graph | G.induced.CliqueFree 4 ∧ G.induced.ediam = 2} ∈ NP encGraph :=
    P_subset_NP ⟨fun G ↦ cliqueFreeFourBool G && diamTwoBool G,
      computableInPolyTime_cliqueFreeFourBool.bool_and' computableInPolyTime_diamTwoBool,
      fun G ↦ by rw [Set.mem_ofPred_eq, Bool.and_eq_true, cliqueFreeFourBool_eq_true_iff,
        diamTwoBool_eq_true_iff]⟩
  have h := npComplete_restricted_graphContractibility hclass_NP positiveNAESAT_npHard
    (computableInPolyTime_toK4FreeDiam2 p q) (cliqueFree_and_ediam_toK4FreeDiam2 hp)
    (toK4FreeDiam2_contractible_iff hp hq)
  have hset : {G : Graph | (G.induced.CliqueFree 4 ∧ G.induced.ediam = 2) ∧
      IsContractibleTo G.induced (completeBipartiteGraph (Fin p) (Fin q))} =
      K4FreeDiam2BicliqueContractibility p q := Set.ext fun _ ↦ and_assoc
  exact hset ▸ h

/-- **Remark generalization (promise formulation)** (`main-arXiv.tex:658`): for all `p, q ≥ 2`,
`K_{p,q}`-Contractibility promised to `K_4`-free graphs of diameter `2` lies in `PromiseNP` and is
`PromiseProblem.NPHard`. -/
theorem k4Free_diam2_biclique_contractibility_promise_npHard {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    k4FreeDiam2BicliqueContractibilityPromise p q ∈ PromiseNP encGraph ∧
      PromiseProblem.NPHard encGraph (k4FreeDiam2BicliqueContractibilityPromise p q) :=
  ⟨restricted_graphContractibility_mem_PromiseNP _ _,
   promiseNPHard_restricted_graphContractibility positiveNAESAT_npHard
     (computableInPolyTime_toK4FreeDiam2 p q) (cliqueFree_and_ediam_toK4FreeDiam2 hp)
     (toK4FreeDiam2_contractible_iff hp hq)⟩

/-- **Theorem 3** (, `main-arXiv.tex:613-616`):
`C_4`-Contractibility is `NP`-complete on `K_4`-free graphs of diameter `2`. -/
theorem k4Free_diam2_c4_contractibility_npComplete :
    NPComplete encGraph (K4FreeDiam2CycleContractibility 4) := by
  have hset : K4FreeDiam2CycleContractibility 4 = K4FreeDiam2BicliqueContractibility 2 2 :=
    Set.ext fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      (isContractibleTo_congr_right bicliqueTwoTwoIsoCycleFour).symm
  rw [hset]
  exact k4Free_diam2_biclique_contractibility_npComplete (by omega) (by omega)

/-- **Theorem 3 (`SimpleGraph.diam = 2` spelling)** (,
`main-arXiv.tex:613-616`): `C_4`-Contractibility is `NP`-complete on
`{G | G.induced.CliqueFree 4 ∧ G.induced.diam = 2}`. -/
theorem k4Free_diam2_nat_c4_contractibility_npComplete :
    NPComplete encGraph
      {G : Graph | G.induced.CliqueFree 4 ∧ G.induced.diam = 2 ∧
        IsContractibleTo G.induced (cycleGraph 4)} := by
  have hset : {G : Graph | G.induced.CliqueFree 4 ∧ G.induced.diam = 2 ∧
      IsContractibleTo G.induced (cycleGraph 4)} = K4FreeDiam2CycleContractibility 4 :=
    Set.ext fun _ ↦ (mem_cliqueFreeDiamGraphContractibility_iff_diam (by decide)).symm
  exact hset ▸ k4Free_diam2_c4_contractibility_npComplete

/-- **Theorem 3 (promise formulation)** (, `main-arXiv.tex:613-616`):
`C_4`-Contractibility promised to `K_4`-free graphs of diameter `2` lies in `PromiseNP` and is
`PromiseProblem.NPHard`. -/
theorem k4Free_diam2_c4_contractibility_promise_npHard :
    k4FreeDiam2CycleContractibilityPromise 4 ∈ PromiseNP encGraph ∧
      PromiseProblem.NPHard encGraph (k4FreeDiam2CycleContractibilityPromise 4) :=
  ⟨restricted_graphContractibility_mem_PromiseNP _ _,
   promiseNPHard_restricted_graphContractibility positiveNAESAT_npHard
     (computableInPolyTime_toK4FreeDiam2 2 2) (cliqueFree_and_ediam_toK4FreeDiam2 (by omega))
     toK4FreeDiam2C4_contractible_iff⟩

/-- Non-vacuity witness for Theorem 3: concrete non-degenerate `K_4`-free diameter-`2` graphs on
3-variable formulas separating yes- and no-instances of `C_4`-Contractibility. -/
theorem k4Free_diam2_c4_nonvacuity_witness :
    let φYes : CNF ℕ := [[(0, true), (1, true), (2, true)]]
    let φNo : CNF ℕ := [[(0, true), (1, true)], [(1, true), (2, true)], [(0, true), (2, true)]]
    toK4FreeDiam2C4 φYes ∈ K4FreeDiam2CycleContractibility 4 ∧
      (toK4FreeDiam2C4 φNo).induced.CliqueFree 4 ∧
      (toK4FreeDiam2C4 φNo).induced.ediam = 2 ∧
      toK4FreeDiam2C4 φNo ∉ CycleContractibility 4 := by
  have ⟨hcfY, hedY⟩ := cliqueFree_and_ediam_toK4FreeDiam2 (p := 2) (q := 2) (by omega)
    [[(0, true), (1, true), (2, true)]]
  have ⟨hcfN, hedN⟩ := cliqueFree_and_ediam_toK4FreeDiam2 (p := 2) (q := 2) (by omega)
    [[(0, true), (1, true)], [(1, true), (2, true)], [(0, true), (2, true)]]
  refine ⟨⟨hcfY, hedY, (toK4FreeDiam2C4_contractible_iff _).mp
      ⟨rfl, fun v ↦ v == 0, by decide⟩⟩,
    hcfN, hedN, fun hc ↦ ?_⟩
  obtain ⟨_, σ, hσ⟩ := mem_positiveNAESAT_iff.mp ((toK4FreeDiam2C4_contractible_iff _).mpr hc)
  have hneq : ∀ {a b : ℕ},
      ((∃ v, (v, true) ∈ [(a, true), (b, true)] ∧ σ v = true) ∧
       (∃ v, (v, true) ∈ [(a, true), (b, true)] ∧ σ v = false)) → σ a ≠ σ b := by
    rintro a b ⟨⟨u, hu, htu⟩, ⟨v, hv, hfv⟩⟩ heq
    simp only [List.mem_cons, Prod.mk.injEq, and_true, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      exact Bool.false_ne_true (by simp_all)
  have n01 := hneq (hσ [(0, true), (1, true)] (by simp))
  have n12 := hneq (hσ [(1, true), (2, true)] (by simp))
  have n02 := hneq (hσ [(0, true), (2, true)] (by simp))
  revert n01 n12 n02
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> decide

end Papers.arxiv_2206_07358
