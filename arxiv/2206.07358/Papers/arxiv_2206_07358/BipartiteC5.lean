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
# C₅-Contractibility on Bipartite Graphs (Section 3, Theorem 1)

Formalizes Section 3 and proves Theorem 1 of Krithika, Sharma, and Tale (`arXiv:2206.07358`):
`C_5`-Contractibility is `NP`-complete on bipartite graphs.

## Main definitions

* `Papers.arxiv_2206_07358.C5HVert`, `Papers.arxiv_2206_07358.c5HGraph`: the intermediate
  non-bipartite graph `H` constructed from a positive NAE-SAT instance (`main-arXiv.tex:313-320`).
* `Papers.arxiv_2206_07358.C5GVert`, `Papers.arxiv_2206_07358.c5GGraph`: the bipartite graph `G`
  obtained from `H` by selectively subdividing monochromatic edges (`main-arXiv.tex:322-330`).
* `Papers.arxiv_2206_07358.toBipartiteC5`: polynomial-time reduction `CNF ℕ → Graph` from
  `PositiveNAESAT` to `BipartiteCycleContractibility 5`.

## Main results

* `Papers.arxiv_2206_07358.isBipartite_c5GGraph`: `G` is bipartite (`main-arXiv.tex:330`).
* `Papers.arxiv_2206_07358.c5HGraph_contractible_iff_c5GGraph`: Lemma 1.
* `Papers.arxiv_2206_07358.obs_c5_bipart`: Observation 1.
* `Papers.arxiv_2206_07358.obs_c5H_prop`: Observation 2.
* `Papers.arxiv_2206_07358.c5H_base_pairwise_diff_witness`,
  `Papers.arxiv_2206_07358.c5G_base_pairwise_diff_witness`: Lemma 2.
* `Papers.arxiv_2206_07358.c5HGraph_contractible_of_posNAESat`: Lemma 3.
* `Papers.arxiv_2206_07358.posNAESat_of_c5HGraph_contractible`: Lemma 4.
* `Papers.arxiv_2206_07358.bipartite_c5_contractibility_npComplete`,
  `Papers.arxiv_2206_07358.bipartite_c5_contractibility_promise_npHard`,
  `Papers.arxiv_2206_07358.c5_contractibility_npComplete`: Theorem 1.
-/

public section

namespace Papers.arxiv_2206_07358

open PaperLib.SimpleGraph PaperLib.Computability _root_.SimpleGraph Cslib.Complexity Cslib.Logic.PL
  Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Construction of `H` and `G` (Section 3.1) -/

/-- Vertex set of the intermediate graph `H` in Section 3.1 (`main-arXiv.tex:315-318`): base cycle
`V_α = {α^0, …, α^4}`, variable 5-cycles `C^i = (x^0_i, …, x^4_i)`, and clause vertices `c_j, b_j`.
-/
inductive C5HVert (N M : ℕ) : Type
  /-- Base-cycle vertex `α^p` (`p ∈ {0, 1, 2, 3, 4}`). -/
  | alpha (p : Fin 5)
  /-- Variable-gadget vertex `x^p_i` (`i ∈ [N]`, `p ∈ {0, 1, 2, 3, 4}`). -/
  | x (i : Fin N) (p : Fin 5)
  /-- Positive clause vertex `c_j` (`j ∈ [M]`). -/
  | c (j : Fin M)
  /-- Negative clause vertex `b_j` (`j ∈ [M]`). -/
  | b (j : Fin M)
  deriving DecidableEq, Fintype

private def c5HHalf {N M : ℕ} (app : Fin N → Fin M → Prop) : C5HVert N M → C5HVert N M → Prop
  | .alpha p, .alpha q => (cycleGraph 5).Adj p q
  | .x i p, .x i' q => i = i' ∧ (cycleGraph 5).Adj p q
  | .x _ p, .alpha q => q = p ∨ q = p + 1
  | .c _, .alpha q => q = 0 ∨ q = 2
  | .b _, .alpha q => q = 2 ∨ q = 4
  | .x i p, .c j => p = 1 ∧ app i j
  | .x i p, .b j => p = 2 ∧ app i j
  | _, _ => False

/-- The intermediate non-bipartite graph `H` of Section 3.1 (`main-arXiv.tex:313-320`). -/
def c5HGraph {N M : ℕ} (app : Fin N → Fin M → Prop) : _root_.SimpleGraph (C5HVert N M) :=
  _root_.SimpleGraph.fromRel (c5HHalf app)

private lemma c5HAdj_iff {N M : ℕ} {app : Fin N → Fin M → Prop} {u v : C5HVert N M} :
    (c5HGraph app).Adj u v ↔ c5HHalf app u v ∨ c5HHalf app v u := by
  change u ≠ v ∧ (c5HHalf app u v ∨ c5HHalf app v u) ↔ _
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  rcases h with h | h <;> cases u <;> simp [c5HHalf] at h

/-- Subset `V_α = {α^0, α^1, α^2, α^3, α^4}` of `V(H)` (`main-arXiv.tex:315`). -/
def c5SetVAlpha (N M : ℕ) : Set (C5HVert N M) :=
  {u | ∃ p : Fin 5, u = .alpha p}

/-- Subset `X^p = {x^p_i | i ∈ [N]}` of `V(H)` (`main-arXiv.tex:322`). -/
def c5SetX (N M : ℕ) (p : Fin 5) : Set (C5HVert N M) :=
  {u | ∃ i : Fin N, u = .x i p}

/-- Subset `Y^c = {c_j | j ∈ [M]}` of `V(H)` (`main-arXiv.tex:322`). -/
def c5SetYc (N M : ℕ) : Set (C5HVert N M) :=
  {u | ∃ j : Fin M, u = .c j}

/-- Subset `Y^b = {b_j | j ∈ [M]}` of `V(H)` (`main-arXiv.tex:322`). -/
def c5SetYb (N M : ℕ) : Set (C5HVert N M) :=
  {u | ∃ j : Fin M, u = .b j}

/-- Bipartition side of `V(H)` (`true` for `L = {α^0, α^2, α^4} ∪ X^1 ∪ X^3`, `false` for
`R = {α^1, α^3} ∪ X^0 ∪ X^2 ∪ X^4 ∪ Y^c ∪ Y^b`; `main-arXiv.tex:322`). -/
def c5HPart {N M : ℕ} : C5HVert N M → Bool
  | .alpha p => p == 0 || p == 2 || p == 4
  | .x _ p => p == 1 || p == 3
  | .c _ => false
  | .b _ => false

/-- The edges of `H` subdivided to form `G` (items 5–7, `main-arXiv.tex:324-327`): `α^0 α^4`,
`x^0_i x^4_i`, `x^p_i α^{p+1}` for `p ∈ {0, 1, 2, 3}`, and `x^2_i b_j` whenever `X_i ∈ C_j`. -/
inductive C5SubEdge (N M : ℕ) : Type
  /-- Subdivision vertex `λ(α^0, α^4)`. -/
  | alpha04
  /-- Subdivision vertex `λ(x^0_i, x^4_i)`. -/
  | x04 (i : Fin N)
  /-- Subdivision vertex `λ(x^p_i, α^{p+1})` for `p ∈ {0, 1, 2, 3}`. -/
  | xAlpha (i : Fin N) (p : Fin 4)
  /-- Subdivision vertex `λ(x^2_i, b_j)` (present when `app i j`). -/
  | x2b (i : Fin N) (j : Fin M)
  deriving DecidableEq, Fintype

/-- Whether a subdivision tag `e : C5SubEdge N M` is active in `G` for incidence `app`. -/
def C5SubEdge.Active {N M : ℕ} (app : Fin N → Fin M → Prop) : C5SubEdge N M → Prop
  | .alpha04 => True
  | .x04 _ => True
  | .xAlpha _ _ => True
  | .x2b i j => app i j

/-- First endpoint in `V(H)` of a subdivided edge. -/
def C5SubEdge.fst {N M : ℕ} : C5SubEdge N M → C5HVert N M
  | .alpha04 => .alpha 0
  | .x04 i => .x i 0
  | .xAlpha i p => .x i ⟨p.1, by omega⟩
  | .x2b i _ => .x i 2

/-- Second endpoint in `V(H)` of a subdivided edge. -/
def C5SubEdge.snd {N M : ℕ} : C5SubEdge N M → C5HVert N M
  | .alpha04 => .alpha 4
  | .x04 i => .x i 4
  | .xAlpha _ p => .alpha ⟨p.1 + 1, by omega⟩
  | .x2b _ j => .b j

/-- Common neighbor `w'` in `G` of `e.fst` and `e.snd` forming the length-2 bypass path of Lemma 1
(`main-arXiv.tex:356`). -/
def C5SubEdge.bypass {N M : ℕ} (i₀ : Fin N) : C5SubEdge N M → C5HVert N M
  | .alpha04 => .x i₀ 4
  | .x04 _ => .alpha 0
  | .xAlpha i p => .x i ⟨p.1 + 1, by omega⟩
  | .x2b _ _ => .alpha 2

/-- Vertex set of the bipartite graph `G` in Section 3.1 (`main-arXiv.tex:322-328`): original
vertices `V(H)` plus one subdivision vertex `λ(u, v)` per active monochromatic edge. -/
abbrev C5GVert {N M : ℕ} (app : Fin N → Fin M → Prop) : Type :=
  C5HVert N M ⊕ {e : C5SubEdge N M // e.Active app}

private def c5GHalf {N M : ℕ} (app : Fin N → Fin M → Prop) :
    C5GVert app → C5GVert app → Prop
  | .inl u, .inl v => (c5HGraph app).Adj u v ∧ c5HPart u ≠ c5HPart v
  | .inr e, .inl u => u = e.1.fst ∨ u = e.1.snd
  | _, _ => False

/-- The bipartite graph `G` of Section 3.1 (`main-arXiv.tex:322-330`). -/
def c5GGraph {N M : ℕ} (app : Fin N → Fin M → Prop) : _root_.SimpleGraph (C5GVert app) :=
  _root_.SimpleGraph.fromRel (c5GHalf app)

private lemma c5GAdj_orig_orig {N M : ℕ} {app : Fin N → Fin M → Prop} {u v : C5HVert N M} :
    (c5GGraph app).Adj (.inl u) (.inl v) ↔ (c5HGraph app).Adj u v ∧ c5HPart u ≠ c5HPart v := by
  change Sum.inl u ≠ Sum.inl v ∧
    (((c5HGraph app).Adj u v ∧ c5HPart u ≠ c5HPart v) ∨
     ((c5HGraph app).Adj v u ∧ c5HPart v ≠ c5HPart u)) ↔ _
  refine ⟨fun ⟨_, h⟩ ↦ h.elim id fun ⟨ha, hp⟩ ↦ ⟨ha.symm, hp.symm⟩,
    fun ⟨ha, hp⟩ ↦ ⟨fun h ↦ ha.ne (Sum.inl.inj h), Or.inl ⟨ha, hp⟩⟩⟩

private lemma c5GAdj_sub_orig {N M : ℕ} {app : Fin N → Fin M → Prop}
    {e : {e : C5SubEdge N M // e.Active app}} {u : C5HVert N M} :
    (c5GGraph app).Adj (.inr e) (.inl u) ↔ u = e.1.fst ∨ u = e.1.snd := by
  simp [c5GGraph, _root_.SimpleGraph.fromRel_adj, c5GHalf]

private lemma c5GAdj_sub_sub {N M : ℕ} {app : Fin N → Fin M → Prop}
    (e₁ e₂ : {e : C5SubEdge N M // e.Active app}) :
    ¬ (c5GGraph app).Adj (.inr e₁) (.inr e₂) := by
  simp [c5GGraph, _root_.SimpleGraph.fromRel_adj, c5GHalf]

private lemma c5SubEdge_part_eq {N M : ℕ} (e : C5SubEdge N M) :
    c5HPart e.fst = c5HPart e.snd := by
  cases e with
  | alpha04 => rfl
  | x04 _ => rfl
  | xAlpha _ p => fin_cases p <;> rfl
  | x2b _ _ => rfl

private lemma c5SubEdge_adj_H {N M : ℕ} {app : Fin N → Fin M → Prop}
    (e : {e : C5SubEdge N M // e.Active app}) :
    (c5HGraph app).Adj e.1.fst e.1.snd := by
  rcases e with ⟨e, he⟩
  rw [c5HAdj_iff]
  cases e with
  | alpha04 => exact Or.inl (by change (cycleGraph 5).Adj 0 4; decide)
  | x04 i => exact Or.inl ⟨rfl, by decide⟩
  | xAlpha i p =>
    left; fin_cases p <;> simp only [C5SubEdge.fst, C5SubEdge.snd, c5HHalf] <;> decide
  | x2b i j => exact Or.inl ⟨rfl, he⟩

private lemma c5H_same_part_iff_subEdge {N M : ℕ} {app : Fin N → Fin M → Prop}
    {u v : C5HVert N M} (hadj : (c5HGraph app).Adj u v) (hpart : c5HPart u = c5HPart v) :
    ∃ e : {e : C5SubEdge N M // e.Active app},
      (u = e.1.fst ∧ v = e.1.snd) ∨ (u = e.1.snd ∧ v = e.1.fst) := by
  have hhalf : ∀ {a b : C5HVert N M}, c5HHalf app a b → c5HPart a = c5HPart b →
      ∃ e : {e : C5SubEdge N M // e.Active app},
        (a = e.1.fst ∧ b = e.1.snd) ∨ (a = e.1.snd ∧ b = e.1.fst) := by
    intro a b hab hp
    cases a <;> cases b <;> simp only [c5HHalf] at hab
    · rename_i p q
      have h04 : (p = 0 ∧ q = 4) ∨ (p = 4 ∧ q = 0) := by
        simp only [c5HPart] at hp
        revert hab hp; fin_cases p <;> fin_cases q <;> decide
      exact ⟨⟨.alpha04, trivial⟩, h04.imp
        (fun ⟨h1, h2⟩ ↦ ⟨by simp [h1, C5SubEdge.fst], by simp [h2, C5SubEdge.snd]⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨by simp [h1, C5SubEdge.snd], by simp [h2, C5SubEdge.fst]⟩)⟩
    · rename_i i p q
      have hpq : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 4) := by
        simp only [c5HPart] at hp
        revert hab hp; fin_cases p <;> fin_cases q <;> decide
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨.xAlpha i 0, trivial⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨.xAlpha i 1, trivial⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨.xAlpha i 2, trivial⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨.xAlpha i 3, trivial⟩, Or.inl ⟨rfl, rfl⟩⟩
    · rename_i i p i' q
      rcases hab with ⟨rfl, hab⟩
      have h04 : (p = 0 ∧ q = 4) ∨ (p = 4 ∧ q = 0) := by
        simp only [c5HPart] at hp
        revert hab hp; fin_cases p <;> fin_cases q <;> decide
      exact ⟨⟨.x04 i, trivial⟩, h04.imp
        (fun ⟨h1, h2⟩ ↦ ⟨by simp [h1, C5SubEdge.fst], by simp [h2, C5SubEdge.snd]⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨by simp [h1, C5SubEdge.snd], by simp [h2, C5SubEdge.fst]⟩)⟩
    · rename_i i p j
      rcases hab with ⟨rfl, _⟩
      simp [c5HPart] at hp
    · rename_i i p j
      rcases hab with ⟨rfl, happ⟩
      exact ⟨⟨.x2b i j, happ⟩, Or.inl ⟨rfl, rfl⟩⟩
    · rename_i j q
      rcases hab with rfl | rfl <;> simp [c5HPart] at hp
    · rename_i j q
      rcases hab with rfl | rfl <;> simp [c5HPart] at hp
  rcases c5HAdj_iff.mp hadj with h | h
  · exact hhalf h hpart
  · obtain ⟨e, he⟩ := hhalf h hpart.symm
    exact ⟨e, (he.imp And.symm And.symm).symm⟩

/-- Explicit 2-coloring `{L, R}` proving that the Section 3.1 graph `G` is bipartite
(`main-arXiv.tex:330`). -/
theorem isBipartite_c5GGraph {N M : ℕ} (app : Fin N → Fin M → Prop) :
    (c5GGraph app).IsBipartite := by
  let col : C5GVert app → Fin 2
    | .inl u => if c5HPart u then 0 else 1
    | .inr e => if c5HPart e.1.fst then 1 else 0
  refine ⟨Coloring.mk col fun {a b} hab ↦ ?_⟩
  rcases a with u | e <;> rcases b with v | e'
  · have ⟨_, hp⟩ := c5GAdj_orig_orig.mp hab
    cases h1 : c5HPart u <;> cases h2 : c5HPart v <;> simp_all [col]
  · have h := c5GAdj_sub_orig.mp hab.symm
    have hpe := c5SubEdge_part_eq e'.1
    rcases h with rfl | rfl
    · cases h1 : c5HPart e'.1.fst <;> simp [col, h1]
    · cases h1 : c5HPart e'.1.fst <;> simp [col, h1, ← hpe]
  · have h := c5GAdj_sub_orig.mp hab
    have hpe := c5SubEdge_part_eq e.1
    rcases h with rfl | rfl
    · cases h1 : c5HPart e.1.fst <;> simp [col, h1]
    · cases h1 : c5HPart e.1.fst <;> simp [col, h1, ← hpe]
  · exact (c5GAdj_sub_sub e e' hab).elim

/-! ### 2. Section 3.2: Equivalence of `H` and `G` (Lemma 1) -/

/-- `G` always contracts onto `H` by contracting each subdivision vertex `λ(u, v)` into `u`
(`main-arXiv.tex:352`). -/
theorem c5GGraph_isContractibleTo_c5HGraph {N M : ℕ} (app : Fin N → Fin M → Prop) :
    IsContractibleTo (c5GGraph app) (c5HGraph app) := by
  let ψ : C5GVert app → C5HVert N M
    | .inl u => u
    | .inr e => e.1.fst
  refine ⟨ψ, (isContractionMap_iff_forall_ne _ _ ψ).mpr
    ⟨fun u ↦ ⟨.inl u, rfl⟩, fun u ↦ ?_, fun u v hne ↦ ?_⟩⟩
  · rw [connected_iff]
    refine ⟨fun a b ↦ ?_, ⟨⟨.inl u, rfl⟩⟩⟩
    have hto : ∀ w : ↥(ψ ⁻¹' {u}),
        ((c5GGraph app).induce (ψ ⁻¹' {u})).Reachable w ⟨.inl u, rfl⟩ := by
      rintro ⟨x | e, hw⟩
      · cases (hw : x = u); exact .refl _
      · exact Adj.reachable (c5GAdj_sub_orig.mpr (Or.inl (hw : e.1.fst = u).symm))
    exact (hto a).trans (hto b).symm
  · constructor
    · intro huv
      by_cases hp : c5HPart u = c5HPart v
      · obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := c5H_same_part_iff_subEdge huv hp
        · exact ⟨.inr e, rfl, .inl e.1.snd, rfl, c5GAdj_sub_orig.mpr (Or.inr rfl)⟩
        · exact ⟨.inl e.1.snd, rfl, .inr e, rfl, (c5GAdj_sub_orig.mpr (Or.inr rfl)).symm⟩
      · exact ⟨.inl u, rfl, .inl v, rfl, c5GAdj_orig_orig.mpr ⟨huv, hp⟩⟩
    · rintro ⟨a, rfl, b, rfl, hab⟩
      rcases a with x | e <;> rcases b with y | e'
      · exact (c5GAdj_orig_orig.mp hab).1
      · rcases c5GAdj_sub_orig.mp hab.symm with rfl | rfl
        · exact (hne rfl).elim
        · exact (c5SubEdge_adj_H e').symm
      · rcases c5GAdj_sub_orig.mp hab with rfl | rfl
        · exact (hne rfl).elim
        · exact c5SubEdge_adj_H e
      · exact (c5GAdj_sub_sub e e' hab).elim

private lemma c5SubEdge_bypass_adj {N M : ℕ} {app : Fin N → Fin M → Prop} (i₀ : Fin N)
    (e : C5SubEdge N M) :
    (c5GGraph app).Adj (.inl e.fst) (.inl (e.bypass i₀)) ∧
      (c5GGraph app).Adj (.inl e.snd) (.inl (e.bypass i₀)) := by
  refine ⟨c5GAdj_orig_orig.mpr ?_, c5GAdj_orig_orig.mpr ?_⟩
  · cases e with
    | alpha04 => exact ⟨c5HAdj_iff.mpr (Or.inr (Or.inr rfl)), by simp [C5SubEdge.fst,
      C5SubEdge.bypass, c5HPart]⟩
    | x04 i => exact ⟨c5HAdj_iff.mpr (Or.inl (Or.inl rfl)), by simp [C5SubEdge.fst,
      C5SubEdge.bypass, c5HPart]⟩
    | xAlpha i p =>
      refine ⟨c5HAdj_iff.mpr (Or.inl ⟨rfl, ?_⟩), ?_⟩
      · fin_cases p <;> decide
      · fin_cases p <;> simp [C5SubEdge.fst, C5SubEdge.bypass, c5HPart]
    | x2b i j => exact ⟨c5HAdj_iff.mpr (Or.inl (Or.inl rfl)), by simp [C5SubEdge.fst,
      C5SubEdge.bypass, c5HPart]⟩
  · cases e with
    | alpha04 => exact ⟨c5HAdj_iff.mpr (Or.inr (Or.inl rfl)), by simp [C5SubEdge.snd,
      C5SubEdge.bypass, c5HPart]⟩
    | x04 i => exact ⟨c5HAdj_iff.mpr (Or.inl (Or.inr rfl)), by simp [C5SubEdge.snd,
      C5SubEdge.bypass, c5HPart]⟩
    | xAlpha i p =>
      refine ⟨c5HAdj_iff.mpr (Or.inr (Or.inl rfl)), ?_⟩
      fin_cases p <;> simp [C5SubEdge.snd, C5SubEdge.bypass, c5HPart]
    | x2b i j => exact ⟨c5HAdj_iff.mpr (Or.inl (Or.inl rfl)), by simp [C5SubEdge.snd,
      C5SubEdge.bypass, c5HPart]⟩

/-- Deleting subdivision vertices `V(G) \ V(H)` from any `C_5`-witness structure `𝒲` of `G` yields a
`C_5`-witness structure `𝒲'` of `H` (Lemma 1 backward step, `main-arXiv.tex:354-358`). -/
theorem restrict_c5GGraph_to_c5HGraph {N M : ℕ} {app : Fin N → Fin M → Prop}
    (hN : 0 < N) {𝒲 : Fin 5 → Set (C5GVert app)}
    (h𝒲 : IsWitnessStructure (c5GGraph app) (cycleGraph 5) 𝒲) :
    IsWitnessStructure (c5HGraph app) (cycleGraph 5) (fun k ↦ Sum.inl ⁻¹' 𝒲 k) := by
  let i₀ : Fin N := ⟨0, hN⟩
  have hsub_end : ∀ {k : Fin 5} (e : {e : C5SubEdge N M // e.Active app}),
      Sum.inr e ∈ 𝒲 k → Sum.inl e.1.fst ∈ 𝒲 k ∨ Sum.inl e.1.snd ∈ 𝒲 k := by
    intro k e hek
    have hnb : ∀ z : C5GVert app, (c5GGraph app).Adj (.inr e) z →
        z = .inl e.1.fst ∨ z = .inl e.1.snd := by
      rintro (u | e') hadj
      · exact (c5GAdj_sub_orig.mp hadj).imp (congrArg Sum.inl) (congrArg Sum.inl)
      · exact (c5GAdj_sub_sub e e' hadj).elim
    rcases isSingletonWitnessSet_or_isBigWitnessSet h𝒲 k with ⟨z, hz⟩ | hbig
    · have hze : z = .inr e := (Set.mem_singleton_iff.mp (hz ▸ hek)).symm
      rw [hze] at hz
      have ⟨h1, h2⟩ := c5SubEdge_bypass_adj (app := app) i₀ e.1
      exact (not_singleton_c5_witness_of_commonNeighbor h𝒲 hz hnb h1 h2 (by simp)).elim
    · obtain ⟨z, hzk, hadj⟩ := h𝒲.exists_adj_mem_of_nontrivial hek hbig
      rcases hnb z hadj with rfl | rfl
      · exact Or.inl hzk
      · exact Or.inr hzk
  let 𝒲' : Fin 5 → Set (C5HVert N M) := fun k ↦ Sum.inl ⁻¹' 𝒲 k
  refine ⟨fun k ↦ ?_, fun k₁ k₂ hne ↦ ?_, ?_, fun k₁ k₂ hne ↦ ?_⟩
  · rw [connected_iff]
    have hne' : Nonempty ↥(𝒲' k) := by
      obtain ⟨u | e, hm⟩ := h𝒲.nonempty k
      · exact ⟨⟨u, hm⟩⟩
      · rcases hsub_end e hm with h1 | h2
        · exact ⟨⟨e.1.fst, h1⟩⟩
        · exact ⟨⟨e.1.snd, h2⟩⟩
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, hne'⟩
    obtain ⟨p⟩ := (h𝒲.connected k).preconnected ⟨.inl a, ha⟩ ⟨.inl b, hb⟩
    have hwalk : ∀ (n : ℕ) {x y : ↥(𝒲 k)} (q : ((c5GGraph app).induce (𝒲 k)).Walk x y),
        q.length ≤ n → ∀ (u v : C5HVert N M), x.1 = .inl u → y.1 = .inl v →
        ∀ (hu : u ∈ 𝒲' k) (hv : v ∈ 𝒲' k),
          ((c5HGraph app).induce (𝒲' k)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro n
      induction n with
      | zero =>
        intro x y q hlen u v hxu hyv hu hv
        cases q with
        | nil =>
          cases Sum.inl.inj (hxu.symm.trans hyv)
          exact .refl _
        | cons _ _ => simp at hlen
      | succ n ih =>
        intro x y q hlen u v hxu hyv hu hv
        cases q with
        | nil =>
          cases Sum.inl.inj (hxu.symm.trans hyv)
          exact .refl _
        | @cons x z y hxz q' =>
          have hxz' : (c5GGraph app).Adj x.1 z.1 := hxz
          rw [hxu] at hxz'
          rcases hz_eq : z.1 with w | e
          · rw [hz_eq] at hxz'
            have hw : w ∈ 𝒲' k := by change Sum.inl w ∈ 𝒲 k; rw [← hz_eq]; exact z.2
            have hadjH : ((c5HGraph app).induce (𝒲' k)).Adj ⟨u, hu⟩ ⟨w, hw⟩ :=
              (c5GAdj_orig_orig.mp hxz').1
            exact hadjH.reachable.trans
              (ih q' (by simp only [Walk.length_cons] at hlen; omega) w v hz_eq hyv hw hv)
          · rw [hz_eq] at hxz'
            cases q' with
            | nil => cases hz_eq.symm.trans hyv
            | @cons _ z₂ y hzz₂ q'' =>
              have hzz₂' : (c5GGraph app).Adj z.1 z₂.1 := hzz₂
              rw [hz_eq] at hzz₂'
              rcases hz₂_eq : z₂.1 with w | e₂
              · rw [hz₂_eq] at hzz₂'
                have hw : w ∈ 𝒲' k := by change Sum.inl w ∈ 𝒲 k; rw [← hz₂_eq]; exact z₂.2
                have hlen'' : q''.length ≤ n := by
                  simp only [Walk.length_cons] at hlen; omega
                have hrec := ih q'' hlen'' w v hz₂_eq hyv hw hv
                have heH := c5SubEdge_adj_H e
                rcases c5GAdj_sub_orig.mp hxz'.symm with rfl | rfl <;>
                  rcases c5GAdj_sub_orig.mp hzz₂' with rfl | rfl
                · exact hrec
                · have hstep : ((c5HGraph app).induce (𝒲' k)).Adj ⟨e.1.fst, hu⟩ ⟨e.1.snd, hw⟩ := heH
                  exact hstep.reachable.trans hrec
                · have hstep : ((c5HGraph app).induce (𝒲' k)).Adj ⟨e.1.snd, hu⟩ ⟨e.1.fst, hw⟩ :=
                    heH.symm
                  exact hstep.reachable.trans hrec
                · exact hrec
              · rw [hz₂_eq] at hzz₂'
                exact (c5GAdj_sub_sub e e₂ hzz₂').elim
    exact hwalk p.length p le_rfl a b rfl rfl ha hb
  · exact Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ Set.disjoint_left.mp (h𝒲.disjoint hne) hu₁ hu₂
  · ext u
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact h𝒲.exists_mem (.inl u)
  · rw [h𝒲.adj_iff hne]
    constructor
    · rintro ⟨a, ha, b, hb, hab⟩
      rcases a with u | e <;> rcases b with v | e'
      · exact ⟨u, ha, v, hb, (c5GAdj_orig_orig.mp hab).1⟩
      · have heH := c5SubEdge_adj_H e'
        rcases c5GAdj_sub_orig.mp hab.symm with rfl | rfl
        · rcases hsub_end e' hb with h1 | h2
          · exact (hne (h𝒲.eq_of_mem ha h1)).elim
          · exact ⟨e'.1.fst, ha, e'.1.snd, h2, heH⟩
        · rcases hsub_end e' hb with h1 | h2
          · exact ⟨e'.1.snd, ha, e'.1.fst, h1, heH.symm⟩
          · exact (hne (h𝒲.eq_of_mem ha h2)).elim
      · have heH := c5SubEdge_adj_H e
        rcases c5GAdj_sub_orig.mp hab with rfl | rfl
        · rcases hsub_end e ha with h1 | h2
          · exact (hne (h𝒲.eq_of_mem h1 hb)).elim
          · exact ⟨e.1.snd, h2, e.1.fst, hb, heH.symm⟩
        · rcases hsub_end e ha with h1 | h2
          · exact ⟨e.1.fst, h1, e.1.snd, hb, heH⟩
          · exact (hne (h𝒲.eq_of_mem h2 hb)).elim
      · exact (c5GAdj_sub_sub e e' hab).elim
    · rintro ⟨u, hu, v, hv, huv⟩
      by_cases hp : c5HPart u = c5HPart v
      · obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := c5H_same_part_iff_subEdge huv hp
        · obtain ⟨ke, hke⟩ := h𝒲.exists_mem (.inr e)
          rcases hsub_end e hke with h1 | h2
          · rw [h𝒲.eq_of_mem h1 hu] at hke
            exact ⟨.inr e, hke, .inl e.1.snd, hv, c5GAdj_sub_orig.mpr (Or.inr rfl)⟩
          · rw [h𝒲.eq_of_mem h2 hv] at hke
            exact ⟨.inl e.1.fst, hu, .inr e, hke, (c5GAdj_sub_orig.mpr (Or.inl rfl)).symm⟩
        · obtain ⟨ke, hke⟩ := h𝒲.exists_mem (.inr e)
          rcases hsub_end e hke with h1 | h2
          · rw [h𝒲.eq_of_mem h1 hv] at hke
            exact ⟨.inl e.1.snd, hu, .inr e, hke, (c5GAdj_sub_orig.mpr (Or.inr rfl)).symm⟩
          · rw [h𝒲.eq_of_mem h2 hu] at hke
            exact ⟨.inr e, hke, .inl e.1.fst, hv, c5GAdj_sub_orig.mpr (Or.inl rfl)⟩
      · exact ⟨.inl u, hu, .inl v, hv, c5GAdj_orig_orig.mpr ⟨huv, hp⟩⟩

/-- **Lemma 1** (,
`main-arXiv.tex:347-350`): `H` is contractible to `C_5` if and only if `G` is contractible to `C_5`.
-/
theorem c5HGraph_contractible_iff_c5GGraph {N M : ℕ} {app : Fin N → Fin M → Prop} (hN : 0 < N) :
    IsContractibleTo (c5HGraph app) (cycleGraph 5) ↔
      IsContractibleTo (c5GGraph app) (cycleGraph 5) :=
  ⟨fun hH ↦ (c5GGraph_isContractibleTo_c5HGraph app).trans hH,
   fun hG ↦ by
     obtain ⟨𝒲, h𝒲⟩ := isContractibleTo_iff_exists_isWitnessStructure.mp hG
     exact isContractibleTo_iff_exists_isWitnessStructure.mpr
       ⟨_, restrict_c5GGraph_to_c5HGraph hN h𝒲⟩⟩

/-! ### 3. Section 3.3: Properties of a `C_5`-Witness Structure of `H` (Obs 1–2, Lemma 2) -/

/-- **Observation 1** (, `main-arXiv.tex:366-369`): in any partition `{X, Y}`
of the vertices of an induced `5`-cycle into two nonempty disjoint parts, some edge joins `X` to
`Y`. -/
theorem obs_c5_bipart {V : Type*} {G : _root_.SimpleGraph V} {f : cycleGraph 5 ↪g G}
    {X Y : Set V} (hpart : X ∪ Y = Set.range f) (hdisj : Disjoint X Y)
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y := by
  have hcyc : (cycleGraph 5).Connected := by decide
  have hconn : (G.induce (X ∪ Y)).Connected := by
    rw [hpart, connected_iff]
    refine ⟨fun ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ ↦ ?_, ⟨⟨f 0, 0, rfl⟩⟩⟩
    let emb : cycleGraph 5 →g G.induce (Set.range f) :=
      { toFun := fun p ↦ ⟨f p, p, rfl⟩, map_rel' := fun h ↦ f.map_rel_iff.mpr h }
    exact (hcyc.preconnected i j).map emb
  exact exists_adj_of_connected_of_partition hconn hdisj hX hY

/-- **Observation 2** (, `main-arXiv.tex:373-376`): `X^0, …, X^4, Y^c, Y^b` are
independent sets in `H`, `V_α` is a dominating set in `H`, and the five open-neighborhood inclusions
`X^0 ∪ X^4 ∪ Y^c ⊆ N(α^0)`, `X^1 ∪ X^0 ⊆ N(α^1)`, `X^2 ∪ X^1 ∪ Y^c ∪ Y^b ⊆ N(α^2)`,
`X^3 ∪ X^2 ⊆ N(α^3)`, and `X^4 ∪ X^3 ∪ Y^b ⊆ N(α^4)` hold. -/
theorem obs_c5H_prop {N M : ℕ} (app : Fin N → Fin M → Prop) :
    let H := c5HGraph app
    (∀ p : Fin 5, H.IsIndepSet (c5SetX N M p)) ∧
    H.IsIndepSet (c5SetYc N M) ∧
    H.IsIndepSet (c5SetYb N M) ∧
    IsDominatingSet H (c5SetVAlpha N M) ∧
    c5SetX N M 0 ∪ c5SetX N M 4 ∪ c5SetYc N M ⊆ H.neighborSet (.alpha 0) ∧
    c5SetX N M 1 ∪ c5SetX N M 0 ⊆ H.neighborSet (.alpha 1) ∧
    c5SetX N M 2 ∪ c5SetX N M 1 ∪ c5SetYc N M ∪ c5SetYb N M ⊆ H.neighborSet (.alpha 2) ∧
    c5SetX N M 3 ∪ c5SetX N M 2 ⊆ H.neighborSet (.alpha 3) ∧
    c5SetX N M 4 ∪ c5SetX N M 3 ∪ c5SetYb N M ⊆ H.neighborSet (.alpha 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro p _ ⟨i, rfl⟩ _ ⟨i', rfl⟩ _ hadj
    rw [c5HAdj_iff] at hadj
    rcases hadj with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact (cycleGraph 5).irrefl h
  · rintro _ ⟨j, rfl⟩ _ ⟨j', rfl⟩ _ hadj
    simp [c5HAdj_iff, c5HHalf] at hadj
  · rintro _ ⟨j, rfl⟩ _ ⟨j', rfl⟩ _ hadj
    simp [c5HAdj_iff, c5HHalf] at hadj
  · rintro (p | ⟨i, p⟩ | j | j)
    · exact Or.inl ⟨p, rfl⟩
    · exact Or.inr ⟨.alpha p, ⟨p, rfl⟩, c5HAdj_iff.mpr (Or.inl (Or.inl rfl))⟩
    · exact Or.inr ⟨.alpha 0, ⟨0, rfl⟩, c5HAdj_iff.mpr (Or.inl (Or.inl rfl))⟩
    · exact Or.inr ⟨.alpha 2, ⟨2, rfl⟩, c5HAdj_iff.mpr (Or.inl (Or.inl rfl))⟩
  · rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩) <;>
      exact c5HAdj_iff.mpr (Or.inr (by simp [c5HHalf]))
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;>
      exact c5HAdj_iff.mpr (Or.inr (by simp [c5HHalf]))
  · rintro _ (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) <;>
      exact c5HAdj_iff.mpr (Or.inr (by simp [c5HHalf]))
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;>
      exact c5HAdj_iff.mpr (Or.inr (by simp [c5HHalf]))
  · rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩) <;>
      exact c5HAdj_iff.mpr (Or.inr (by simp [c5HHalf]))

private lemma c5_missing_witness_cases {f : Fin 5 → Fin 5}
    (hstep : ∀ p : Fin 5, f p = f (p + 1) ∨ (cycleGraph 5).Adj (f p) (f (p + 1)))
    (k : Fin 5) (hmiss : ∀ p : Fin 5, f p ≠ k)
    (hdom : ∀ r : Fin 5, ∃ p : Fin 5, f p = r ∨ (cycleGraph 5).Adj (f p) r)
    (hx_left : ∀ r : Fin 5, (∀ p : Fin 5, f p ≠ r) → (∀ p : Fin 5, f p ≠ r + 1) →
      (∃ p : Fin 5, f p = r + 4 ∧ f (p + 1) = r + 4) ∨
      (f 0 = r + 4 ∧ f 2 = r + 4) ∨ (f 2 = r + 4 ∧ f 4 = r + 4))
    (hx_right : ∀ r : Fin 5, (∀ p : Fin 5, f p ≠ r) → (∀ p : Fin 5, f p ≠ r + 4) →
      (∃ p : Fin 5, f p = r + 1 ∧ f (p + 1) = r + 1) ∨
      (f 0 = r + 1 ∧ f 2 = r + 1) ∨ (f 2 = r + 1 ∧ f 4 = r + 1)) : False := by
  -- Shift target by `-k` so the missing vertex is `0 : Fin 5`.
  let g : Fin 5 → Fin 5 := fun p ↦ f p - k
  have hg_miss : ∀ p : Fin 5, g p ≠ 0 := fun p h ↦ hmiss p (sub_eq_zero.mp h)
  have hg_adj : ∀ a b : Fin 5, (cycleGraph 5).Adj (a - k) (b - k) ↔ (cycleGraph 5).Adj a b := by
    intro a b; simp [cycleGraph_adj]
  have hg_step : ∀ p : Fin 5, g p = g (p + 1) ∨ (cycleGraph 5).Adj (g p) (g (p + 1)) := fun p ↦
    (hstep p).imp (fun h ↦ by simp [g, h]) (fun h ↦ (hg_adj _ _).mpr h)
  -- `g` maps `Fin 5` into `{1, 2, 3, 4}`, with step ≤ 1 along `1 - 2 - 3 - 4`.
  have hg_diff : ∀ p : Fin 5,
      (g p).val ≤ (g (p + 1)).val + 1 ∧ (g (p + 1)).val ≤ (g p).val + 1 := by
    intro p
    have hs := hg_step p
    have h1 := hg_miss p; have h2 := hg_miss (p + 1)
    revert hs h1 h2
    generalize g p = a; generalize g (p + 1) = b
    fin_cases a <;> fin_cases b <;> decide
  -- Cannot hit both `1` and `4` because `diam(C_5) = 2 < 4 - 1`.
  have fadd : ∀ (x a b c : Fin 5), a + b = c → x + a + b = x + c := fun x a b c h ↦ by
    rw [add_assoc, h]
  have fadd0 : ∀ (x a b : Fin 5), a + b = 0 → x + a + b = x := fun x a b h ↦ by
    rw [add_assoc, h, add_zero]
  have hnot_14 : ¬ ((∃ a : Fin 5, g a = 1) ∧ (∃ b : Fin 5, g b = 4)) := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hdist : b = a ∨ b = a + 1 ∨ b = a + 2 ∨ a = b + 1 ∨ a = b + 2 := by
      fin_cases a <;> fin_cases b <;> decide
    have hd := hg_diff
    rcases hdist with rfl | rfl | rfl | rfl | rfl
    · exact absurd (ha.symm.trans hb) (by decide)
    · have := (hd a).2; rw [ha, hb] at this; simp at this
    · have h1 := (hd a).2; have h2 := (hd (a + 1)).2
      rw [ha] at h1; rw [fadd a 1 1 2 rfl, hb] at h2; simp at h1 h2; omega
    · have := (hd b).1; rw [ha, hb] at this; simp at this
    · have h1 := (hd b).1; have h2 := (hd (b + 1)).1
      rw [hb] at h1; rw [fadd b 1 1 2 rfl, ha] at h2; simp at h1 h2; omega
  have hsub_eq : ∀ p (c : Fin 5), f p = k + c ↔ g p = c := fun p c ↦ by
    dsimp only [g]
    exact ⟨fun h ↦ by rw [h, add_sub_cancel_left], fun h ↦ by rw [← h, add_sub_cancel]⟩
  by_cases h1 : ∃ a : Fin 5, g a = 1
  · have hno4 : ∀ p : Fin 5, g p ≠ 4 := fun p hp ↦ hnot_14 ⟨h1, ⟨p, hp⟩⟩
    have hf_no4 : ∀ p : Fin 5, f p ≠ k + 4 := fun p hp ↦ hno4 p ((hsub_eq p 4).mp hp)
    have h3 : ∃ b : Fin 5, g b = 3 := by
      obtain ⟨b, hb⟩ := hdom (k + 4)
      have hb' : g b = 4 ∨ (cycleGraph 5).Adj (g b) 4 :=
        hb.imp (hsub_eq b 4).mp fun h ↦ by
          have : k + 4 - k = (4 : Fin 5) := add_sub_cancel_left k 4
          rw [← this]; exact (hg_adj _ _).mpr h
      have h0 := hg_miss b; have h4 := hno4 b
      refine ⟨b, ?_⟩
      revert hb' h0 h4; generalize g b = c; fin_cases c <;> decide
    have hxr := hx_right k hmiss hf_no4
    have hxl : (∃ q : Fin 5, g q = 3 ∧ g (q + 1) = 3) ∨
        (g 0 = 3 ∧ g 2 = 3) ∨ (g 2 = 3 ∧ g 4 = 3) := by
      have hf_no0' : ∀ p : Fin 5, f p ≠ (k + 4) + 1 := fun p hp ↦
        hmiss p (by rwa [fadd0 k 4 1 rfl] at hp)
      have h3eq : (k + 4) + 4 = k + 3 := fadd k 4 4 3 rfl
      rcases hx_left (k + 4) hf_no4 hf_no0' with ⟨q, hq0, hq1⟩ | ⟨h0, h2⟩ | ⟨h2, h4⟩
      · rw [h3eq] at hq0 hq1
        exact Or.inl ⟨q, (hsub_eq q 3).mp hq0, (hsub_eq (q + 1) 3).mp hq1⟩
      · rw [h3eq] at h0 h2
        exact Or.inr (Or.inl ⟨(hsub_eq 0 3).mp h0, (hsub_eq 2 3).mp h2⟩)
      · rw [h3eq] at h2 h4
        exact Or.inr (Or.inr ⟨(hsub_eq 2 3).mp h2, (hsub_eq 4 3).mp h4⟩)
    have hno_nonadj1 : ∀ a : Fin 5, ¬ (g a = 1 ∧ g (a + 2) = 1) := by
      rintro a ⟨ha1, ha2⟩
      obtain ⟨b, hb3⟩ := h3
      have hcov : b = a ∨ b = a + 1 ∨ b = a + 2 ∨ b = a + 3 ∨ b = a + 4 := by
        fin_cases a <;> fin_cases b <;> decide
      rcases hcov with rfl | rfl | rfl | rfl | rfl
      · exact absurd (ha1.symm.trans hb3) (by decide)
      · have := (hg_diff a).2; rw [ha1, hb3] at this; simp at this
      · exact absurd (ha2.symm.trans hb3) (by decide)
      · have := (hg_diff (a + 2)).2
        rw [ha2, fadd a 2 1 3 rfl, hb3] at this; simp at this
      · have := (hg_diff (a + 4)).1
        rw [hb3, fadd0 a 4 1 rfl, ha1] at this; simp at this
    have hno_nonadj3 : ∀ a : Fin 5, ¬ (g a = 3 ∧ g (a + 2) = 3) := by
      rintro a ⟨ha1, ha2⟩
      obtain ⟨b, hb1⟩ := h1
      have hcov : b = a ∨ b = a + 1 ∨ b = a + 2 ∨ b = a + 3 ∨ b = a + 4 := by
        fin_cases a <;> fin_cases b <;> decide
      rcases hcov with rfl | rfl | rfl | rfl | rfl
      · exact absurd (ha1.symm.trans hb1) (by decide)
      · have := (hg_diff a).1; rw [ha1, hb1] at this; simp at this
      · exact absurd (ha2.symm.trans hb1) (by decide)
      · have := (hg_diff (a + 2)).1
        rw [ha2, fadd a 2 1 3 rfl, hb1] at this; simp at this
      · have := (hg_diff (a + 4)).2
        rw [hb1, fadd0 a 4 1 rfl, ha1] at this; simp at this
    have hp1 : ∃ p : Fin 5, g p = 1 ∧ g (p + 1) = 1 := by
      rcases hxr with ⟨p, hp0, hp1⟩ | ⟨h0, h2⟩ | ⟨h2, h4⟩
      · exact ⟨p, (hsub_eq p 1).mp hp0, (hsub_eq (p + 1) 1).mp hp1⟩
      · exact (hno_nonadj1 0 ⟨(hsub_eq 0 1).mp h0, (hsub_eq 2 1).mp h2⟩).elim
      · exact (hno_nonadj1 2 ⟨(hsub_eq 2 1).mp h2, (hsub_eq 4 1).mp h4⟩).elim
    have hq3 : ∃ q : Fin 5, g q = 3 ∧ g (q + 1) = 3 := by
      rcases hxl with hq | h02 | h24
      · exact hq
      · exact (hno_nonadj3 0 h02).elim
      · exact (hno_nonadj3 2 h24).elim
    obtain ⟨p, hp0, hp1⟩ := hp1
    obtain ⟨q, hq0, hq1⟩ := hq3
    have hrel : q = p ∨ q = p + 1 ∨ q = p + 2 ∨ q = p + 3 ∨ q = p + 4 := by
      fin_cases p <;> fin_cases q <;> decide
    rcases hrel with rfl | rfl | rfl | rfl | rfl
    · exact absurd (hp0.symm.trans hq0) (by decide)
    · exact absurd (hp1.symm.trans hq0) (by decide)
    · have := (hg_diff (p + 1)).2
      rw [hp1, fadd p 1 1 2 rfl, hq0] at this; simp at this
    · have := (hg_diff (p + 3 + 1)).1
      have h5 : p + 3 + 1 + 1 = p := by rw [fadd p 3 1 4 rfl, fadd0 p 4 1 rfl]
      rw [hq1, h5, hp0] at this
      simp at this
    · rw [fadd0 p 4 1 rfl] at hq1
      exact absurd (hp0.symm.trans hq1) (by decide)
  · have hno1 : ∀ p : Fin 5, f p ≠ k + 1 := fun p hp ↦ h1 ⟨p, (hsub_eq p 1).mp hp⟩
    obtain ⟨a, ha2⟩ : ∃ a : Fin 5, g a = 2 := by
      obtain ⟨a, ha⟩ := hdom (k + 1)
      have ha' : g a = 1 ∨ (cycleGraph 5).Adj (g a) 1 :=
        ha.imp (hsub_eq a 1).mp fun h ↦ by
          have : k + 1 - k = (1 : Fin 5) := add_sub_cancel_left k 1
          rw [← this]; exact (hg_adj _ _).mpr h
      have h0 := hg_miss a; have hn1 : g a ≠ 1 := fun h ↦ h1 ⟨a, h⟩
      refine ⟨a, ?_⟩
      revert ha' h0 hn1; generalize g a = c; fin_cases c <;> decide
    obtain ⟨b, hb4⟩ : ∃ b : Fin 5, g b = 4 := by
      obtain ⟨b, hb⟩ := hdom k
      have hb' : g b = 0 ∨ (cycleGraph 5).Adj (g b) 0 :=
        hb.imp (fun h ↦ by simp [g, h]) fun h ↦ by
          have : k - k = (0 : Fin 5) := sub_self k
          rw [← this]; exact (hg_adj _ _).mpr h
      have h0 := hg_miss b; have hn1 : g b ≠ 1 := fun h ↦ h1 ⟨b, h⟩
      refine ⟨b, ?_⟩
      revert hb' h0 hn1; generalize g b = c; fin_cases c <;> decide
    have hno_nonadj4 : ∀ x : Fin 5, ¬ (g x = 4 ∧ g (x + 2) = 4) := by
      rintro x ⟨hx1, hx2⟩
      have hcov : a = x ∨ a = x + 1 ∨ a = x + 2 ∨ a = x + 3 ∨ a = x + 4 := by
        fin_cases x <;> fin_cases a <;> decide
      rcases hcov with rfl | rfl | rfl | rfl | rfl
      · exact absurd (hx1.symm.trans ha2) (by decide)
      · have := (hg_diff x).1; rw [hx1, ha2] at this; simp at this
      · exact absurd (hx2.symm.trans ha2) (by decide)
      · have := (hg_diff (x + 2)).1
        rw [hx2, fadd x 2 1 3 rfl, ha2] at this; simp at this
      · have := (hg_diff (x + 4)).2
        rw [ha2, fadd0 x 4 1 rfl, hx1] at this; simp at this
    have hno_nonadj2 : ∀ x : Fin 5, ¬ (g x = 2 ∧ g (x + 2) = 2) := by
      rintro x ⟨hx1, hx2⟩
      have hcov : b = x ∨ b = x + 1 ∨ b = x + 2 ∨ b = x + 3 ∨ b = x + 4 := by
        fin_cases x <;> fin_cases b <;> decide
      rcases hcov with rfl | rfl | rfl | rfl | rfl
      · exact absurd (hx1.symm.trans hb4) (by decide)
      · have := (hg_diff x).2; rw [hx1, hb4] at this; simp at this
      · exact absurd (hx2.symm.trans hb4) (by decide)
      · have := (hg_diff (x + 2)).2
        rw [hx2, fadd x 2 1 3 rfl, hb4] at this; simp at this
      · have := (hg_diff (x + 4)).1
        rw [hb4, fadd0 x 4 1 rfl, hx1] at this; simp at this
    have hp4 : ∃ p : Fin 5, g p = 4 ∧ g (p + 1) = 4 := by
      rcases hx_left k hmiss hno1 with ⟨p, hp0, hp1⟩ | ⟨h0, h2⟩ | ⟨h2, h4⟩
      · exact ⟨p, (hsub_eq p 4).mp hp0, (hsub_eq (p + 1) 4).mp hp1⟩
      · exact (hno_nonadj4 0 ⟨(hsub_eq 0 4).mp h0, (hsub_eq 2 4).mp h2⟩).elim
      · exact (hno_nonadj4 2 ⟨(hsub_eq 2 4).mp h2, (hsub_eq 4 4).mp h4⟩).elim
    have hq2 : ∃ q : Fin 5, g q = 2 ∧ g (q + 1) = 2 := by
      have hf_no4' : ∀ p : Fin 5, f p ≠ (k + 1) + 4 := fun p hp ↦
        hmiss p (by rwa [fadd0 k 1 4 rfl] at hp)
      have h2eq : (k + 1) + 1 = k + 2 := fadd k 1 1 2 rfl
      rcases hx_right (k + 1) hno1 hf_no4' with ⟨q, hq0, hq1⟩ | ⟨h0, h2⟩ | ⟨h2, h4⟩
      · rw [h2eq] at hq0 hq1
        exact ⟨q, (hsub_eq q 2).mp hq0, (hsub_eq (q + 1) 2).mp hq1⟩
      · rw [h2eq] at h0 h2
        exact (hno_nonadj2 0 ⟨(hsub_eq 0 2).mp h0, (hsub_eq 2 2).mp h2⟩).elim
      · rw [h2eq] at h2 h4
        exact (hno_nonadj2 2 ⟨(hsub_eq 2 2).mp h2, (hsub_eq 4 2).mp h4⟩).elim
    obtain ⟨p, hp0, hp1⟩ := hp4
    obtain ⟨q, hq0, hq1⟩ := hq2
    have hrel : q = p ∨ q = p + 1 ∨ q = p + 2 ∨ q = p + 3 ∨ q = p + 4 := by
      fin_cases p <;> fin_cases q <;> decide
    rcases hrel with rfl | rfl | rfl | rfl | rfl
    · exact absurd (hp0.symm.trans hq0) (by decide)
    · exact absurd (hp1.symm.trans hq0) (by decide)
    · have := (hg_diff (p + 1)).1
      rw [hp1, fadd p 1 1 2 rfl, hq0] at this; simp at this
    · have := (hg_diff (p + 3 + 1)).2
      have h5 : p + 3 + 1 + 1 = p := by rw [fadd p 3 1 4 rfl, fadd0 p 4 1 rfl]
      rw [hq1, h5, hp0] at this
      simp at this
    · rw [fadd0 p 4 1 rfl] at hq1
      exact absurd (hp0.symm.trans hq1) (by decide)

/-- **Lemma 2 for `H`** (, `main-arXiv.tex:380-403`): in any `C_5`-witness
structure `𝒲` of `H`, distinct vertices `α^p ≠ α^q` in `V_α` lie in distinct witness sets. -/
theorem c5H_base_pairwise_diff_witness {N M : ℕ} {app : Fin N → Fin M → Prop}
    {𝒲 : Fin 5 → Set (C5HVert N M)}
    (h𝒲 : IsWitnessStructure (c5HGraph app) (cycleGraph 5) 𝒲) :
    Function.Injective (fun p : Fin 5 ↦ h𝒲.contractionMap (.alpha p)) := by
  let ψ := h𝒲.contractionMap
  have hψ := h𝒲.isContractionMap
  let f : Fin 5 → Fin 5 := fun p ↦ ψ (.alpha p)
  by_contra hnot_inj
  have hnot_surj : ¬ Function.Surjective f := fun hs ↦
    hnot_inj (Finite.injective_iff_surjective.mpr hs)
  rw [Function.Surjective, not_forall] at hnot_surj
  obtain ⟨k₀, hk₀⟩ := hnot_surj
  have hmiss₀ : ∀ p : Fin 5, f p ≠ k₀ := fun p hp ↦ hk₀ ⟨p, hp⟩
  have hstep : ∀ p : Fin 5, f p = f (p + 1) ∨ (cycleGraph 5).Adj (f p) (f (p + 1)) := fun p ↦
    hψ.eq_or_adj_of_adj
      (c5HAdj_iff.mpr (Or.inl (show (cycleGraph 5).Adj p (p + 1) by fin_cases p <;> decide)))
  have hdom : ∀ r : Fin 5, ∃ p : Fin 5, f p = r ∨ (cycleGraph 5).Adj (f p) r := by
    intro r
    obtain ⟨v, hvr⟩ := hψ.surjective r
    rcases (obs_c5H_prop app).2.2.2.1 v with ⟨p, rfl⟩ | ⟨_, ⟨p, rfl⟩, hadj⟩
    · exact ⟨p, Or.inl hvr⟩
    · exact ⟨p, (hψ.eq_or_adj_of_adj hadj.symm).imp (fun h ↦ h.trans hvr) (fun h ↦ hvr ▸ h)⟩
  have hpin_vert : ∀ (a b c : Fin 5),
      (∀ s : Fin 5, s ≠ a → s ≠ b → (b = s ∨ (cycleGraph 5).Adj b s) → s = c) →
      (∀ p : Fin 5, f p ≠ a) → (∀ p : Fin 5, f p ≠ b) →
      (∃ p : Fin 5, f p = c ∧ f (p + 1) = c) ∨ (f 0 = c ∧ f 2 = c) ∨ (f 2 = c ∧ f 4 = c) := by
    intro a b c honly hna hnb
    obtain ⟨v, hvb⟩ := hψ.surjective b
    have hpin : ∀ p : Fin 5, (c5HGraph app).Adj v (.alpha p) → f p = c := fun p hadj ↦
      honly (f p) (hna p) (hnb p) (hvb ▸ hψ.eq_or_adj_of_adj hadj)
    rcases v with p | ⟨i, p⟩ | j | j
    · exact (hnb p hvb).elim
    · exact Or.inl ⟨p, hpin p (c5HAdj_iff.mpr (Or.inl (Or.inl rfl))),
        hpin (p + 1) (c5HAdj_iff.mpr (Or.inl (Or.inr rfl)))⟩
    · exact Or.inr (Or.inl ⟨hpin 0 (c5HAdj_iff.mpr (Or.inl (Or.inl rfl))),
        hpin 2 (c5HAdj_iff.mpr (Or.inl (Or.inr rfl)))⟩)
    · exact Or.inr (Or.inr ⟨hpin 2 (c5HAdj_iff.mpr (Or.inl (Or.inl rfl))),
        hpin 4 (c5HAdj_iff.mpr (Or.inl (Or.inr rfl)))⟩)
  exact c5_missing_witness_cases hstep k₀ hmiss₀ hdom
    (fun r hr hr1 ↦ hpin_vert (r + 1) r (r + 4)
      (by intro s hs1 hsr hrel; revert hs1 hsr hrel; fin_cases r <;> fin_cases s <;> decide)
      hr1 hr)
    (fun r hr hr4 ↦ hpin_vert (r + 4) r (r + 1)
      (by intro s hs4 hsr hrel; revert hs4 hsr hrel; fin_cases r <;> fin_cases s <;> decide)
      hr4 hr)

/-- **Lemma 2 for `G`** (, `main-arXiv.tex:380-383`): in any `C_5`-witness
structure `𝒲` of `G` (for `N ≥ 1`), every pair of distinct vertices in `V_α` lie in different
witness sets. -/
theorem c5G_base_pairwise_diff_witness {N M : ℕ} {app : Fin N → Fin M → Prop} (hN : 0 < N)
    {𝒲 : Fin 5 → Set (C5GVert app)}
    (h𝒲 : IsWitnessStructure (c5GGraph app) (cycleGraph 5) 𝒲) :
    Function.Injective (fun p : Fin 5 ↦ h𝒲.contractionMap (.inl (.alpha p))) := by
  have h𝒲' := restrict_c5GGraph_to_c5HGraph hN h𝒲
  have hinj := c5H_base_pairwise_diff_witness h𝒲'
  intro p q hpq
  apply hinj
  have hmem : ∀ r : Fin 5, h𝒲'.contractionMap (.alpha r) = h𝒲.contractionMap (.inl (.alpha r)) :=
    fun r ↦ h𝒲'.contractionMap_eq_iff.mpr (h𝒲.mem_contractionMap (.inl (.alpha r)))
  exact (hmem p).trans (hpq.trans (hmem q).symm)

/-! ### 4. Section 3.4: Equivalence of `H` and `ψ` (Lemmas 3 and 4) -/

/-- **Lemma 3** (,
`main-arXiv.tex:420-437`): if `ψ` is a yes-instance of Positive NAE-SAT, then `H` is contractible to
`C_5`. -/
theorem c5HGraph_contractible_of_posNAESat {N M : ℕ} {app : Fin N → Fin M → Prop}
    (hsat : PosNAESatisfiable app) :
    IsContractibleTo (c5HGraph app) (cycleGraph 5) := by
  obtain ⟨π, hπ⟩ := hsat
  let Φ : C5HVert N M → Fin 5
    | .alpha p => p
    | .x i p => if π i then p else p + 1
    | .c _ => 1
    | .b _ => 3
  refine ⟨Φ, (isContractionMap_iff_forall_ne _ _ Φ).mpr
    ⟨fun p ↦ ⟨.alpha p, rfl⟩, fun p ↦ ?_, fun p q hne ↦ ?_⟩⟩
  · rw [connected_iff]
    refine ⟨fun u v ↦ ?_, ⟨⟨.alpha p, rfl⟩⟩⟩
    have hto : ∀ w : ↥(Φ ⁻¹' {p}),
        ((c5HGraph app).induce (Φ ⁻¹' {p})).Reachable w ⟨.alpha p, rfl⟩ := by
      rintro ⟨q | ⟨i, q⟩ | j | j, hw⟩
      · cases (hw : q = p); exact .refl _
      · have hw' : (if π i = true then q else q + 1) = p := hw
        cases hπi : π i <;> rw [hπi] at hw'
        · have hqp : q + 1 = p := by simpa using hw'
          subst hqp
          exact Adj.reachable (c5HAdj_iff.mpr (Or.inl (Or.inr rfl)))
        · have hqp : q = p := by simpa using hw'
          subst hqp
          exact Adj.reachable (c5HAdj_iff.mpr (Or.inl (Or.inl rfl)))
      · cases (hw : (1 : Fin 5) = p)
        obtain ⟨⟨i, hij, hπi⟩, _⟩ := hπ j
        have hxi : Φ (.x i 1) = 1 := by simp [Φ, hπi]
        have h1 : ((c5HGraph app).induce (Φ ⁻¹' {1})).Adj ⟨.c j, rfl⟩ ⟨.x i 1, hxi⟩ :=
          c5HAdj_iff.mpr (Or.inr ⟨rfl, hij⟩)
        have h2 : ((c5HGraph app).induce (Φ ⁻¹' {1})).Adj ⟨.x i 1, hxi⟩ ⟨.alpha 1, rfl⟩ :=
          c5HAdj_iff.mpr (Or.inl (Or.inl rfl))
        exact h1.reachable.trans h2.reachable
      · cases (hw : (3 : Fin 5) = p)
        obtain ⟨_, ⟨i', hij', hπi'⟩⟩ := hπ j
        have hxi' : Φ (.x i' 2) = 3 := by simp [Φ, hπi']
        have h1 : ((c5HGraph app).induce (Φ ⁻¹' {3})).Adj ⟨.b j, rfl⟩ ⟨.x i' 2, hxi'⟩ :=
          c5HAdj_iff.mpr (Or.inr ⟨rfl, hij'⟩)
        have h2 : ((c5HGraph app).induce (Φ ⁻¹' {3})).Adj ⟨.x i' 2, hxi'⟩ ⟨.alpha 3, rfl⟩ :=
          c5HAdj_iff.mpr (Or.inl (Or.inr rfl))
        exact h1.reachable.trans h2.reachable
    exact (hto u).trans (hto v).symm
  · refine ⟨fun hadj ↦ ⟨.alpha p, rfl, .alpha q, rfl, c5HAdj_iff.mpr (Or.inl hadj)⟩, ?_⟩
    have hhalf : ∀ {u v : C5HVert N M}, c5HHalf app u v →
        Φ u = Φ v ∨ (cycleGraph 5).Adj (Φ u) (Φ v) := by
      intro u v huv
      cases u <;> cases v <;> simp only [c5HHalf] at huv
      · exact Or.inr huv
      · rename_i i r s
        cases hπi : π i <;> simp only [Φ, hπi, ↓reduceIte] <;>
          revert huv <;> fin_cases r <;> fin_cases s <;> decide
      · rename_i i r _ s
        rcases huv with ⟨rfl, hrs⟩
        cases hπi : π i <;> simp only [Φ, hπi, ↓reduceIte] <;>
          revert hrs <;> fin_cases r <;> fin_cases s <;> decide
      · rename_i i r j
        rcases huv with ⟨rfl, _⟩
        cases hπi : π i <;> simp only [Φ, hπi, ↓reduceIte] <;> decide
      · rename_i i r j
        rcases huv with ⟨rfl, _⟩
        cases hπi : π i <;> simp only [Φ, hπi, ↓reduceIte] <;> decide
      · rename_i j s
        rcases huv with rfl | rfl <;> (simp only [Φ]; decide)
      · rename_i j s
        rcases huv with rfl | rfl <;> (simp only [Φ]; decide)
    rintro ⟨u, rfl, v, rfl, huv⟩
    rcases c5HAdj_iff.mp huv with h | h
    · exact (hhalf h).resolve_left hne
    · exact ((hhalf h).resolve_left hne.symm).symm

/-- **Lemma 4** (,
`main-arXiv.tex:447-461`): if `H` is contractible to `C_5`, then `ψ` is a yes-instance of Positive
NAE-SAT. -/
theorem posNAESat_of_c5HGraph_contractible {N M : ℕ} {app : Fin N → Fin M → Prop}
    (hcon : IsContractibleTo (c5HGraph app) (cycleGraph 5)) :
    PosNAESatisfiable app := by
  obtain ⟨𝒲₀, h𝒲₀⟩ := isContractibleTo_iff_exists_isWitnessStructure.mp hcon
  have hinj := c5H_base_pairwise_diff_witness h𝒲₀
  have hcyc : ∀ p : Fin 5, (cycleGraph 5).Adj (h𝒲₀.contractionMap (.alpha p))
      (h𝒲₀.contractionMap (.alpha (p + 1))) := fun p ↦
    h𝒲₀.isContractionMap.adj_of_adj
      (c5HAdj_iff.mpr (Or.inl (show (cycleGraph 5).Adj p (p + 1) by fin_cases p <;> decide)))
      (hinj.ne (by fin_cases p <;> decide))
  let aut := cycleGraphAutOfAdj hinj hcyc
  have hΦ : IsContractionMap (c5HGraph app) (cycleGraph 5) (aut.symm ∘ h𝒲₀.contractionMap) :=
    h𝒲₀.isContractionMap.comp (isContractionMap_of_iso aut.symm)
  set Φ := aut.symm ∘ h𝒲₀.contractionMap
  have hα : ∀ p : Fin 5, Φ (.alpha p) = p := fun p ↦ by
    change aut.symm (h𝒲₀.contractionMap (.alpha p)) = p
    rw [← cycleGraphAutOfAdj_apply hinj hcyc p]
    exact aut.symm_apply_apply p
  have hx_mem : ∀ (i : Fin N) (p : Fin 5), Φ (.x i p) = p ∨ Φ (.x i p) = p + 1 := by
    intro i p
    have h1 := hΦ.eq_or_adj_of_adj (x := .x i p) (y := .alpha p)
      (c5HAdj_iff.mpr (Or.inl (Or.inl rfl)))
    have h2 := hΦ.eq_or_adj_of_adj (x := .x i p) (y := .alpha (p + 1))
      (c5HAdj_iff.mpr (Or.inl (Or.inr rfl)))
    rw [hα p] at h1; rw [hα (p + 1)] at h2
    revert h1 h2; generalize Φ (.x i p) = r; fin_cases p <;> fin_cases r <;> decide
  have hx_step : ∀ (i : Fin N) (p : Fin 5), Φ (.x i p) = p → Φ (.x i (p + 1)) = p + 1 := by
    intro i p hp
    rcases hx_mem i (p + 1) with h1 | h2
    · exact h1
    · exfalso
      have hadj := hΦ.eq_or_adj_of_adj (x := .x i p) (y := .x i (p + 1))
        (c5HAdj_iff.mpr (Or.inl ⟨rfl, by fin_cases p <;> decide⟩))
      rw [hp, h2] at hadj
      revert hadj; fin_cases p <;> decide
  have hx12_false : ∀ i : Fin N, Φ (.x i 2) = 3 → Φ (.x i 1) ≠ 1 := by
    intro i h23 h11
    have h22 : Φ (.x i 2) = 2 := hx_step i 1 h11
    exact absurd (h22.symm.trans h23) (by decide)
  have hW := hΦ.isWitnessStructure_preimage
  refine ⟨fun i ↦ decide (Φ (.x i 1) = 1), fun j ↦ ⟨?_, ?_⟩⟩
  · have hcj : Φ (.c j) = 1 := by
      have h0 := hΦ.eq_or_adj_of_adj (x := .c j) (y := .alpha 0)
        (c5HAdj_iff.mpr (Or.inl (Or.inl rfl)))
      have h2 := hΦ.eq_or_adj_of_adj (x := .c j) (y := .alpha 2)
        (c5HAdj_iff.mpr (Or.inl (Or.inr rfl)))
      rw [hα 0] at h0; rw [hα 2] at h2
      revert h0 h2; generalize Φ (.c j) = r; fin_cases r <;> decide
    obtain ⟨z, hz1, hcz⟩ := hW.exists_adj_mem_of_nontrivial (h := 1) hcj
      ⟨.c j, hcj, .alpha 1, hα 1, by simp⟩
    rcases c5HAdj_iff.mp hcz with h | h
    · cases z <;> simp only [c5HHalf] at h
      rcases h with rfl | rfl
      · exact absurd ((hα 0).symm.trans hz1) (by decide)
      · exact absurd ((hα 2).symm.trans hz1) (by decide)
    · cases z <;> simp only [c5HHalf] at h
      rename_i i p
      rcases h with ⟨rfl, hij⟩
      exact ⟨i, hij, decide_eq_true hz1⟩
  · have hbj : Φ (.b j) = 3 := by
      have h2 := hΦ.eq_or_adj_of_adj (x := .b j) (y := .alpha 2)
        (c5HAdj_iff.mpr (Or.inl (Or.inl rfl)))
      have h4 := hΦ.eq_or_adj_of_adj (x := .b j) (y := .alpha 4)
        (c5HAdj_iff.mpr (Or.inl (Or.inr rfl)))
      rw [hα 2] at h2; rw [hα 4] at h4
      revert h2 h4; generalize Φ (.b j) = r; fin_cases r <;> decide
    obtain ⟨z, hz3, hbz⟩ := hW.exists_adj_mem_of_nontrivial (h := 3) hbj
      ⟨.b j, hbj, .alpha 3, hα 3, by simp⟩
    rcases c5HAdj_iff.mp hbz with h | h
    · cases z <;> simp only [c5HHalf] at h
      rcases h with rfl | rfl
      · exact absurd ((hα 2).symm.trans hz3) (by decide)
      · exact absurd ((hα 4).symm.trans hz3) (by decide)
    · cases z <;> simp only [c5HHalf] at h
      rename_i i p
      rcases h with ⟨rfl, hij⟩
      exact ⟨i, hij, decide_eq_false (hx12_false i hz3)⟩

/-- Combined Section 3 combinatorial equivalence: for `N ≥ 1`, `G` is contractible to `C_5` iff the
positive NAE-SAT instance `app` is satisfiable. -/
theorem c5GGraph_contractible_iff_posNAESat {N M : ℕ} {app : Fin N → Fin M → Prop} (hN : 0 < N) :
    IsContractibleTo (c5GGraph app) (cycleGraph 5) ↔ PosNAESatisfiable app :=
  (c5HGraph_contractible_iff_c5GGraph hN).symm.trans
    ⟨posNAESat_of_c5HGraph_contractible, c5HGraph_contractible_of_posNAESat⟩

/-! ### 5. Polynomial-Time Reduction and Proof of Theorem 1 -/

private def c5CodeH {N M : ℕ} : C5HVert N M → ℕ
  | .alpha p => Nat.pair 0 p.1
  | .x i p => Nat.pair 1 (Nat.pair i.1 p.1)
  | .c j => Nat.pair 2 j.1
  | .b j => Nat.pair 3 j.1

private def c5CodeSub {N M : ℕ} : C5SubEdge N M → ℕ
  | .alpha04 => Nat.pair 4 0
  | .x04 i => Nat.pair 5 i.1
  | .xAlpha i p => Nat.pair 6 (Nat.pair i.1 p.1)
  | .x2b i j => Nat.pair 7 (Nat.pair i.1 j.1)

private def c5CodeG {N M : ℕ} {app : Fin N → Fin M → Prop} : C5GVert app → ℕ
  | .inl u => c5CodeH u
  | .inr e => c5CodeSub e.1

private lemma c5CodeG_injective {N M : ℕ} {app : Fin N → Fin M → Prop} :
    Function.Injective (c5CodeG (app := app)) := by
  have hp : ∀ a b c d : ℕ, Nat.pair a b = Nat.pair c d → a = c ∧ b = d :=
    fun _ _ _ _ h ↦ Nat.pair_eq_pair.mp h
  have hH : Function.Injective (c5CodeH (N := N) (M := M)) := by
    intro u v heq
    cases u <;> cases v <;>
      (dsimp only [c5CodeH] at heq; have ⟨h1, h2⟩ := hp _ _ _ _ heq; try omega)
    · exact congrArg C5HVert.alpha (Fin.ext h2)
    · have ⟨hi, hq⟩ := hp _ _ _ _ h2; rw [Fin.ext hi, Fin.ext hq]
    · exact congrArg C5HVert.c (Fin.ext h2)
    · exact congrArg C5HVert.b (Fin.ext h2)
  have hS : Function.Injective (c5CodeSub (N := N) (M := M)) := by
    intro e₁ e₂ heq
    cases e₁ <;> cases e₂ <;>
      (dsimp only [c5CodeSub] at heq; have ⟨h1, h2⟩ := hp _ _ _ _ heq; try omega)
    · rfl
    · exact congrArg C5SubEdge.x04 (Fin.ext h2)
    · have ⟨hi, hq⟩ := hp _ _ _ _ h2; rw [Fin.ext hi, Fin.ext hq]
    · have ⟨hi, hj⟩ := hp _ _ _ _ h2; rw [Fin.ext hi, Fin.ext hj]
  have hdisj : ∀ (u : C5HVert N M) (e : C5SubEdge N M), c5CodeH u ≠ c5CodeSub e := by
    intro u e heq
    cases u <;> cases e <;>
      (dsimp only [c5CodeH, c5CodeSub] at heq; have := (hp _ _ _ _ heq).1; omega)
  rintro (u | e₁) (v | e₂) hab
  · exact congrArg Sum.inl (hH hab)
  · exact (hdisj u e₂.1 hab).elim
  · exact (hdisj v e₁.1 hab.symm).elim
  · exact congrArg Sum.inr (Subtype.ext (hS hab))

private def c5ClauseHasVar (c : Clause ℕ) (v : ℕ) : Bool :=
  c.any fun l ↦ decide (l.1 = v)

private def c5BuildVertices (φ : CNF ℕ) : List ℕ :=
  let dv := φ.distinctVars
  let N := dv.length
  let M := φ.length
  ((List.range 5).map fun p ↦ Nat.pair 0 p) ++
  ((List.range N).flatMap fun i ↦ (List.range 5).map fun p ↦ Nat.pair 1 (Nat.pair i p)) ++
  ((List.range M).map fun j ↦ Nat.pair 2 j) ++
  ((List.range M).map fun j ↦ Nat.pair 3 j) ++
  [Nat.pair 4 0] ++
  ((List.range N).map fun i ↦ Nat.pair 5 i) ++
  ((List.range N).flatMap fun i ↦ (List.range 4).map fun p ↦ Nat.pair 6 (Nat.pair i p)) ++
  (φ.zipIdx.flatMap fun cj ↦
    dv.zipIdx.flatMap fun vi ↦
      if c5ClauseHasVar cj.1 vi.1 then [Nat.pair 7 (Nat.pair vi.2 cj.2)] else [])

private def c5BuildEdges (φ : CNF ℕ) : List (ℕ × ℕ) :=
  let dv := φ.distinctVars
  let N := dv.length
  let M := φ.length
  -- Base cycle unsubdivided edges (0-1, 1-2, 2-3, 3-4) + subdivided (0-lam-4)
  ((List.range 4).map fun p ↦ (Nat.pair 0 p, Nat.pair 0 (p + 1))) ++
  [(Nat.pair 4 0, Nat.pair 0 0), (Nat.pair 4 0, Nat.pair 0 4)] ++
  -- Variable gadgets: unsubdivided cycle (0-1,1-2,2-3,3-4), subdivided (0-lam-4),
  -- unsubdivided spokes x^p_i - alpha^p (all 5) and x^4_i - alpha^0,
  -- subdivided spokes x^p_i - lam - alpha^{p+1} (p = 0,1,2,3)
  ((List.range N).flatMap fun i ↦
    ((List.range 4).map fun p ↦ (Nat.pair 1 (Nat.pair i p), Nat.pair 1 (Nat.pair i (p + 1)))) ++
    [(Nat.pair 5 i, Nat.pair 1 (Nat.pair i 0)), (Nat.pair 5 i, Nat.pair 1 (Nat.pair i 4))] ++
    ((List.range 5).map fun p ↦ (Nat.pair 1 (Nat.pair i p), Nat.pair 0 p)) ++
    [(Nat.pair 1 (Nat.pair i 4), Nat.pair 0 0)] ++
    ((List.range 4).flatMap fun p ↦
      [(Nat.pair 6 (Nat.pair i p), Nat.pair 1 (Nat.pair i p)),
       (Nat.pair 6 (Nat.pair i p), Nat.pair 0 (p + 1))])) ++
  -- Clause-base edges c_j - alpha^0, c_j - alpha^2, b_j - alpha^2, b_j - alpha^4
  ((List.range M).flatMap fun j ↦
    [(Nat.pair 2 j, Nat.pair 0 0), (Nat.pair 2 j, Nat.pair 0 2),
     (Nat.pair 3 j, Nat.pair 0 2), (Nat.pair 3 j, Nat.pair 0 4)]) ++
  -- Clause-variable edges: unsubdivided x^1_i - c_j and subdivided x^2_i - lam - b_j
  (φ.zipIdx.flatMap fun cj ↦
    dv.zipIdx.flatMap fun vi ↦
      if c5ClauseHasVar cj.1 vi.1 then
        [(Nat.pair 1 (Nat.pair vi.2 1), Nat.pair 2 cj.2),
         (Nat.pair 7 (Nat.pair vi.2 cj.2), Nat.pair 1 (Nat.pair vi.2 2)),
         (Nat.pair 7 (Nat.pair vi.2 cj.2), Nat.pair 3 cj.2)]
      else [])

private def c5Cycle6Graph : Graph :=
  { vertices := [0, 1, 2, 3, 4, 5]
    edges := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)] }

/-- Polynomial-time reduction from `PositiveNAESAT` to bipartite `C_5`-Contractibility (Section 3,
`main-arXiv.tex:310-330`). -/
def toBipartiteC5 (φ : CNF ℕ) : Graph :=
  if !(OneSAT.positiveCheck φ) || φ.any List.isEmpty then
    { vertices := [], edges := [] }
  else if φ.isEmpty then
    c5Cycle6Graph
  else
    { vertices := c5BuildVertices φ, edges := c5BuildEdges φ }

/-- `toBipartiteC5` is computable in polynomial time under `encCNF` and `encGraph`. -/
@[fun_prop]
theorem computableInPolyTime_toBipartiteC5 :
    ComputableInPolyTime toBipartiteC5 encCNF encGraph := by
  let encF := encList (encList (encPair encNat encBool))
  have : ComputableInPolyTime (CNF.distinctVars (V := ℕ)) encF (encList encNat) :=
    CNF.computableInPolyTime_distinctVars encNat
  have : ComputableInPolyTime (fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2)
      (encPair encUnary encUnary) encNat :=
    unary_to_binary.comp unary_pair
  have : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ Nat.pair p.1.1 (Nat.pair p.1.2 p.2))
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
    unary_to_binary.comp (by fun_prop)
  have : ComputableInPolyTime (fun p : Clause ℕ × ℕ ↦ c5ClauseHasVar p.1 p.2)
      (encPair (encList (encPair encNat encBool)) encNat) encBool := by
    unfold c5ClauseHasVar; fun_prop
  have : ComputableInPolyTime c5BuildVertices encF (encList encNat) := by
    unfold c5BuildVertices; fun_prop
  have : ComputableInPolyTime c5BuildEdges encF (encList (encPair encNat encNat)) := by
    unfold c5BuildEdges; fun_prop
  have : ComputableInPolyTime OneSAT.positiveCheck encF encBool :=
    OneSAT.computableInPolyTime_positiveCheck
  have hguard : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ !(OneSAT.positiveCheck φ) || φ.any List.isEmpty) encF encBool := by
    fun_prop
  have hemp : ComputableInPolyTime (List.isEmpty (α := Clause ℕ)) encF encBool := by
    fun_prop
  have hmain : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ ({ vertices := c5BuildVertices φ, edges := c5BuildEdges φ } : Graph))
      encF encGraph := by
    fun_prop
  unfold toBipartiteC5 encCNF
  exact hguard.ite (.const _) (hemp.ite (.const _) hmain)

private lemma mem_zipIdx_iff' {α : Type} {l : List α} {a : α} {i : ℕ} :
    (a, i) ∈ l.zipIdx ↔ ∃ h : i < l.length, l[i] = a := by
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]

private noncomputable def c5BuildGraphIso {φ : CNF ℕ} (hpos : OneSAT.positiveCheck φ = true) :
    c5GGraph (cnfApp φ) ≃g
      ({ vertices := c5BuildVertices φ, edges := c5BuildEdges φ } : Graph).induced := by
  set dv := φ.distinctVars
  set N := dv.length
  set M := φ.length
  have happ : ∀ (i : Fin N) (j : Fin M),
      c5ClauseHasVar φ[j.1] dv[i.1] = true ↔ cnfApp φ i j :=
    fun i j ↦ (cnfApp_iff_any hpos i j).symm
  refine inducedIsoOfCode (c5CodeG (app := cnfApp φ)) c5CodeG_injective (fun n ↦ ?_) (fun u v ↦ ?_)
  · simp only [c5BuildVertices, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
      List.mem_singleton, Prod.exists, mem_zipIdx_iff']
    constructor
    · rintro (((((((⟨p, hp, rfl⟩ | ⟨i, hi, p, hp, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | rfl) |
          ⟨i, hi, rfl⟩) | ⟨i, hi, p, hp, rfl⟩) | ⟨c, j, ⟨hj, rfl⟩, v, i, ⟨hi, rfl⟩, hmem⟩)
      · exact ⟨.inl (.alpha ⟨p, hp⟩), rfl⟩
      · exact ⟨.inl (.x ⟨i, hi⟩ ⟨p, hp⟩), rfl⟩
      · exact ⟨.inl (.c ⟨j, hj⟩), rfl⟩
      · exact ⟨.inl (.b ⟨j, hj⟩), rfl⟩
      · exact ⟨.inr ⟨.alpha04, trivial⟩, rfl⟩
      · exact ⟨.inr ⟨.x04 ⟨i, hi⟩, trivial⟩, rfl⟩
      · exact ⟨.inr ⟨.xAlpha ⟨i, hi⟩ ⟨p, hp⟩, trivial⟩, rfl⟩
      · split_ifs at hmem with hc
        · rw [List.mem_singleton] at hmem
          exact ⟨.inr ⟨.x2b ⟨i, hi⟩ ⟨j, hj⟩, (happ ⟨i, hi⟩ ⟨j, hj⟩).mp hc⟩, hmem.symm⟩
        · cases hmem
    · rintro ⟨(p | ⟨i, p⟩ | j | j) | ⟨e, he⟩, rfl⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨p.1, p.2, rfl⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          ⟨i.1, i.2, p.1, p.2, rfl⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j.1, j.2, rfl⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j.1, j.2, rfl⟩))))
      · cases e with
        | alpha04 => exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
        | x04 i => exact Or.inl (Or.inl (Or.inr ⟨i.1, i.2, rfl⟩))
        | xAlpha i p => exact Or.inl (Or.inr ⟨i.1, i.2, p.1, p.2, rfl⟩)
        | x2b i j =>
          right
          refine ⟨φ[j.1], j.1, ⟨j.2, rfl⟩, dv[i.1], i.1, ⟨i.2, rfl⟩, ?_⟩
          have hhij := (happ i j).mpr he
          simp only [hhij, ↓reduceIte, List.mem_singleton]; rfl
  · -- Verify exact edge equivalence `(a, b) ∈ c5BuildEdges φ ↔ directed edge of c5GGraph`
    have hmem_edge : ∀ a b : C5GVert (cnfApp φ),
        (c5CodeG a, c5CodeG b) ∈ c5BuildEdges φ → (c5GGraph (cnfApp φ)).Adj a b := by
      intro a b hmem
      simp only [c5BuildEdges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_flatMap, Prod.exists, mem_zipIdx_iff'] at hmem
      have hchk : ∀ {x y : C5GVert (cnfApp φ)} {cx cy : ℕ},
          c5CodeG x = cx → c5CodeG y = cy → (c5CodeG a, c5CodeG b) = (cx, cy) →
          (c5GGraph (cnfApp φ)).Adj x y → (c5GGraph (cnfApp φ)).Adj a b := by
        intro x y _ _ hx hy hxy hadj
        obtain ⟨ha, hb⟩ := Prod.mk.inj hxy
        rw [@c5CodeG_injective N M (cnfApp φ) a x (ha.trans hx.symm),
          @c5CodeG_injective N M (cnfApp φ) b y (hb.trans hy.symm)]
        exact hadj
      rcases hmem with ((((⟨p, hp, he⟩ | (he | he)) |
        ⟨i, hi, (((⟨p, hp, he⟩ | (he | he)) | ⟨p, hp, he⟩) | he) | ⟨p, hp, he | he⟩⟩) |
        ⟨j, hj, he | he | he | he⟩) |
        ⟨c, j, ⟨hj, rfl⟩, w, i, ⟨hi, rfl⟩, hif⟩)
      · refine hchk (x := .inl (.alpha ⟨p, by omega⟩)) (y := .inl (.alpha ⟨p + 1, by omega⟩))
          rfl rfl he.symm (c5GAdj_orig_orig.mpr ⟨c5HAdj_iff.mpr (Or.inl ?_), ?_⟩)
        · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl <;>
            simp [c5HHalf, cycleGraph_adj]
        · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl <;>
            simp [c5HPart]
      · exact hchk (x := .inr ⟨.alpha04, trivial⟩) (y := .inl (.alpha 0)) rfl rfl he
          (c5GAdj_sub_orig.mpr (Or.inl rfl))
      · exact hchk (x := .inr ⟨.alpha04, trivial⟩) (y := .inl (.alpha 4)) rfl rfl he
          (c5GAdj_sub_orig.mpr (Or.inr rfl))
      · refine hchk (x := .inl (.x ⟨i, hi⟩ ⟨p, by omega⟩))
          (y := .inl (.x ⟨i, hi⟩ ⟨p + 1, by omega⟩)) rfl rfl he.symm
          (c5GAdj_orig_orig.mpr ⟨c5HAdj_iff.mpr (Or.inl ⟨rfl, ?_⟩), ?_⟩)
        · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl <;>
            simp [cycleGraph_adj]
        · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl <;>
            simp [c5HPart]
      · exact hchk (x := .inr ⟨.x04 ⟨i, hi⟩, trivial⟩) (y := .inl (.x ⟨i, hi⟩ 0)) rfl rfl he
          (c5GAdj_sub_orig.mpr (Or.inl rfl))
      · exact hchk (x := .inr ⟨.x04 ⟨i, hi⟩, trivial⟩) (y := .inl (.x ⟨i, hi⟩ 4)) rfl rfl he
          (c5GAdj_sub_orig.mpr (Or.inr rfl))
      · refine hchk (x := .inl (.x ⟨i, hi⟩ ⟨p, hp⟩)) (y := .inl (.alpha ⟨p, hp⟩)) rfl rfl he.symm
          (c5GAdj_orig_orig.mpr ⟨c5HAdj_iff.mpr (Or.inl (Or.inl rfl)), ?_⟩)
        rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4) with
          rfl | rfl | rfl | rfl | rfl <;> simp [c5HPart]
      · exact hchk (x := .inl (.x ⟨i, hi⟩ 4)) (y := .inl (.alpha 0)) rfl rfl he
          (c5GAdj_orig_orig.mpr ⟨c5HAdj_iff.mpr (Or.inl (Or.inr rfl)), by simp [c5HPart]⟩)
      · exact hchk (x := .inr ⟨.xAlpha ⟨i, hi⟩ ⟨p, hp⟩, trivial⟩)
          (y := .inl (.x ⟨i, hi⟩ ⟨p, by omega⟩)) rfl rfl he (c5GAdj_sub_orig.mpr (Or.inl rfl))
      · exact hchk (x := .inr ⟨.xAlpha ⟨i, hi⟩ ⟨p, hp⟩, trivial⟩)
          (y := .inl (.alpha ⟨p + 1, by omega⟩)) rfl rfl he (c5GAdj_sub_orig.mpr (Or.inr rfl))
      · exact hchk (x := .inl (.c ⟨j, hj⟩)) (y := .inl (.alpha 0)) rfl rfl he
          (c5GAdj_orig_orig.mpr ⟨c5HAdj_iff.mpr (Or.inl (Or.inl rfl)), by simp [c5HPart]⟩)
      · exact hchk (x := .inl (.c ⟨j, hj⟩)) (y := .inl (.alpha 2)) rfl rfl he
          (c5GAdj_orig_orig.mpr ⟨c5HAdj_iff.mpr (Or.inl (Or.inr rfl)), by simp [c5HPart]⟩)
      · exact hchk (x := .inl (.b ⟨j, hj⟩)) (y := .inl (.alpha 2)) rfl rfl he
          (c5GAdj_orig_orig.mpr ⟨c5HAdj_iff.mpr (Or.inl (Or.inl rfl)), by simp [c5HPart]⟩)
      · exact hchk (x := .inl (.b ⟨j, hj⟩)) (y := .inl (.alpha 4)) rfl rfl he
          (c5GAdj_orig_orig.mpr ⟨c5HAdj_iff.mpr (Or.inl (Or.inr rfl)), by simp [c5HPart]⟩)
      · split_ifs at hif with hc
        · have hij := (happ ⟨i, hi⟩ ⟨j, hj⟩).mp hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hif
          rcases hif with he | he | he
          · exact hchk (x := .inl (.x ⟨i, hi⟩ 1)) (y := .inl (.c ⟨j, hj⟩)) rfl rfl he
              (c5GAdj_orig_orig.mpr ⟨c5HAdj_iff.mpr (Or.inl ⟨rfl, hij⟩), by simp [c5HPart]⟩)
          · exact hchk (x := .inr ⟨.x2b ⟨i, hi⟩ ⟨j, hj⟩, hij⟩) (y := .inl (.x ⟨i, hi⟩ 2))
              rfl rfl he (c5GAdj_sub_orig.mpr (Or.inl rfl))
          · exact hchk (x := .inr ⟨.x2b ⟨i, hi⟩ ⟨j, hj⟩, hij⟩) (y := .inl (.b ⟨j, hj⟩))
              rfl rfl he (c5GAdj_sub_orig.mpr (Or.inr rfl))
        · cases hif
    rw [Graph.toSimpleGraph_adj]
    refine ⟨fun ⟨_, h⟩ ↦ h.elim (hmem_edge u v) fun h' ↦ (hmem_edge v u h').symm, fun hadj ↦ ?_⟩
    refine ⟨c5CodeG_injective.ne hadj.ne, ?_⟩
    have hdir : ∀ {a b : C5GVert (cnfApp φ)}, c5GHalf (cnfApp φ) a b →
        (c5CodeG a, c5CodeG b) ∈ c5BuildEdges φ ∨ (c5CodeG b, c5CodeG a) ∈ c5BuildEdges φ := by
      intro a b hab
      rcases a with a | ⟨e, he⟩ <;> rcases b with b | _
      · rcases hab with ⟨hH, hp⟩
        have hHdir : ∀ {x y : C5HVert N M}, c5HHalf (cnfApp φ) x y → c5HPart x ≠ c5HPart y →
            (c5CodeH x, c5CodeH y) ∈ c5BuildEdges φ ∨
              (c5CodeH y, c5CodeH x) ∈ c5BuildEdges φ := by
          intro x y hxy hpxy
          cases x <;> cases y <;> simp only [c5HHalf] at hxy
          · rename_i p q
            simp only [c5HPart] at hpxy
            have hcases : (q.1 = p.1 + 1 ∧ p.1 < 4) ∨ (p.1 = q.1 + 1 ∧ q.1 < 4) := by
              revert hxy hpxy; fin_cases p <;> fin_cases q <;> decide
            rcases hcases with ⟨hq, hp4⟩ | ⟨hp', hq4⟩
            · left; simp only [c5BuildEdges, List.mem_append]
              exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map.mpr ⟨p.1, List.mem_range.mpr hp4,
                by simp [c5CodeH, hq]⟩))))
            · right; simp only [c5BuildEdges, List.mem_append]
              exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map.mpr ⟨q.1, List.mem_range.mpr hq4,
                by simp [c5CodeH, hp']⟩))))
          · rename_i i p q
            rcases hxy with rfl | rfl
            · left; simp only [c5BuildEdges, List.mem_append]
              refine Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨i.1, List.mem_range.mpr i.2,
                ?_⟩)))
              simp only [List.mem_append]
              exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨q.1, List.mem_range.mpr q.2, rfl⟩)))
            · simp only [c5HPart] at hpxy
              have hp4 : p = 4 := by revert hpxy; fin_cases p <;> decide
              subst hp4
              left; simp only [c5BuildEdges, List.mem_append]
              refine Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨i.1, List.mem_range.mpr i.2,
                ?_⟩)))
              simp [c5CodeH]
          · rename_i i p _ q
            rcases hxy with ⟨rfl, hpq⟩
            simp only [c5HPart] at hpxy
            have hcases : (q.1 = p.1 + 1 ∧ p.1 < 4) ∨ (p.1 = q.1 + 1 ∧ q.1 < 4) := by
              revert hpq hpxy; fin_cases p <;> fin_cases q <;> decide
            rcases hcases with ⟨hq, hp4⟩ | ⟨hp', hq4⟩
            · left; simp only [c5BuildEdges, List.mem_append]
              refine Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨i.1, List.mem_range.mpr i.2,
                ?_⟩)))
              simp only [List.mem_append]
              exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map.mpr
                ⟨p.1, List.mem_range.mpr hp4, by simp [c5CodeH, hq]⟩))))
            · right; simp only [c5BuildEdges, List.mem_append]
              refine Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨i.1, List.mem_range.mpr i.2,
                ?_⟩)))
              simp only [List.mem_append]
              exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map.mpr
                ⟨q.1, List.mem_range.mpr hq4, by simp [c5CodeH, hp']⟩))))
          · rename_i i p j
            rcases hxy with ⟨rfl, hij⟩
            left; simp only [c5BuildEdges, List.mem_append]
            right
            refine List.mem_flatMap.mpr ⟨(φ[j.1], j.1), mem_zipIdx_iff'.mpr ⟨j.2, rfl⟩,
              List.mem_flatMap.mpr ⟨(dv[i.1], i.1), mem_zipIdx_iff'.mpr ⟨i.2, rfl⟩, ?_⟩⟩
            have hh := (happ i j).mpr hij; simp [hh, c5CodeH]
          · rename_i i p j
            rcases hxy with ⟨rfl, _⟩; simp [c5HPart] at hpxy
          · rename_i j q
            left; simp only [c5BuildEdges, List.mem_append]
            refine Or.inl (Or.inr (List.mem_flatMap.mpr ⟨j.1, List.mem_range.mpr j.2, ?_⟩))
            rcases hxy with rfl | rfl <;> simp [c5CodeH]
          · rename_i j q
            left; simp only [c5BuildEdges, List.mem_append]
            refine Or.inl (Or.inr (List.mem_flatMap.mpr ⟨j.1, List.mem_range.mpr j.2, ?_⟩))
            rcases hxy with rfl | rfl <;> simp [c5CodeH]
        rcases c5HAdj_iff.mp hH with h1 | h1
        · exact hHdir h1 hp
        · exact (hHdir h1 hp.symm).symm
      · cases hab
      · left
        cases e with
        | alpha04 =>
          simp only [c5BuildEdges, List.mem_append]
          rcases hab with rfl | rfl <;>
            exact Or.inl (Or.inl (Or.inl (Or.inr (by simp [c5CodeG, c5CodeSub, c5CodeH,
              C5SubEdge.fst, C5SubEdge.snd]))))
        | x04 i =>
          simp only [c5BuildEdges, List.mem_append]
          refine Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨i.1, List.mem_range.mpr i.2, ?_⟩)))
          rcases hab with rfl | rfl <;>
            simp [c5CodeG, c5CodeSub, c5CodeH, C5SubEdge.fst, C5SubEdge.snd]
        | xAlpha i p =>
          simp only [c5BuildEdges, List.mem_append]
          refine Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨i.1, List.mem_range.mpr i.2, ?_⟩)))
          simp only [List.mem_append]; right
          refine List.mem_flatMap.mpr ⟨p.1, List.mem_range.mpr p.2, ?_⟩
          rcases hab with rfl | rfl <;>
            simp [c5CodeG, c5CodeSub, c5CodeH, C5SubEdge.fst, C5SubEdge.snd]
        | x2b i j =>
          simp only [c5BuildEdges, List.mem_append]; right
          refine List.mem_flatMap.mpr ⟨(φ[j.1], j.1), mem_zipIdx_iff'.mpr ⟨j.2, rfl⟩,
            List.mem_flatMap.mpr ⟨(dv[i.1], i.1), mem_zipIdx_iff'.mpr ⟨i.2, rfl⟩, ?_⟩⟩
          have hh := (happ i j).mpr he
          rcases hab with rfl | rfl <;>
            simp [hh, c5CodeG, c5CodeSub, c5CodeH, C5SubEdge.fst, C5SubEdge.snd]
      · cases hab
    rcases hadj.2 with h | h
    · exact hdir h
    · exact (hdir h).symm

private noncomputable def c5Cycle6Iso : cycleGraph 6 ≃g c5Cycle6Graph.induced :=
  inducedIsoOfCode (fun i : Fin 6 ↦ i.1) (fun _ _ h ↦ Fin.ext h)
    (fun n ↦ by
      simp only [c5Cycle6Graph, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
          [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩;
           exact ⟨3, rfl⟩; exact ⟨4, rfl⟩; exact ⟨5, rfl⟩]
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp)
    (fun u v ↦ by rw [Graph.toSimpleGraph_adj]; fin_cases u <;> fin_cases v <;> decide)

/-- Every graph emitted by `toBipartiteC5` is bipartite (`main-arXiv.tex:330`). -/
theorem isBipartite_toBipartiteC5 (φ : CNF ℕ) : (toBipartiteC5 φ).induced.IsBipartite := by
  by_cases hg : (!(OneSAT.positiveCheck φ) || φ.any List.isEmpty) = true
  · have hG : toBipartiteC5 φ = { vertices := [], edges := [] } := by
      unfold toBipartiteC5; simp [hg]
    rw [hG]
    exact ⟨Coloring.mk (fun v ↦ (List.not_mem_nil v.2).elim)
      fun {v _} _ ↦ (List.not_mem_nil v.2).elim⟩
  · by_cases hemp : φ.isEmpty = true
    · have hG : toBipartiteC5 φ = c5Cycle6Graph := by unfold toBipartiteC5; simp [hg, hemp]
      rw [hG]
      obtain ⟨c6⟩ : (cycleGraph 6).IsBipartite :=
        ⟨Coloring.mk (fun i : Fin 6 ↦ ⟨i.1 % 2, by omega⟩)
          (by intro a b; fin_cases a <;> fin_cases b <;> decide)⟩
      exact ⟨Coloring.mk (fun v ↦ c6 (c5Cycle6Iso.symm v))
        fun {_ _} h ↦ c6.valid (c5Cycle6Iso.symm.map_rel_iff.mpr h)⟩
    · have hG : toBipartiteC5 φ = { vertices := c5BuildVertices φ, edges := c5BuildEdges φ } := by
        unfold toBipartiteC5; simp [hg, hemp]
      rw [hG]
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hg
      have hiso := c5BuildGraphIso hg.1
      obtain ⟨c⟩ := isBipartite_c5GGraph (cnfApp φ)
      exact ⟨Coloring.mk (fun v ↦ c (hiso.symm v))
        fun {_ _} h ↦ c.valid (hiso.symm.map_rel_iff.mpr h)⟩

/-- Exact reduction correctness: `φ ∈ PositiveNAESAT` iff `(toBipartiteC5 φ).induced` is
contractible to `C_5` (Lemmas 1, 3, and 4 combined). -/
theorem toBipartiteC5_contractible_iff (φ : CNF ℕ) :
    φ ∈ PositiveNAESAT ↔ IsContractibleTo (toBipartiteC5 φ).induced (cycleGraph 5) := by
  by_cases hg : (!(OneSAT.positiveCheck φ) || φ.any List.isEmpty) = true
  · have hG : toBipartiteC5 φ = { vertices := [], edges := [] } := by
      unfold toBipartiteC5; simp [hg]
    rw [hG]
    refine ⟨fun hφ ↦ False.elim ?_, fun hc ↦ ?_⟩
    · simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, List.isEmpty_iff] at hg
      rcases hg with hnp | ⟨c, hc, rfl⟩
      · exact Bool.false_ne_true (hnp.symm.trans hφ.1)
      · obtain ⟨_, _, hσ⟩ := mem_positiveNAESAT_iff.mp hφ
        obtain ⟨⟨_, hmem, _⟩, _⟩ := hσ [] hc
        cases hmem
    · obtain ⟨v⟩ := hc.nonempty_iff.mpr ⟨(0 : Fin 5)⟩
      exact (List.not_mem_nil v.2).elim
  · by_cases hemp : φ.isEmpty = true
    · have hG : toBipartiteC5 φ = c5Cycle6Graph := by unfold toBipartiteC5; simp [hg, hemp]
      rw [hG]
      have hφ_nil : φ = [] := List.isEmpty_iff.mp hemp
      subst hφ_nil
      refine ⟨fun _ ↦ (isContractibleTo_congr_left c5Cycle6Iso).mp
          (isContractibleTo_cycleGraph_iff.mpr (Or.inr ⟨by omega, by omega⟩)),
        fun _ ↦ mem_positiveNAESAT_iff.mpr ⟨by simp, fun _ ↦ false, by simp⟩⟩
    · have hG : toBipartiteC5 φ = { vertices := c5BuildVertices φ, edges := c5BuildEdges φ } := by
        unfold toBipartiteC5; simp [hg, hemp]
      rw [hG]
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false,
        List.any_eq_true, List.isEmpty_iff, not_exists, not_and] at hg
      rcases hg with ⟨hpos, hno_empty⟩
      have hne_nil : φ ≠ [] := fun h ↦ by simp [h] at hemp
      have hN : 0 < φ.distinctVars.length := by
        cases φ with
        | nil => exact (hne_nil rfl).elim
        | cons c cs =>
          cases c with
          | nil => exact (hno_empty [] (List.mem_cons_self ..) rfl).elim
          | cons l ls =>
            have hmem : l.1 ∈ CNF.distinctVars ((l :: ls) :: cs) :=
              CNF.mem_distinctVars.mpr (List.mem_map.mpr
                ⟨l, List.mem_flatten.mpr ⟨l :: ls, List.mem_cons_self .., List.mem_cons_self ..⟩,
                  rfl⟩)
            exact List.length_pos_of_mem hmem
      rw [← posNAESatisfiable_cnfApp_iff hpos, ← c5GGraph_contractible_iff_posNAESat hN]
      exact isContractibleTo_congr_left (c5BuildGraphIso hpos)

/-- Polynomial-time many-one reduction from `PositiveNAESAT` to `BipartiteCycleContractibility 5`.
-/
theorem polyTimeReducible_positiveNAESAT_bipartiteC5 :
    PolyTimeReducible encCNF encGraph PositiveNAESAT (BipartiteCycleContractibility 5) :=
  ⟨toBipartiteC5, computableInPolyTime_toBipartiteC5, fun φ ↦
    ⟨fun h ↦ ⟨isBipartite_toBipartiteC5 φ, (toBipartiteC5_contractible_iff φ).mp h⟩,
     fun h ↦ (toBipartiteC5_contractible_iff φ).mpr h.2⟩⟩

/-- **Theorem 1** (, `main-arXiv.tex:250-253`):
`C_5`-Contractibility is `NP`-complete on bipartite graphs. -/
theorem bipartite_c5_contractibility_npComplete :
    NPComplete encGraph (BipartiteCycleContractibility 5) :=
  npComplete_restricted_graphContractibility (KColoring.mem_NP 2) positiveNAESAT_npHard
    computableInPolyTime_toBipartiteC5 isBipartite_toBipartiteC5 toBipartiteC5_contractible_iff

/-- **Theorem 1 (promise formulation)** (,
`main-arXiv.tex:250-253`): `C_5`-Contractibility promised to bipartite inputs lies in `PromiseNP`
and is `PromiseProblem.NPHard`. -/
theorem bipartite_c5_contractibility_promise_npHard :
    bipartiteCycleContractibilityPromise 5 ∈ PromiseNP encGraph ∧
      PromiseProblem.NPHard encGraph (bipartiteCycleContractibilityPromise 5) :=
  ⟨restricted_graphContractibility_mem_PromiseNP _ _,
   promiseNPHard_restricted_graphContractibility positiveNAESAT_npHard
     computableInPolyTime_toBipartiteC5 isBipartite_toBipartiteC5 toBipartiteC5_contractible_iff⟩

/-- Corollary of Theorem 1: unrestricted `C_5`-Contractibility is `NP`-complete on general graphs.
-/
theorem c5_contractibility_npComplete : NPComplete encGraph (CycleContractibility 5) :=
  npComplete_graphContractibility_of_restricted positiveNAESAT_npHard
    computableInPolyTime_toBipartiteC5 toBipartiteC5_contractible_iff

/-- Non-vacuity witness for Theorem 1: on the non-degenerate 3-variable positive formula
`φ_yes = [[(0, true), (1, true), (2, true)]]`, `toBipartiteC5 φ_yes` belongs to
`BipartiteCycleContractibility 5`, while on the unsatisfiable 3-variable triangle formula
`φ_no = [[(0, true), (1, true)], [(1, true), (2, true)], [(0, true), (2, true)]]`,
`toBipartiteC5 φ_no` is bipartite with `≥ 20` vertices yet not contractible to `C_5`. -/
theorem bipartite_c5_nonvacuity_witness :
    let φYes : CNF ℕ := [[(0, true), (1, true), (2, true)]]
    let φNo : CNF ℕ := [[(0, true), (1, true)], [(1, true), (2, true)], [(0, true), (2, true)]]
    toBipartiteC5 φYes ∈ BipartiteCycleContractibility 5 ∧
      (toBipartiteC5 φNo).induced.IsBipartite ∧
      toBipartiteC5 φNo ∉ CycleContractibility 5 := by
  refine ⟨⟨isBipartite_toBipartiteC5 _, (toBipartiteC5_contractible_iff _).mp
      ⟨rfl, fun v ↦ v == 0, by decide⟩⟩,
    isBipartite_toBipartiteC5 _,
    fun hc ↦ ?_⟩
  obtain ⟨_, σ, hσ⟩ := mem_positiveNAESAT_iff.mp ((toBipartiteC5_contractible_iff _).mpr hc)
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
