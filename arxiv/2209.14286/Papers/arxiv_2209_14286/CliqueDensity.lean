module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Schmidhuber, Seth Lloyd,
   "Complexity-Theoretic Limitations on Quantum Algorithms for Topological Data Analysis",
   arXiv:2209.14286, https://arxiv.org/abs/2209.14286, DOI:
   https://doi.org/10.1103/PRXQuantum.4.040349. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.SharpSAT
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2209_14286.BettiHardness
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Sum

/-!
# Worked Example, Edge Density, and Linear-Degree Clique-Density Bounds (Section 3)

Formalizes the worked example, edge-density calculations, and clique-density analysis accompanying
Section 3 of Schmidhuber and Lloyd, *Complexity-Theoretic Limitations on Quantum Algorithms for
Topological Data Analysis* (`arXiv:2209.14286`, `main.tex:367,406-413`):

* **Figure 1 worked example** (`main.tex:367`): exact vertex, edge, triangle, tetrahedron counts
  `(8, 18, 10, 1)`, Euler characteristic `-1`, and `#SAT = 2` for
  `(X₁ ∨ ¬X₂) ∧ (¬X₁ ∨ X₂)`.
* **Edge count and edge density** (`main.tex:406-409`): exact formula
  `|E(G(φ))| = (9/2) n(n - 1) + 3ns - ℓs + (1/2) s(s - 1)` for `ℓ`-uniform CNF formulas, and the
  `(3, 4)`-SAT density identity `γ = (1/2)(1 - 165/(169 n)) > (1/2)(1 - 1/n)`.
* **Linear-degree clique-density analysis** (`## Formalization Notes` for `main.tex:410-413`):
  1. `cliqueDensity_le_of_complMatching`: any graph on `N` vertices whose complement contains a
     matching of size `t` satisfies `ζ_k ≤ (N + 1)(1 - ((k + 1)/N)^2)^t`.
  2. `satCliqueGraph_cliqueDensity_exp_decay`: for `G(φ)` in the `(3, 4)`-SAT regime (`3s = 4n`),
     `ζ_{n-1} ≤ (N + 1)(160/169)^n` decays exponentially in `n`.
  3. `bettiNumber_eq_zero_of_linear_cliqueDense`: for any linear degree `c N ≤ k + 1 < N` and any
     polynomial inverse-density bound `ζ_k⁻¹ ≤ C (N + 1)^d`, all sufficiently large graphs
     satisfying both conditions have `β_k(Cl(G); ℂ) = 0`.

## Main definitions

* `Papers.arxiv_2209_14286.figure1Formula`: the 2-SAT formula `(X₁ ∨ ¬X₂) ∧ (¬X₁ ∨ X₂)`.

## Main results

* `Papers.arxiv_2209_14286.figure1_simplexCounts`, `Papers.arxiv_2209_14286.figure1_eulerChar`,
  `Papers.arxiv_2209_14286.figure1_sharpSAT`.
* `Papers.arxiv_2209_14286.satCliqueGraph_edgeCount`,
  `Papers.arxiv_2209_14286.satCliqueGraph_edgeDensity_eq`,
  `Papers.arxiv_2209_14286.satCliqueGraph_edgeDensity_gt`.
* `Papers.arxiv_2209_14286.cliqueDensity_le_of_complMatching`,
  `Papers.arxiv_2209_14286.satCliqueGraph_cliqueDensity_exp_decay`,
  `Papers.arxiv_2209_14286.bettiNumber_eq_zero_of_linear_cliqueDense`.
-/

public section

namespace Papers.arxiv_2209_14286

open Cslib.Complexity Cslib.Logic.PL

/-! ### Figure 1 worked example (`main.tex:367`) -/

/-- The 2-SAT formula `(X₁ ∨ ¬X₂) ∧ (¬X₁ ∨ X₂)` from Figure 1 (`main.tex:367`), with variables
indexed `0, 1`. -/
@[expose] def figure1Formula : CNF ℕ :=
  [[(0, true), (1, false)], [(0, false), (1, true)]]

/-- Explicit O(1) adjacency predicate on `Fin 8` matching `(satCliqueGraph figure1Formula).induced`.
Vertices `0..5` are `t₀, f₀, p₀, t₁, f₁, p₁`, and `6, 7` are `c₀, c₁`. -/
private def fig1Adj (u v : Fin 8) : Bool :=
  u ≠ v &&
  !(u.1 < 6 && v.1 < 6 && u.1 / 3 == v.1 / 3) &&
  !((u.1 == 0 && v.1 == 6) || (u.1 == 6 && v.1 == 0) ||
    (u.1 == 4 && v.1 == 6) || (u.1 == 6 && v.1 == 4) ||
    (u.1 == 1 && v.1 == 7) || (u.1 == 7 && v.1 == 1) ||
    (u.1 == 3 && v.1 == 7) || (u.1 == 7 && v.1 == 3))

private def fig1CliqueCount (r : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 8)).powersetCard r).filter
    (fun s => ∀ u ∈ s, ∀ v ∈ s, u ≠ v → fig1Adj u v = true) |>.card

private theorem figure1_numVars : figure1Formula.numVars = 2 := by
  decide

private theorem figure1_vertices_eq :
    (satCliqueGraph figure1Formula).vertices = List.range 8 := by
  change List.range (3 * figure1Formula.numVars + figure1Formula.length) = List.range 8
  rw [figure1_numVars]
  rfl

private theorem fig1Adj_iff (u v : {w // w ∈ (satCliqueGraph figure1Formula).vertices}) :
    (satCliqueGraph figure1Formula).induced.Adj u v ↔
      fig1Adj ⟨u.1, List.mem_range.mp (figure1_vertices_eq ▸ u.2)⟩
        ⟨v.1, List.mem_range.mp (figure1_vertices_eq ▸ v.2)⟩ = true := by
  have hdec : ∀ a b : Fin 8,
      (a.1 ≠ b.1 ∧ ((a.1, b.1) ∈ satCliqueEdges figure1Formula ∨
        (b.1, a.1) ∈ satCliqueEdges figure1Formula)) ↔ fig1Adj a b = true := by
    decide
  exact hdec ⟨u.1, List.mem_range.mp (figure1_vertices_eq ▸ u.2)⟩
    ⟨v.1, List.mem_range.mp (figure1_vertices_eq ▸ v.2)⟩

private theorem simplexCount_figure1_eq (k : ℕ) :
    simplexCount
        (cliqueComplex (satCliqueGraph figure1Formula).induced).toPreAbstractSimplicialComplex k =
      fig1CliqueCount (k + 1) := by
  classical
  let e : {w // w ∈ (satCliqueGraph figure1Formula).vertices} ≃ Fin 8 :=
    { toFun := fun u => ⟨u.1, List.mem_range.mp (figure1_vertices_eq ▸ u.2)⟩
      invFun := fun i => ⟨i.1, figure1_vertices_eq.symm ▸ List.mem_range.mpr i.2⟩
      left_inv := fun u => Subtype.ext rfl
      right_inv := fun i => Fin.ext rfl }
  rw [simplexCount_eq_card_kSimplices]
  unfold fig1CliqueCount
  refine Finset.card_bij (fun s _ => s.map e.toEmbedding) ?_ ?_ ?_
  · intro s hs
    obtain ⟨hcl, hcard⟩ := mem_kSimplices_iff.mp hs
    obtain ⟨_, hcl'⟩ := mem_cliqueComplex_iff.mp hcl
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_map, hcard]⟩, fun u hu v hv huv => ?_⟩
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    exact (fig1Adj_iff u' v').mp (hcl' hu' hv' (fun h => huv (congrArg e h)))
  · intro s₁ _ s₂ _ h
    exact Finset.map_injective e.toEmbedding h
  · intro t ht
    obtain ⟨htp, hcl⟩ := Finset.mem_filter.mp ht
    have hcard := (Finset.mem_powersetCard.mp htp).2
    refine ⟨t.map e.symm.toEmbedding, ?_, by ext x; simp⟩
    refine mem_kSimplices_iff.mpr ⟨mem_cliqueComplex_iff.mpr
      ⟨Finset.card_pos.mp (by rw [Finset.card_map, hcard]; omega), fun u hu v hv huv => ?_⟩,
      by rw [Finset.card_map, hcard]⟩
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    exact (fig1Adj_iff _ _).mpr
      (by simpa [e] using hcl u' hu' v' hv' (fun h => huv (congrArg e.symm h)))

/-- **Figure 1 simplex counts** (`main.tex:367`): the clique complex of `G((X₁ ∨ ¬X₂) ∧ (¬X₁ ∨ X₂))`
has `8` vertices, `18` edges, `10` triangles, `1` tetrahedron, and `0` simplices of dimension `≥ 4`.
-/
theorem figure1_simplexCounts :
    let K := (cliqueComplex (satCliqueGraph figure1Formula).induced).toPreAbstractSimplicialComplex
    simplexCount K 0 = 8 ∧ simplexCount K 1 = 18 ∧ simplexCount K 2 = 10 ∧
      simplexCount K 3 = 1 ∧ ∀ k ≥ 4, simplexCount K k = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [simplexCount_figure1_eq]; decide
  · rw [simplexCount_figure1_eq]; decide
  · rw [simplexCount_figure1_eq]; decide
  · rw [simplexCount_figure1_eq]; decide
  · intro k hk
    rw [simplexCount_figure1_eq]
    unfold fig1CliqueCount
    rw [Finset.card_eq_zero]
    ext s
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.notMem_empty, iff_false, not_and]
    intro hcard hcl
    let col : Fin 8 → Fin 4 := fun u =>
      if u.1 < 3 then 0 else if u.1 < 6 then 1 else if u.1 = 6 then 2 else 3
    have hproper : ∀ u v : Fin 8, fig1Adj u v = true → col u ≠ col v := by decide
    have hinj : Set.InjOn col (s : Set (Fin 8)) := fun u hu v hv hEq => by
      by_contra hne
      exact hproper u v (hcl u hu v hv hne) hEq
    have hle : s.card ≤ 4 := by
      have h1 : (s.image col).card = s.card := Finset.card_image_of_injOn hinj
      have h2 : (s.image col).card ≤ Fintype.card (Fin 4) := Finset.card_le_univ _
      rw [Fintype.card_fin] at h2
      omega
    omega

/-- **Figure 1 Euler characteristic** (`main.tex:367`): `χ(Cl(G)) = 8 - 18 + 10 - 1 = -1`. -/
theorem figure1_eulerChar :
    eulerChar
      (cliqueComplex (satCliqueGraph figure1Formula).induced).toPreAbstractSimplicialComplex =
        -1 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := figure1_simplexCounts
  rw [eulerChar_eq_sum_simplexCount, card_vertices_satCliqueGraph, figure1_numVars]
  have h8 : 3 * 2 + figure1Formula.length = 8 := rfl
  rw [h8, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  rw [h0, h1, h2, h3, h4 4 (by omega), h4 5 (by omega), h4 6 (by omega), h4 7 (by omega)]
  norm_num

/-- **Figure 1 `#SAT` count** (`main.tex:367`): `#SAT((X₁ ∨ ¬X₂) ∧ (¬X₁ ∨ X₂)) = 2`. -/
theorem figure1_sharpSAT : SharpSAT figure1Formula = 2 := by
  have hep := eulerChar_satCliqueGraph figure1Formula
  rw [figure1_eulerChar, figure1_numVars] at hep
  norm_num at hep
  omega

/-! ### Edge-count and edge-density formulas (`main.tex:406-409`) -/

private theorem satCliqueGraph_adj_var_var (φ : CNF ℕ)
    {u v : {w // w ∈ (satCliqueGraph φ).vertices}}
    (hu : u.1 < 3 * φ.numVars) (hv : v.1 < 3 * φ.numVars) :
    (satCliqueGraph φ).induced.Adj u v ↔ u.1 / 3 ≠ v.1 / 3 := by
  rw [satCliqueGraph_adj_iff]
  simp only [hu, hv, and_self, ↓reduceDIte]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

private theorem satCliqueGraph_adj_var_clause (φ : CNF ℕ)
    {u v : {w // w ∈ (satCliqueGraph φ).vertices}}
    (hu : u.1 < 3 * φ.numVars) (hv : 3 * φ.numVars ≤ v.1) :
    (satCliqueGraph φ).induced.Adj u v ↔
      have hi : u.1 / 3 < φ.distinctVars.length := by rw [CNF.length_distinctVars]; omega
      have hj : v.1 - 3 * φ.numVars < φ.length := by have := List.mem_range.mp v.2; omega
      (u.1 % 3 = 0 → (φ.distinctVars[u.1 / 3], true) ∉ φ[v.1 - 3 * φ.numVars]) ∧
      (u.1 % 3 = 1 → (φ.distinctVars[u.1 / 3], false) ∉ φ[v.1 - 3 * φ.numVars]) := by
  rw [satCliqueGraph_adj_iff]
  have hnv : ¬v.1 < 3 * φ.numVars := by omega
  simp only [hu, hnv, and_false, ↓reduceDIte]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

private theorem satCliqueGraph_adj_clause_clause (φ : CNF ℕ)
    {u v : {w // w ∈ (satCliqueGraph φ).vertices}}
    (hu : 3 * φ.numVars ≤ u.1) (hv : 3 * φ.numVars ≤ v.1) :
    (satCliqueGraph φ).induced.Adj u v ↔ u.1 ≠ v.1 := by
  rw [satCliqueGraph_adj_iff]
  have hnu : ¬u.1 < 3 * φ.numVars := by omega
  have hnv : ¬v.1 < 3 * φ.numVars := by omega
  simp only [hnu, hnv, and_self, ↓reduceDIte, and_true]

/-- **Exact edge count of `satCliqueGraph φ`** (`main.tex:406`): if every clause `C ∈ φ` has `ℓ`
distinct literals (`C.toFinset.card = ℓ`), then `G(φ)` on `N = 3n + s` vertices satisfies
`2 · |E(G(φ))| = 9 n (n - 1) + 6 n s - 2 ℓ s + s (s - 1)`. -/
theorem satCliqueGraph_edgeCount (φ : CNF ℕ) (ℓ : ℕ)
    (hℓ : ∀ C ∈ φ, C.toFinset.card = ℓ) :
    2 * simplexCount (cliqueComplex (satCliqueGraph φ).induced).toPreAbstractSimplicialComplex 1 =
      9 * φ.numVars * (φ.numVars - 1) + 6 * φ.numVars * φ.length - 2 * ℓ * φ.length +
        φ.length * (φ.length - 1) := by
  classical
  set n := φ.numVars
  set s := φ.length
  set N := 3 * n + s
  set V := {w // w ∈ (satCliqueGraph φ).vertices}
  have hlen : φ.distinctVars.length = n := CNF.length_distinctVars φ
  have hcardV : Fintype.card V = N := card_vertices_satCliqueGraph φ
  let allPairs : Finset (Finset V) := (Finset.univ : Finset V).powersetCard 2
  let edges : Finset (Finset V) :=
    kSimplices (cliqueComplex (satCliqueGraph φ).induced).toPreAbstractSimplicialComplex 1
  let nonEdges : Finset (Finset V) := allPairs \ edges
  have hedges_sub : edges ⊆ allPairs := by
    intro e he
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_kSimplices_iff.mp he).2⟩
  have hsum_card : edges.card + nonEdges.card = Nat.choose N 2 := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card hedges_sub]
    simp [allPairs, Finset.card_powersetCard, hcardV]
  -- Partition `nonEdges` into intra-triple (`3 * n`) and literal-clause (`ℓ * s`) non-edges.
  let mkV : ∀ w, w < N → V := fun w hw => ⟨w, List.mem_range.mpr hw⟩
  let tripleNonEdges : Finset (Finset V) :=
    (Finset.univ : Finset (Fin n × Fin 3)).image fun p =>
      let i := p.1.1
      match p.2.1 with
      | 0 => {mkV (3 * i) (by omega), mkV (3 * i + 1) (by omega)}
      | 1 => {mkV (3 * i) (by omega), mkV (3 * i + 2) (by omega)}
      | _ => {mkV (3 * i + 1) (by omega), mkV (3 * i + 2) (by omega)}
  let clauseNonEdges (j : Fin s) : Finset (Finset V) :=
    (φ[j.1]).toFinset.attach.image fun lit =>
      let v := lit.1.1
      have hv : v ∈ φ.distinctVars := by
        rw [CNF.mem_distinctVars]
        exact CNF.mem_vars.mpr ⟨φ[j.1], List.getElem_mem j.2, lit.1.2,
          List.mem_toFinset.mp lit.2⟩
      let idx := φ.distinctVars.idxOf v
      have hidx : idx < n := by rw [← hlen]; exact List.idxOf_lt_length_iff.mpr hv
      let u : V := if lit.1.2 then mkV (3 * idx) (by omega) else mkV (3 * idx + 1) (by omega)
      {u, mkV (3 * n + j.1) (by omega)}
  have htriple_card : tripleNonEdges.card = 3 * n := by
    rw [Finset.card_image_of_injective]
    · simp [Fintype.card_prod, mul_comm]
    · intro p₁ p₂ hEq
      have hmin_max : ∀ a b c d : ℕ, a < b → c < d →
          ({a, b} : Finset ℕ) = {c, d} → a = c ∧ b = d := by
        intro a b c d hab hcd h
        have ha : a ∈ ({c, d} : Finset ℕ) := by rw [← h]; exact Finset.mem_insert_self a {b}
        have hb : b ∈ ({c, d} : Finset ℕ) := by
          rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        have hc : c ∈ ({a, b} : Finset ℕ) := by rw [h]; exact Finset.mem_insert_self c {d}
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
        omega
      have hmap : ∀ q : Fin n × Fin 3,
          let f : Fin n × Fin 3 → Finset V := fun p =>
            match p.2.1 with
            | 0 => {mkV (3 * p.1.1) (by omega), mkV (3 * p.1.1 + 1) (by omega)}
            | 1 => {mkV (3 * p.1.1) (by omega), mkV (3 * p.1.1 + 2) (by omega)}
            | _ => {mkV (3 * p.1.1 + 1) (by omega), mkV (3 * p.1.1 + 2) (by omega)}
          (f q).image Subtype.val =
            match q.2.1 with
            | 0 => {3 * q.1.1, 3 * q.1.1 + 1}
            | 1 => {3 * q.1.1, 3 * q.1.1 + 2}
            | _ => {3 * q.1.1 + 1, 3 * q.1.1 + 2} := by
        rintro ⟨i, r⟩; fin_cases r <;> simp [mkV]
      have himg : (match p₁.2.1 with
          | 0 => ({3 * p₁.1.1, 3 * p₁.1.1 + 1} : Finset ℕ)
          | 1 => {3 * p₁.1.1, 3 * p₁.1.1 + 2}
          | _ => {3 * p₁.1.1 + 1, 3 * p₁.1.1 + 2}) =
        (match p₂.2.1 with
          | 0 => ({3 * p₂.1.1, 3 * p₂.1.1 + 1} : Finset ℕ)
          | 1 => {3 * p₂.1.1, 3 * p₂.1.1 + 2}
          | _ => {3 * p₂.1.1 + 1, 3 * p₂.1.1 + 2}) := by
        rw [← hmap p₁, ← hmap p₂]
        exact congrArg (Finset.image Subtype.val) hEq
      rcases p₁ with ⟨i₁, r₁⟩; rcases p₂ with ⟨i₂, r₂⟩
      dsimp only at himg
      rcases (show r₁.1 = 0 ∨ r₁.1 = 1 ∨ r₁.1 = 2 by omega) with hr₁ | hr₁ | hr₁ <;>
        rcases (show r₂.1 = 0 ∨ r₂.1 = 1 ∨ r₂.1 = 2 by omega) with hr₂ | hr₂ | hr₂ <;>
        simp only [hr₁, hr₂] at himg
      all_goals
        obtain ⟨h1, h2⟩ := hmin_max _ _ _ _ (by omega) (by omega) himg
        exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
  have hclause_card : ∀ j : Fin s, (clauseNonEdges j).card = ℓ := by
    intro j
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach]
      exact hℓ _ (List.getElem_mem j.2)
    · intro l₁ l₂ hEq
      have himg := congrArg (Finset.image Subtype.val) hEq
      simp only [Finset.image_insert, Finset.image_singleton] at himg
      set v₁ := l₁.1.1; set v₂ := l₂.1.1
      have hv₁ : v₁ ∈ φ.distinctVars := by
        rw [CNF.mem_distinctVars]
        exact CNF.mem_vars.mpr ⟨φ[j.1], List.getElem_mem j.2, l₁.1.2,
          List.mem_toFinset.mp l₁.2⟩
      have hv₂ : v₂ ∈ φ.distinctVars := by
        rw [CNF.mem_distinctVars]
        exact CNF.mem_vars.mpr ⟨φ[j.1], List.getElem_mem j.2, l₂.1.2,
          List.mem_toFinset.mp l₂.2⟩
      have hi₁ : φ.distinctVars.idxOf v₁ < n := by
        rw [← hlen]; exact List.idxOf_lt_length_iff.mpr hv₁
      have hi₂ : φ.distinctVars.idxOf v₂ < n := by
        rw [← hlen]; exact List.idxOf_lt_length_iff.mpr hv₂
      have hu₁_lt :
          (if l₁.1.2 then 3 * φ.distinctVars.idxOf v₁ else 3 * φ.distinctVars.idxOf v₁ + 1) <
            3 * n + j.1 := by split_ifs <;> omega
      have hu₂_lt :
          (if l₂.1.2 then 3 * φ.distinctVars.idxOf v₂ else 3 * φ.distinctVars.idxOf v₂ + 1) <
            3 * n + j.1 := by split_ifs <;> omega
      have hpair :
          (if l₁.1.2 then 3 * φ.distinctVars.idxOf v₁ else 3 * φ.distinctVars.idxOf v₁ + 1) =
            (if l₂.1.2 then 3 * φ.distinctVars.idxOf v₂ else 3 * φ.distinctVars.idxOf v₂ + 1) := by
        have hmem :
            (if l₁.1.2 then 3 * φ.distinctVars.idxOf v₁ else 3 * φ.distinctVars.idxOf v₁ + 1) ∈
              ({(if l₂.1.2 then 3 * φ.distinctVars.idxOf v₂ else 3 * φ.distinctVars.idxOf v₂ + 1),
                3 * n + j.1} : Finset ℕ) := by
          have : (if l₁.1.2 then mkV (3 * φ.distinctVars.idxOf v₁) (by omega)
            else mkV (3 * φ.distinctVars.idxOf v₁ + 1) (by omega)).1 =
              (if l₁.1.2 then 3 * φ.distinctVars.idxOf v₁
                else 3 * φ.distinctVars.idxOf v₁ + 1) := by
            split_ifs <;> rfl
          have hmem' : (if l₁.1.2 then mkV (3 * φ.distinctVars.idxOf v₁) (by omega)
              else mkV (3 * φ.distinctVars.idxOf v₁ + 1) (by omega)).1 ∈
              ({(if l₂.1.2 then mkV (3 * φ.distinctVars.idxOf v₂) (by omega)
                else mkV (3 * φ.distinctVars.idxOf v₂ + 1) (by omega)).1,
                (mkV (3 * n + j.1) (by omega)).1} : Finset ℕ) := by
            rw [← himg]; exact Finset.mem_insert_self _ _
          have h2 : (if l₂.1.2 then mkV (3 * φ.distinctVars.idxOf v₂) (by omega)
            else mkV (3 * φ.distinctVars.idxOf v₂ + 1) (by omega)).1 =
              (if l₂.1.2 then 3 * φ.distinctVars.idxOf v₂
                else 3 * φ.distinctVars.idxOf v₂ + 1) := by
            split_ifs <;> rfl
          rw [this, h2] at hmem'
          exact hmem'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        omega
      have hidx_eq : φ.distinctVars.idxOf v₁ = φ.distinctVars.idxOf v₂ := by
        split_ifs at hpair <;> omega
      have hv_eq : v₁ = v₂ := by
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv₁)
        have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv₂)
        rw [← h1, ← h2]
        simp only [hidx_eq]
      have hb_eq : l₁.1.2 = l₂.1.2 := by
        cases hb1 : l₁.1.2 <;> cases hb2 : l₂.1.2 <;> simp [hb1, hb2] at hpair
        · rfl
        · omega
        · omega
        · rfl
      exact Subtype.ext (Prod.ext hv_eq hb_eq)
  have hdisj_tc : Disjoint tripleNonEdges (Finset.univ.biUnion clauseNonEdges) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨⟨i, r⟩, -, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨j, -, hej⟩ := Finset.mem_biUnion.mp he2
    obtain ⟨lit, -, hEq⟩ := Finset.mem_image.mp hej
    have hmem : mkV (3 * n + j.1) (by omega) ∈
        (match r.1 with
        | 0 => ({mkV (3 * i.1) (by omega), mkV (3 * i.1 + 1) (by omega)} : Finset V)
        | 1 => {mkV (3 * i.1) (by omega), mkV (3 * i.1 + 2) (by omega)}
        | _ => {mkV (3 * i.1 + 1) (by omega), mkV (3 * i.1 + 2) (by omega)}) := by
      rw [← hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    fin_cases r <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hmem <;>
      rcases hmem with h | h <;> have := congrArg Subtype.val h <;> dsimp [mkV] at this <;> omega
  have hdisj_cc :
      ((Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint clauseNonEdges := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨l₁, -, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨l₂, -, hEq⟩ := Finset.mem_image.mp he2
    have hmem : mkV (3 * n + j₁.1) (by omega) ∈
        ({if l₂.1.2 then mkV (3 * φ.distinctVars.idxOf l₂.1.1) (by
            have hv : l₂.1.1 ∈ φ.distinctVars := by
              rw [CNF.mem_distinctVars]
              exact CNF.mem_vars.mpr ⟨φ[j₂.1], List.getElem_mem j₂.2, l₂.1.2,
                List.mem_toFinset.mp l₂.2⟩
            have := List.idxOf_lt_length_iff.mpr hv; omega)
          else mkV (3 * φ.distinctVars.idxOf l₂.1.1 + 1) (by
            have hv : l₂.1.1 ∈ φ.distinctVars := by
              rw [CNF.mem_distinctVars]
              exact CNF.mem_vars.mpr ⟨φ[j₂.1], List.getElem_mem j₂.2, l₂.1.2,
                List.mem_toFinset.mp l₂.2⟩
            have := List.idxOf_lt_length_iff.mpr hv; omega),
          mkV (3 * n + j₂.1) (by omega)} : Finset V) := by
      rw [hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · have hval := congrArg Subtype.val h
      have hv : l₂.1.1 ∈ φ.distinctVars := by
        rw [CNF.mem_distinctVars]
        exact CNF.mem_vars.mpr ⟨φ[j₂.1], List.getElem_mem j₂.2, l₂.1.2,
          List.mem_toFinset.mp l₂.2⟩
      have hidx : φ.distinctVars.idxOf l₂.1.1 < n := by
        rw [← hlen]; exact List.idxOf_lt_length_iff.mpr hv
      split_ifs at hval <;> dsimp [mkV] at hval <;> omega
    · have hval := congrArg Subtype.val h
      dsimp [mkV] at hval
      exact hne (Fin.ext (by omega))
  have hnonEdges_eq : nonEdges = tripleNonEdges ∪ Finset.univ.biUnion clauseNonEdges := by
    ext e
    simp only [nonEdges, Finset.mem_sdiff, allPairs, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, edges, mem_kSimplices_iff,
      AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_cliqueComplex_iff,
      Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ]
    constructor
    · rintro ⟨hcard, hnot⟩
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
      have hnadj : ¬(satCliqueGraph φ).induced.Adj u v := by
        intro hadj
        apply hnot
        refine ⟨⟨⟨u, Finset.mem_insert_self u {v}⟩, ?_⟩, Finset.card_pair huv⟩
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact hadj
        · exact hadj.symm
        · exact (hxy rfl).elim
      by_cases hu3 : u.1 < 3 * n <;> by_cases hv3 : v.1 < 3 * n
      · left
        have hdiv : u.1 / 3 = v.1 / 3 := by
          by_contra h
          exact hnadj ((satCliqueGraph_adj_var_var φ hu3 hv3).mpr h)
        set i := u.1 / 3
        have hi : i < n := by omega
        have hpair_cases : (u.1 % 3 = 0 ∧ v.1 % 3 = 1) ∨ (u.1 % 3 = 1 ∧ v.1 % 3 = 0) ∨
            (u.1 % 3 = 0 ∧ v.1 % 3 = 2) ∨ (u.1 % 3 = 2 ∧ v.1 % 3 = 0) ∨
            (u.1 % 3 = 1 ∧ v.1 % 3 = 2) ∨ (u.1 % 3 = 2 ∧ v.1 % 3 = 1) := by
          have : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
          omega
        rcases hpair_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Finset.mem_image.mpr ⟨(⟨i, hi⟩, 0), Finset.mem_univ _,
            congrArg₂ (fun a b => ({a, b} : Finset V))
              (Subtype.ext (by dsimp [mkV]; omega)) (Subtype.ext (by dsimp [mkV]; omega))⟩
        · exact Finset.mem_image.mpr ⟨(⟨i, hi⟩, 0), Finset.mem_univ _,
            (congrArg₂ (fun a b => ({a, b} : Finset V))
              (Subtype.ext (by dsimp [mkV]; omega)) (Subtype.ext (by dsimp [mkV]; omega))).trans
              (Finset.pair_comm v u)⟩
        · exact Finset.mem_image.mpr ⟨(⟨i, hi⟩, 1), Finset.mem_univ _,
            congrArg₂ (fun a b => ({a, b} : Finset V))
              (Subtype.ext (by dsimp [mkV]; omega)) (Subtype.ext (by dsimp [mkV]; omega))⟩
        · exact Finset.mem_image.mpr ⟨(⟨i, hi⟩, 1), Finset.mem_univ _,
            (congrArg₂ (fun a b => ({a, b} : Finset V))
              (Subtype.ext (by dsimp [mkV]; omega)) (Subtype.ext (by dsimp [mkV]; omega))).trans
              (Finset.pair_comm v u)⟩
        · exact Finset.mem_image.mpr ⟨(⟨i, hi⟩, 2), Finset.mem_univ _,
            congrArg₂ (fun a b => ({a, b} : Finset V))
              (Subtype.ext (by dsimp [mkV]; omega)) (Subtype.ext (by dsimp [mkV]; omega))⟩
        · exact Finset.mem_image.mpr ⟨(⟨i, hi⟩, 2), Finset.mem_univ _,
            (congrArg₂ (fun a b => ({a, b} : Finset V))
              (Subtype.ext (by dsimp [mkV]; omega)) (Subtype.ext (by dsimp [mkV]; omega))).trans
              (Finset.pair_comm v u)⟩
      · right
        have hj : v.1 - 3 * n < s := by have := List.mem_range.mp v.2; omega
        rw [satCliqueGraph_adj_var_clause φ hu3 (by omega)] at hnadj
        refine ⟨⟨v.1 - 3 * n, hj⟩, Finset.mem_image.mpr ?_⟩
        by_cases hm0 : u.1 % 3 = 0
        · have hmem : (φ.distinctVars[u.1 / 3]'(by omega), true) ∈ φ[v.1 - 3 * n] := by
            by_contra h
            exact hnadj ⟨fun _ => h, by omega⟩
          have hlit : (φ.distinctVars[u.1 / 3]'(by omega), true) ∈ (φ[v.1 - 3 * n]).toFinset :=
            List.mem_toFinset.mpr hmem
          refine ⟨⟨(φ.distinctVars[u.1 / 3]'(by omega), true), hlit⟩, Finset.mem_attach _ _, ?_⟩
          have hidx := List.Nodup.idxOf_getElem (CNF.nodup_distinctVars φ) (u.1 / 3) (by omega)
          simp only [↓reduceIte, hidx]
          exact congrArg₂ (fun a b => ({a, b} : Finset V))
            (Subtype.ext (by dsimp [mkV]; omega)) (Subtype.ext (by dsimp [mkV]; omega))
        · have hm1 : u.1 % 3 = 1 := by
            by_contra h1
            exact hnadj ⟨fun h0 => (hm0 h0).elim, fun h => (h1 h).elim⟩
          have hmem : (φ.distinctVars[u.1 / 3]'(by omega), false) ∈ φ[v.1 - 3 * n] := by
            by_contra h
            exact hnadj ⟨fun h0 => (hm0 h0).elim, fun _ => h⟩
          have hlit : (φ.distinctVars[u.1 / 3]'(by omega), false) ∈ (φ[v.1 - 3 * n]).toFinset :=
            List.mem_toFinset.mpr hmem
          refine ⟨⟨(φ.distinctVars[u.1 / 3]'(by omega), false), hlit⟩, Finset.mem_attach _ _, ?_⟩
          have hidx := List.Nodup.idxOf_getElem (CNF.nodup_distinctVars φ) (u.1 / 3) (by omega)
          simp only [Bool.false_eq_true, ↓reduceIte, hidx]
          exact congrArg₂ (fun a b => ({a, b} : Finset V))
            (Subtype.ext (by dsimp [mkV]; omega)) (Subtype.ext (by dsimp [mkV]; omega))
      · right
        have hj : u.1 - 3 * n < s := by have := List.mem_range.mp u.2; omega
        have hnadj' : ¬(satCliqueGraph φ).induced.Adj v u := fun h => hnadj h.symm
        rw [satCliqueGraph_adj_var_clause φ hv3 (by omega)] at hnadj'
        refine ⟨⟨u.1 - 3 * n, hj⟩, Finset.mem_image.mpr ?_⟩
        by_cases hm0 : v.1 % 3 = 0
        · have hmem : (φ.distinctVars[v.1 / 3]'(by omega), true) ∈ φ[u.1 - 3 * n] := by
            by_contra h; exact hnadj' ⟨fun _ => h, by omega⟩
          have hlit : (φ.distinctVars[v.1 / 3]'(by omega), true) ∈ (φ[u.1 - 3 * n]).toFinset :=
            List.mem_toFinset.mpr hmem
          refine ⟨⟨(φ.distinctVars[v.1 / 3]'(by omega), true), hlit⟩, Finset.mem_attach _ _, ?_⟩
          have hidx := List.Nodup.idxOf_getElem (CNF.nodup_distinctVars φ) (v.1 / 3) (by omega)
          simp only [↓reduceIte, hidx]
          exact (congrArg₂ (fun a b => ({a, b} : Finset V))
            (Subtype.ext (by dsimp [mkV]; omega)) (Subtype.ext (by dsimp [mkV]; omega))).trans
            (Finset.pair_comm v u)
        · have hm1 : v.1 % 3 = 1 := by
            by_contra h1; exact hnadj' ⟨fun h0 => (hm0 h0).elim, fun h => (h1 h).elim⟩
          have hmem : (φ.distinctVars[v.1 / 3]'(by omega), false) ∈ φ[u.1 - 3 * n] := by
            by_contra h; exact hnadj' ⟨fun h0 => (hm0 h0).elim, fun _ => h⟩
          have hlit : (φ.distinctVars[v.1 / 3]'(by omega), false) ∈ (φ[u.1 - 3 * n]).toFinset :=
            List.mem_toFinset.mpr hmem
          refine ⟨⟨(φ.distinctVars[v.1 / 3]'(by omega), false), hlit⟩, Finset.mem_attach _ _, ?_⟩
          have hidx := List.Nodup.idxOf_getElem (CNF.nodup_distinctVars φ) (v.1 / 3) (by omega)
          simp only [Bool.false_eq_true, ↓reduceIte, hidx]
          exact (congrArg₂ (fun a b => ({a, b} : Finset V))
            (Subtype.ext (by dsimp [mkV]; omega)) (Subtype.ext (by dsimp [mkV]; omega))).trans
            (Finset.pair_comm v u)
      · exfalso
        exact hnadj ((satCliqueGraph_adj_clause_clause φ (by omega) (by omega)).mpr
          fun h => huv (Subtype.ext h))
    · rintro (he | ⟨j, he⟩)
      · obtain ⟨⟨i, r⟩, -, rfl⟩ := Finset.mem_image.mp he
        fin_cases r
        all_goals
          refine ⟨Finset.card_pair
              (by intro h; have := congrArg Subtype.val h; dsimp [mkV] at this; omega),
            fun ⟨⟨_, hcl⟩, _⟩ => ?_⟩
          have hadj := hcl (Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            (by intro h; have := congrArg Subtype.val h; dsimp [mkV] at this; omega)
          rw [satCliqueGraph_adj_var_var φ (by dsimp [mkV]; omega) (by dsimp [mkV]; omega)] at hadj
          dsimp [mkV] at hadj
          omega
      · obtain ⟨lit, -, rfl⟩ := Finset.mem_image.mp he
        have hv : lit.1.1 ∈ φ.distinctVars := by
          rw [CNF.mem_distinctVars]
          exact CNF.mem_vars.mpr ⟨φ[j.1], List.getElem_mem j.2, lit.1.2,
            List.mem_toFinset.mp lit.2⟩
        have hidx : φ.distinctVars.idxOf lit.1.1 < n := by
          rw [← hlen]; exact List.idxOf_lt_length_iff.mpr hv
        have hget : φ.distinctVars[φ.distinctVars.idxOf lit.1.1]'(by omega) = lit.1.1 :=
          List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)
        refine ⟨Finset.card_pair (by
          intro h; have := congrArg Subtype.val h
          split_ifs at this <;> dsimp [mkV] at this <;> omega),
          fun ⟨⟨_, hcl⟩, _⟩ => ?_⟩
        have hadj := hcl (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (by intro h; have := congrArg Subtype.val h
              split_ifs at this <;> dsimp [mkV] at this <;> omega)
        have hlit_mem : (lit.1.1, lit.1.2) ∈ φ[j.1] := List.mem_toFinset.mp lit.2
        cases hb : lit.1.2
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hadj
          rw [satCliqueGraph_adj_var_clause φ (by dsimp [mkV]; omega)
            (by dsimp [mkV]; omega)] at hadj
          have h1 := hadj.2 (by dsimp [mkV]; omega)
          simp only [mkV, show (3 * φ.distinctVars.idxOf lit.1.1 + 1) / 3 =
            φ.distinctVars.idxOf lit.1.1 by omega, show 3 * n + j.1 - 3 * φ.numVars = j.1 by omega,
            hget] at h1
          rw [hb] at hlit_mem
          exact h1 hlit_mem
        · simp only [hb, ↓reduceIte] at hadj
          rw [satCliqueGraph_adj_var_clause φ (by dsimp [mkV]; omega)
            (by dsimp [mkV]; omega)] at hadj
          have h0 := hadj.1 (by dsimp [mkV]; omega)
          simp only [mkV, show 3 * φ.distinctVars.idxOf lit.1.1 / 3 =
            φ.distinctVars.idxOf lit.1.1 by omega, show 3 * n + j.1 - 3 * φ.numVars = j.1 by omega,
            hget] at h0
          rw [hb] at hlit_mem
          exact h0 hlit_mem
  have hnonEdges_card : nonEdges.card = 3 * n + ℓ * s := by
    rw [hnonEdges_eq, Finset.card_union_of_disjoint hdisj_tc, htriple_card,
      Finset.card_biUnion hdisj_cc]
    simp [hclause_card, mul_comm]
  have h2choose : 2 * Nat.choose N 2 = N * (N - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd]
  have h2edges : 2 * edges.card + 2 * (3 * n + ℓ * s) = N * (N - 1) := by
    rw [← h2choose, ← hsum_card, hnonEdges_card]; ring
  change 2 * edges.card = 9 * n * (n - 1) + 6 * n * s - 2 * ℓ * s + s * (s - 1)
  have hle : 2 * ℓ * s ≤ 9 * n * (n - 1) + 6 * n * s := by
    by_cases hn0 : n = 0
    · have : s = 0 ∨ ℓ = 0 := by
        by_contra h
        push Not at h
        have hpos : 0 < s := Nat.pos_of_ne_zero h.1
        have hC : φ[0] ∈ φ := List.getElem_mem hpos
        have hcardC := hℓ _ hC
        have hne : φ[0].toFinset.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨lit, hlit⟩ := hne
        have hv : lit.1 ∈ φ.distinctVars := by
          rw [CNF.mem_distinctVars]
          exact CNF.mem_vars.mpr ⟨φ[0], hC, lit.2, List.mem_toFinset.mp hlit⟩
        have hposn : 0 < φ.distinctVars.length := List.length_pos_of_mem hv
        omega
      rcases this with hs0 | hℓ0
      · simp [hn0, hs0]
      · simp [hn0, hℓ0]
    · by_cases hs0 : s = 0
      · simp [hs0]
      · have hne_le : ℓ ≤ 2 * n := by
          have hC : φ[0] ∈ φ := List.getElem_mem (Nat.pos_of_ne_zero hs0)
          have hsub : (φ[0]).toFinset ⊆
              φ.distinctVars.toFinset ×ˢ ({true, false} : Finset Bool) := by
            intro lit hlit
            refine Finset.mem_product.mpr ⟨List.mem_toFinset.mpr ?_, by cases lit.2 <;> simp⟩
            rw [CNF.mem_distinctVars]
            exact CNF.mem_vars.mpr ⟨φ[0], hC, lit.2, List.mem_toFinset.mp hlit⟩
          have hc := Finset.card_le_card hsub
          rw [hℓ _ hC, Finset.card_product,
            List.toFinset_card_of_nodup (CNF.nodup_distinctVars φ), hlen] at hc
          simpa [mul_comm] using hc
        nlinarith
  have halg : N * (N - 1) =
      9 * n * (n - 1) + 6 * n * s + s * (s - 1) + 6 * n := by
    by_cases hn0 : n = 0 <;> by_cases hs0 : s = 0
    · simp [N, hn0, hs0]
    · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
      simp only [N, hn0, mul_zero, zero_add]
      zify [hs1]; ring
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have h3n1 : 1 ≤ 3 * n := by omega
      simp only [N, hs0, add_zero, mul_zero]
      zify [hn1, h3n1]; ring
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
      have hN1 : 1 ≤ 3 * n + s := by omega
      dsimp only [N]
      zify [hn1, hs1, hN1]; ring
  rw [halg] at h2edges
  rw [mul_assoc 2 ℓ s] at hle ⊢
  omega

/-- **Edge density in the `(3, 4)`-SAT regime** (`main.tex:409`): for `ℓ = 3`, `n ≥ 1`, and
`3s = 4n` (`N = 3n + s`), the edge density `γ = |E(G(φ))| / N²` satisfies
`γ = (1/2) (1 - 165 / (169 n))`. -/
theorem satCliqueGraph_edgeDensity_eq (φ : CNF ℕ) (hn : 1 ≤ φ.numVars)
    (h3 : ∀ C ∈ φ, C.toFinset.card = 3) (h4 : 3 * φ.length = 4 * φ.numVars) :
    (simplexCount (cliqueComplex (satCliqueGraph φ).induced).toPreAbstractSimplicialComplex 1 : ℝ) /
        ((3 * φ.numVars + φ.length : ℕ) : ℝ) ^ 2 =
      (1 / 2 : ℝ) * (1 - 165 / (169 * (φ.numVars : ℝ))) := by
  have he := satCliqueGraph_edgeCount φ 3 h3
  set n := φ.numVars
  set s := φ.length
  have hns : 2 * 3 * s ≤ 9 * n * (n - 1) + 6 * n * s := by nlinarith
  have heR : (2 : ℝ) *
      (simplexCount (cliqueComplex (satCliqueGraph φ).induced).toPreAbstractSimplicialComplex 1 :
        ℝ) =
      9 * (n : ℝ) * ((n : ℝ) - 1) + 6 * (n : ℝ) * (s : ℝ) - 6 * (s : ℝ) +
        (s : ℝ) * ((s : ℝ) - 1) := by
    have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hn
    have hs1 : 1 ≤ s := by omega
    have hsub2 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hs1
    have hcast : (2 * simplexCount
        (cliqueComplex (satCliqueGraph φ).induced).toPreAbstractSimplicialComplex 1 : ℕ) +
        2 * 3 * s = 9 * n * (n - 1) + 6 * n * s + s * (s - 1) := by omega
    have hR : ((2 * simplexCount
        (cliqueComplex (satCliqueGraph φ).induced).toPreAbstractSimplicialComplex 1 +
        2 * 3 * s : ℕ) : ℝ) =
        ((9 * n * (n - 1) + 6 * n * s + s * (s - 1) : ℕ) : ℝ) := by exact_mod_cast hcast
    push_cast [hsub1, hsub2] at hR
    linarith
  have h4R : (3 : ℝ) * (s : ℝ) = 4 * (n : ℝ) := by exact_mod_cast h4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < ((3 * n + s : ℕ) : ℝ) := by positivity
  have hN_cast : ((3 * n + s : ℕ) : ℝ) = 3 * (n : ℝ) + (s : ℝ) := by push_cast; rfl
  rw [hN_cast]
  field_simp
  nlinarith

/-- **Turán edge-density threshold** (`main.tex:409`): in the `(3, 4)`-SAT regime,
`γ > (1/2) (1 - 1/n)`. -/
theorem satCliqueGraph_edgeDensity_gt (φ : CNF ℕ) (hn : 1 ≤ φ.numVars)
    (h3 : ∀ C ∈ φ, C.toFinset.card = 3) (h4 : 3 * φ.length = 4 * φ.numVars) :
    (1 / 2 : ℝ) * (1 - 1 / (φ.numVars : ℝ)) <
      (simplexCount (cliqueComplex (satCliqueGraph φ).induced).toPreAbstractSimplicialComplex 1 :
        ℝ) / ((3 * φ.numVars + φ.length : ℕ) : ℝ) ^ 2 := by
  rw [satCliqueGraph_edgeDensity_eq φ hn h3 h4]
  have hn_pos : (0 : ℝ) < (φ.numVars : ℝ) := by positivity
  have hlt : (165 : ℝ) / (169 * (φ.numVars : ℝ)) < 1 / (φ.numVars : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hn_pos]
    nlinarith
  linarith

/-! ### Linear-degree clique-density decay and universal homology vanishing -/

/-- Peak binomial term lemma: for `1 ≤ r < N` and `x = r / (N - r)`,
`(1 + x)^N ≤ (N + 1) * choose N r * x^r`. -/
private theorem one_add_pow_le_succ_mul_choose_mul_pow {N r : ℕ} (hr1 : 1 ≤ r) (hrN : r < N) :
    (1 + (r : ℝ) / ((N - r : ℕ) : ℝ)) ^ N ≤
      (N + 1 : ℝ) * (Nat.choose N r : ℝ) * ((r : ℝ) / ((N - r : ℕ) : ℝ)) ^ r := by
  set x : ℝ := (r : ℝ) / ((N - r : ℕ) : ℝ)
  have hx_pos : 0 < x := by
    have : (0 : ℝ) < ((N - r : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hrN
    positivity
  have hterm : ∀ j ≤ N,
      (Nat.choose N j : ℝ) * x ^ j ≤ (Nat.choose N r : ℝ) * x ^ r := by
    have hinc : ∀ j < r,
        (Nat.choose N j : ℝ) * x ^ j ≤ (Nat.choose N (j + 1) : ℝ) * x ^ (j + 1) := by
      intro j hj
      have hsucc : ((j + 1 : ℕ) : ℝ) * (Nat.choose N (j + 1) : ℝ) =
          ((N - j : ℕ) : ℝ) * (Nat.choose N j : ℝ) := by
        exact_mod_cast (show (j + 1) * Nat.choose N (j + 1) = (N - j) * Nat.choose N j by
          simpa [Nat.mul_comm] using Nat.choose_succ_right_eq N j)
      have hj1 : (0 : ℝ) < (j + 1 : ℕ) := by positivity
      have hNr : (0 : ℝ) < ((N - r : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hrN
      have hge1 : (1 : ℝ) ≤ ((N - j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) * x := by
        rw [show x = (r : ℝ) / ((N - r : ℕ) : ℝ) from rfl, div_mul_div_comm,
          one_le_div (by positivity)]
        have h1 : (j + 1 : ℕ) ≤ r := hj
        have h2 : N - r ≤ N - j := Nat.sub_le_sub_left (le_of_lt hj) N
        have h1R : ((j + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1
        have h2R : ((N - r : ℕ) : ℝ) ≤ ((N - j : ℕ) : ℝ) := by exact_mod_cast h2
        nlinarith
      calc (Nat.choose N j : ℝ) * x ^ j
          ≤ (((N - j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) * x) * ((Nat.choose N j : ℝ) * x ^ j) :=
            le_mul_of_one_le_left (by positivity) hge1
        _ = ((((N - j : ℕ) : ℝ) * (Nat.choose N j : ℝ)) / ((j + 1 : ℕ) : ℝ)) * x ^ (j + 1) := by
            rw [pow_succ]; ring
        _ = (Nat.choose N (j + 1) : ℝ) * x ^ (j + 1) := by
            rw [← hsucc, mul_div_cancel_left₀ _ (ne_of_gt hj1)]
    have hdec : ∀ j, r ≤ j → j < N →
        (Nat.choose N (j + 1) : ℝ) * x ^ (j + 1) ≤ (Nat.choose N j : ℝ) * x ^ j := by
      intro j hjr hjN
      have hsucc : ((j + 1 : ℕ) : ℝ) * (Nat.choose N (j + 1) : ℝ) =
          ((N - j : ℕ) : ℝ) * (Nat.choose N j : ℝ) := by
        exact_mod_cast (show (j + 1) * Nat.choose N (j + 1) = (N - j) * Nat.choose N j by
          simpa [Nat.mul_comm] using Nat.choose_succ_right_eq N j)
      have hj1 : (0 : ℝ) < (j + 1 : ℕ) := by positivity
      have hNr : (0 : ℝ) < ((N - r : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hrN
      have hle1 : ((N - j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) * x ≤ 1 := by
        rw [show x = (r : ℝ) / ((N - r : ℕ) : ℝ) from rfl, div_mul_div_comm,
          div_le_one (by positivity)]
        have h1 : r ≤ j + 1 := by omega
        have h2 : N - j ≤ N - r := Nat.sub_le_sub_left hjr N
        have h1R : (r : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast h1
        have h2R : ((N - j : ℕ) : ℝ) ≤ ((N - r : ℕ) : ℝ) := by exact_mod_cast h2
        nlinarith
      calc (Nat.choose N (j + 1) : ℝ) * x ^ (j + 1)
          = ((((N - j : ℕ) : ℝ) * (Nat.choose N j : ℝ)) / ((j + 1 : ℕ) : ℝ)) * x ^ (j + 1) := by
            rw [← hsucc, mul_div_cancel_left₀ _ (ne_of_gt hj1)]
        _ = (((N - j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) * x) * ((Nat.choose N j : ℝ) * x ^ j) := by
            rw [pow_succ]; ring
        _ ≤ 1 * ((Nat.choose N j : ℝ) * x ^ j) :=
            mul_le_mul_of_nonneg_right hle1 (by positivity)
        _ = (Nat.choose N j : ℝ) * x ^ j := one_mul _
    intro j hjN
    by_cases hjr : j ≤ r
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjr
      induction d generalizing j with
      | zero => rw [add_zero] at hd; subst hd; exact le_rfl
      | succ d ih =>
        have h1 := hinc j (by omega)
        have h2 := ih (j + 1) (by omega) (by omega) (by omega)
        exact h1.trans h2
    · have hdown : ∀ d : ℕ, r + d ≤ N →
          (Nat.choose N (r + d) : ℝ) * x ^ (r + d) ≤ (Nat.choose N r : ℝ) * x ^ r := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hle
          exact (hdec (r + d) (by omega) (by omega)).trans (ih (by omega))
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ j by omega)
      exact hdown d hjN
  have hbin : (1 + x) ^ N = ∑ j ∈ Finset.range (N + 1), (Nat.choose N j : ℝ) * x ^ j := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_comm]
  rw [hbin]
  calc ∑ j ∈ Finset.range (N + 1), (Nat.choose N j : ℝ) * x ^ j
      ≤ ∑ _j ∈ Finset.range (N + 1), (Nat.choose N r : ℝ) * x ^ r :=
        Finset.sum_le_sum fun j hj => hterm j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = (N + 1 : ℝ) * ((Nat.choose N r : ℝ) * x ^ r) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
    _ = (N + 1 : ℝ) * (Nat.choose N r : ℝ) * x ^ r := by ring

/-- **Complement-matching clique-density upper bound** (`## Formalization Notes` for
`main.tex:410-413,454-457`): if `G` on `V` (`N = |V|`) has `t` pairwise vertex-disjoint non-edges,
then for every `k` with `k + 1 < N`,
`ζ_k(G) = |S_k(Cl(G))| / choose N (k + 1) ≤ (N + 1) · (1 - ((k + 1) / N)²)^t`. -/
theorem cliqueDensity_le_of_complMatching {V : Type*} [Fintype V] (G : SimpleGraph V)
    {t : ℕ} (u v : Fin t → V)
    (hnonadj : ∀ i, u i ≠ v i ∧ ¬G.Adj (u i) (v i))
    (hu_inj : Function.Injective u) (hv_inj : Function.Injective v)
    (huv_disj : ∀ i j, u i ≠ v j)
    {k : ℕ} (hk : k + 1 < Fintype.card V) :
    (simplexCount (cliqueComplex G).toPreAbstractSimplicialComplex k : ℝ) /
        (Nat.choose (Fintype.card V) (k + 1) : ℝ) ≤
      (Fintype.card V + 1 : ℝ) *
        (1 - ((k + 1 : ℝ) / (Fintype.card V : ℝ)) ^ 2) ^ t := by
  classical
  set N := Fintype.card V
  set r := k + 1
  set x : ℝ := (r : ℝ) / ((N - r : ℕ) : ℝ)
  have hx_pos : 0 < x := by
    have : (0 : ℝ) < ((N - r : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
    positivity
  have h1x_pos : 0 < 1 + x := by linarith
  have h2t_le : 2 * t ≤ N := by
    let f : Fin t ⊕ Fin t ↪ V :=
      ⟨Sum.elim u v, by
        rintro (i | i) (j | j) h
        · exact congrArg Sum.inl (hu_inj h)
        · exact (huv_disj i j h).elim
        · exact (huv_disj j i h.symm).elim
        · exact congrArg Sum.inr (hv_inj h)⟩
    have hc := Fintype.card_le_of_embedding f
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    omega
  -- Generating function over subsets `s : Finset V` containing at most one vertex per pair
  -- `{u i, v i}`.
  let Valid : Finset (Finset V) :=
    Finset.univ.filter fun s => ∀ i : Fin t, ¬(u i ∈ s ∧ v i ∈ s)
  have hgen : ∑ s ∈ Valid, x ^ s.card = (1 + 2 * x) ^ t * (1 + x) ^ (N - 2 * t) := by
    let pairVerts : Finset V := Finset.univ.image u ∪ Finset.univ.image v
    let remVerts : Finset V := Finset.univ \ pairVerts
    have hdisj_uv : Disjoint (Finset.univ.image u) (Finset.univ.image v) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw1
      obtain ⟨j, -, hij⟩ := Finset.mem_image.mp hw2
      exact huv_disj i j hij.symm
    have hpair_card : pairVerts.card = 2 * t := by
      rw [Finset.card_union_of_disjoint hdisj_uv, Finset.card_image_of_injective _ hu_inj,
        Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
      ring
    have hrem_card : remVerts.card = N - 2 * t := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hpair_card]
    -- Biject `Valid` with `(Fin t → Fin 3) × (remVerts.powerset)`.
    let pairChoice : Fin t → Fin 3 → Finset V := fun i c =>
      match c.1 with
      | 0 => ∅
      | 1 => {u i}
      | _ => {v i}
    let build : (Fin t → Fin 3) × Finset V → Finset V := fun p =>
      (Finset.univ.biUnion fun i => pairChoice i (p.1 i)) ∪ p.2
    have hpair_disj : ∀ (f : Fin t → Fin 3),
        ((Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint
          (fun i => pairChoice i (f i)) := by
      intro f i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro w hw1 hw2
      rcases (show (f i).1 = 0 ∨ (f i).1 = 1 ∨ (f i).1 = 2 by omega) with h1 | h1 | h1 <;>
        rcases (show (f j).1 = 0 ∨ (f j).1 = 1 ∨ (f j).1 = 2 by omega) with h2 | h2 | h2
      all_goals
        simp only [pairChoice, h1, h2, Finset.notMem_empty, Finset.mem_singleton] at hw1 hw2
      · exact hij (hu_inj (hw1.symm.trans hw2))
      · exact huv_disj i j (hw1.symm.trans hw2)
      · exact huv_disj j i (hw2.symm.trans hw1)
      · exact hij (hv_inj (hw1.symm.trans hw2))
    have hbuild_disj : ∀ (f : Fin t → Fin 3) (T : Finset V), T ⊆ remVerts →
        Disjoint (Finset.univ.biUnion fun i => pairChoice i (f i)) T := by
      intro f T hT
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      obtain ⟨i, -, hwi⟩ := Finset.mem_biUnion.mp hw1
      have hwP : w ∈ pairVerts := by
        rcases (show (f i).1 = 0 ∨ (f i).1 = 1 ∨ (f i).1 = 2 by omega) with h | h | h
        · simp only [pairChoice, h, Finset.notMem_empty] at hwi
        · simp only [pairChoice, h, Finset.mem_singleton] at hwi
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hwi.symm⟩)
        · simp only [pairChoice, h, Finset.mem_singleton] at hwi
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hwi.symm⟩)
      exact (Finset.mem_sdiff.mp (hT hw2)).2 hwP
    have hbuild_card : ∀ (f : Fin t → Fin 3) (T : Finset V), T ⊆ remVerts →
        (build (f, T)).card = (∑ i : Fin t, (pairChoice i (f i)).card) + T.card := by
      intro f T hT
      rw [Finset.card_union_of_disjoint (hbuild_disj f T hT), Finset.card_biUnion (hpair_disj f)]
    have hsum_eq :
        ∑ s ∈ Valid, x ^ s.card =
          ∑ p ∈ (Finset.univ : Finset (Fin t → Fin 3)) ×ˢ remVerts.powerset,
            x ^ (build p).card := by
      symm
      refine Finset.sum_bij (fun p _ => build p) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro p hp
        obtain ⟨-, hTp⟩ := Finset.mem_product.mp hp
        have hT : p.2 ⊆ remVerts := Finset.mem_powerset.mp hTp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ⟨hu_mem, hv_mem⟩ => ?_⟩
        have hu_notT : u i ∉ p.2 := fun h =>
          (Finset.mem_sdiff.mp (hT h)).2
            (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
        have hv_notT : v i ∉ p.2 := fun h =>
          (Finset.mem_sdiff.mp (hT h)).2
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
        have huB := (Finset.mem_union.mp hu_mem).resolve_right hu_notT
        have hvB := (Finset.mem_union.mp hv_mem).resolve_right hv_notT
        obtain ⟨i₁, -, h1⟩ := Finset.mem_biUnion.mp huB
        obtain ⟨i₂, -, h2⟩ := Finset.mem_biUnion.mp hvB
        have hi₁ : i₁ = i ∧ (p.1 i).1 = 1 := by
          rcases (show (p.1 i₁).1 = 0 ∨ (p.1 i₁).1 = 1 ∨ (p.1 i₁).1 = 2 by omega) with h | h | h
          · simp only [pairChoice, h, Finset.notMem_empty] at h1
          · simp only [pairChoice, h, Finset.mem_singleton] at h1
            exact ⟨hu_inj h1.symm, by rw [← hu_inj h1.symm]; exact h⟩
          · simp only [pairChoice, h, Finset.mem_singleton] at h1
            exact (huv_disj i i₁ h1).elim
        have hi₂ : i₂ = i ∧ (p.1 i).1 = 2 := by
          rcases (show (p.1 i₂).1 = 0 ∨ (p.1 i₂).1 = 1 ∨ (p.1 i₂).1 = 2 by omega) with h | h | h
          · simp only [pairChoice, h, Finset.notMem_empty] at h2
          · simp only [pairChoice, h, Finset.mem_singleton] at h2
            exact (huv_disj i₂ i h2.symm).elim
          · simp only [pairChoice, h, Finset.mem_singleton] at h2
            exact ⟨hv_inj h2.symm, by rw [← hv_inj h2.symm]; exact h⟩
        omega
      · intro p₁ hp₁ p₂ hp₂ hEq
        have hT₁ : p₁.2 ⊆ remVerts := Finset.mem_powerset.mp (Finset.mem_product.mp hp₁).2
        have hT₂ : p₂.2 ⊆ remVerts := Finset.mem_powerset.mp (Finset.mem_product.mp hp₂).2
        have h2 : p₁.2 = p₂.2 := by
          ext w
          constructor <;> intro hw
          · have hmem : w ∈ build p₂ := hEq ▸ Finset.mem_union_right _ hw
            refine (Finset.mem_union.mp hmem).resolve_left fun hB => ?_
            exact Finset.disjoint_left.mp (hbuild_disj p₂.1 p₁.2 hT₁) hB hw
          · have hmem : w ∈ build p₁ := hEq.symm ▸ Finset.mem_union_right _ hw
            refine (Finset.mem_union.mp hmem).resolve_left fun hB => ?_
            exact Finset.disjoint_left.mp (hbuild_disj p₁.1 p₂.2 hT₂) hB hw
        have h1 : p₁.1 = p₂.1 := by
          funext i
          have hmem_u : u i ∈ build p₁ ↔ u i ∈ build p₂ := by rw [hEq]
          have hmem_v : v i ∈ build p₁ ↔ v i ∈ build p₂ := by rw [hEq]
          have hchu : ∀ p : (Fin t → Fin 3) × Finset V, p.2 ⊆ remVerts →
              (u i ∈ build p ↔ (p.1 i).1 = 1) := by
            intro p hT
            have hnotT : u i ∉ p.2 := fun h =>
              (Finset.mem_sdiff.mp (hT h)).2
                (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
            simp only [build, Finset.mem_union, hnotT, or_false, Finset.mem_biUnion,
              Finset.mem_univ, true_and]
            constructor
            · rintro ⟨j, hj⟩
              rcases (show (p.1 j).1 = 0 ∨ (p.1 j).1 = 1 ∨ (p.1 j).1 = 2 by omega) with h | h | h
              · simp only [pairChoice, h, Finset.notMem_empty] at hj
              · simp only [pairChoice, h, Finset.mem_singleton] at hj
                rw [← hu_inj hj.symm]; exact h
              · simp only [pairChoice, h, Finset.mem_singleton] at hj
                exact (huv_disj i j hj).elim
            · intro h; exact ⟨i, by simp [pairChoice, h]⟩
          have hchv : ∀ p : (Fin t → Fin 3) × Finset V, p.2 ⊆ remVerts →
              (v i ∈ build p ↔ (p.1 i).1 = 2) := by
            intro p hT
            have hnotT : v i ∉ p.2 := fun h =>
              (Finset.mem_sdiff.mp (hT h)).2
                (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
            simp only [build, Finset.mem_union, hnotT, or_false, Finset.mem_biUnion,
              Finset.mem_univ, true_and]
            constructor
            · rintro ⟨j, hj⟩
              rcases (show (p.1 j).1 = 0 ∨ (p.1 j).1 = 1 ∨ (p.1 j).1 = 2 by omega) with h | h | h
              · simp only [pairChoice, h, Finset.notMem_empty] at hj
              · simp only [pairChoice, h, Finset.mem_singleton] at hj
                exact (huv_disj j i hj.symm).elim
              · simp only [pairChoice, h, Finset.mem_singleton] at hj
                rw [← hv_inj hj.symm]; exact h
            · intro h; exact ⟨i, by simp [pairChoice, h]⟩
          rw [hchu p₁ hT₁, hchu p₂ hT₂] at hmem_u
          rw [hchv p₁ hT₁, hchv p₂ hT₂] at hmem_v
          apply Fin.ext
          omega
        exact Prod.ext h1 h2
      · intro s hs
        have hvalid := (Finset.mem_filter.mp hs).2
        let f : Fin t → Fin 3 := fun i =>
          if u i ∈ s then 1 else if v i ∈ s then 2 else 0
        let T : Finset V := s ∩ remVerts
        refine ⟨(f, T), Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
        ext w
        simp only [build, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          T, Finset.mem_inter]
        constructor
        · rintro (⟨i, hi⟩ | ⟨hw, _⟩)
          · by_cases hu : u i ∈ s
            · simp only [f, hu, ↓reduceIte, pairChoice, Fin.val_one, Finset.mem_singleton] at hi
              exact hi ▸ hu
            · by_cases hv : v i ∈ s
              · simp only [f, hu, hv, ↓reduceIte, pairChoice, Fin.val_two,
                  Finset.mem_singleton] at hi
                exact hi ▸ hv
              · simp only [f, hu, hv, ↓reduceIte, pairChoice, Fin.val_zero,
                  Finset.notMem_empty] at hi
          · exact hw
        · intro hw
          by_cases hwR : w ∈ remVerts
          · exact Or.inr ⟨hw, hwR⟩
          · left
            have hwP : w ∈ pairVerts := by
              by_contra h
              exact hwR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
            rcases Finset.mem_union.mp hwP with h1 | h2
            · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h1
              exact ⟨i, by simp [f, hw, pairChoice]⟩
            · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h2
              have hnu : u i ∉ s := fun hu => hvalid i ⟨hu, hw⟩
              exact ⟨i, by simp [f, hnu, hw, pairChoice]⟩
    rw [hsum_eq, Finset.sum_product]
    have hsplit :
        ∑ f ∈ (Finset.univ : Finset (Fin t → Fin 3)), ∑ T ∈ remVerts.powerset,
            x ^ (build (f, T)).card =
          (∑ f ∈ (Finset.univ : Finset (Fin t → Fin 3)),
              ∏ i : Fin t, x ^ (pairChoice i (f i)).card) *
            (∑ T ∈ remVerts.powerset, x ^ T.card) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [hbuild_card f T (Finset.mem_powerset.mp hT), pow_add, Finset.prod_pow_eq_pow_sum]
    rw [hsplit]
    have h1 :
        ∑ f ∈ (Finset.univ : Finset (Fin t → Fin 3)),
            ∏ i : Fin t, x ^ (pairChoice i (f i)).card = (1 + 2 * x) ^ t := by
      rw [← Fintype.prod_sum (fun i (c : Fin 3) => x ^ (pairChoice i c).card)]
      have heach : ∀ i : Fin t, ∑ c : Fin 3, x ^ (pairChoice i c).card = 1 + 2 * x := by
        intro i
        rw [Fin.sum_univ_three]
        simp [pairChoice]
        ring
      simp [heach]
    have h2 : ∑ T ∈ remVerts.powerset, x ^ T.card = (1 + x) ^ (N - 2 * t) := by
      have hpow : (x + 1) ^ remVerts.card = ∑ T ∈ remVerts.powerset, x ^ T.card := by
        have := Finset.sum_pow_mul_eq_add_pow x (1 : ℝ) remVerts
        simpa [one_pow, mul_one] using this.symm
      rw [← hpow, hrem_card, add_comm]
    rw [h1, h2]
  have hsub : kSimplices (cliqueComplex G).toPreAbstractSimplicialComplex k ⊆ Valid := by
    intro s hs
    obtain ⟨hcl, _⟩ := mem_kSimplices_iff.mp hs
    obtain ⟨_, hcl'⟩ := mem_cliqueComplex_iff.mp hcl
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ⟨hu, hv⟩ => ?_⟩
    exact (hnonadj i).2 (hcl' hu hv (hnonadj i).1)
  have hupper :
      (simplexCount (cliqueComplex G).toPreAbstractSimplicialComplex k : ℝ) * x ^ r ≤
        (1 + 2 * x) ^ t * (1 + x) ^ (N - 2 * t) := by
    rw [← hgen]
    calc (simplexCount (cliqueComplex G).toPreAbstractSimplicialComplex k : ℝ) * x ^ r
        = ∑ s ∈ kSimplices (cliqueComplex G).toPreAbstractSimplicialComplex k, x ^ s.card := by
          rw [simplexCount_eq_card_kSimplices]
          have hconst : ∀ s ∈ kSimplices (cliqueComplex G).toPreAbstractSimplicialComplex k,
              x ^ s.card = x ^ r := fun s hs => by rw [(mem_kSimplices_iff.mp hs).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ Valid, x ^ s.card :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg (le_of_lt hx_pos) _
  have hlower := one_add_pow_le_succ_mul_choose_mul_pow (N := N) (r := r) (by omega) hk
  have hch_pos : (0 : ℝ) < (Nat.choose N r : ℝ) := by
    exact_mod_cast Nat.choose_pos (le_of_lt hk)
  have h1x_pow_pos : 0 < (1 + x) ^ N := pow_pos h1x_pos N
  have hratio : (1 + 2 * x) / (1 + x) ^ 2 = 1 - ((r : ℝ) / (N : ℝ)) ^ 2 := by
    have hNr : ((N - r : ℕ) : ℝ) = (N : ℝ) - (r : ℝ) := Nat.cast_sub (le_of_lt hk)
    have hNr_ne : (N : ℝ) - (r : ℝ) ≠ 0 := by
      have : (r : ℝ) < (N : ℝ) := by exact_mod_cast hk
      linarith
    have hN_ne : (N : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      exact ne_of_gt this
    have h1x_eq : 1 + x = (N : ℝ) / ((N : ℝ) - (r : ℝ)) := by
      dsimp [x]; rw [hNr, one_add_div hNr_ne]; ring
    have h12x_eq : 1 + 2 * x = ((N : ℝ) + (r : ℝ)) / ((N : ℝ) - (r : ℝ)) := by
      dsimp [x]; rw [hNr, mul_div_assoc', one_add_div hNr_ne]; ring
    rw [h1x_eq, h12x_eq, div_pow, div_pow, div_div_div_eq]
    have hsub_div : (1 : ℝ) - (r : ℝ) ^ 2 / (N : ℝ) ^ 2 =
        ((N : ℝ) ^ 2 - (r : ℝ) ^ 2) / (N : ℝ) ^ 2 := by
      rw [sub_div, div_self (pow_ne_zero 2 hN_ne)]
    rw [hsub_div, div_eq_div_iff (mul_ne_zero hNr_ne (pow_ne_zero 2 hN_ne)) (pow_ne_zero 2 hN_ne)]
    ring
  rw [div_le_iff₀ hch_pos]
  have hmul :
      ((simplexCount (cliqueComplex G).toPreAbstractSimplicialComplex k : ℝ) * x ^ r) *
          (1 + x) ^ N ≤
        ((1 + 2 * x) ^ t * (1 + x) ^ (N - 2 * t)) *
          ((N + 1 : ℝ) * (Nat.choose N r : ℝ) * x ^ r) :=
    mul_le_mul hupper hlower (by positivity) (by positivity)
  have hpow_split : (1 + x) ^ N = (1 + x) ^ (2 * t) * (1 + x) ^ (N - 2 * t) := by
    rw [← pow_add, Nat.add_sub_cancel' h2t_le]
  have hfactor :
      ((1 + 2 * x) ^ t * (1 + x) ^ (N - 2 * t)) *
          ((N + 1 : ℝ) * (Nat.choose N r : ℝ) * x ^ r) =
        ((N + 1 : ℝ) * (1 - ((r : ℝ) / (N : ℝ)) ^ 2) ^ t * (Nat.choose N r : ℝ)) *
          (x ^ r * (1 + x) ^ N) := by
    rw [← hratio, div_pow (1 + 2 * x), ← pow_mul, hpow_split]
    have h2t_ne : ((1 + x) ^ (2 * t)) ≠ 0 := pow_ne_zero _ (ne_of_gt h1x_pos)
    field_simp
  rw [hfactor] at hmul
  have hpos_cancel : 0 < x ^ r * (1 + x) ^ N := mul_pos (pow_pos hx_pos r) h1x_pow_pos
  have hr_cast : (r : ℝ) = (k : ℝ) + 1 := by simp [r]
  have hstep :
      (simplexCount (cliqueComplex G).toPreAbstractSimplicialComplex k : ℝ) *
          (x ^ r * (1 + x) ^ N) ≤
        ((N + 1 : ℝ) * (1 - ((k + 1 : ℝ) / (N : ℝ)) ^ 2) ^ t * (Nat.choose N r : ℝ)) *
          (x ^ r * (1 + x) ^ N) := by
    rw [← hr_cast]
    linarith
  exact le_of_mul_le_mul_right hstep hpos_cancel

/-- **Exponential clique-density decay of `satCliqueGraph φ`** (`## Formalization Notes` for
`main.tex:410-413`): in the `(3, 4)`-SAT regime (`n ≥ 1`, `3s = 4n`, `N = 3n + s`), the clique
density at `k = n - 1` (the `k = Θ(n)` regime) satisfies
`ζ_{n-1}(G(φ)) ≤ (N + 1) · (160 / 169)^n`. -/
theorem satCliqueGraph_cliqueDensity_exp_decay (φ : CNF ℕ) (hn : 1 ≤ φ.numVars)
    (h4 : 3 * φ.length = 4 * φ.numVars) :
    (simplexCount (cliqueComplex (satCliqueGraph φ).induced).toPreAbstractSimplicialComplex
        (φ.numVars - 1) : ℝ) /
        (Nat.choose (3 * φ.numVars + φ.length) φ.numVars : ℝ) ≤
      ((3 * φ.numVars + φ.length : ℕ) + 1 : ℝ) * ((160 : ℝ) / 169) ^ φ.numVars := by
  set n := φ.numVars
  set s := φ.length
  let u : Fin n → {w // w ∈ (satCliqueGraph φ).vertices} :=
    fun i => ⟨3 * i.1, List.mem_range.mpr (by dsimp [n, s]; omega)⟩
  let v : Fin n → {w // w ∈ (satCliqueGraph φ).vertices} :=
    fun i => ⟨3 * i.1 + 1, List.mem_range.mpr (by dsimp [n, s]; omega)⟩
  have hnonadj : ∀ i : Fin n, u i ≠ v i ∧ ¬(satCliqueGraph φ).induced.Adj (u i) (v i) := by
    intro i
    refine ⟨fun h => by have := congrArg Subtype.val h; dsimp [u, v] at this; omega, fun hadj => ?_⟩
    rw [satCliqueGraph_adj_var_var φ (by dsimp [u]; omega) (by dsimp [v]; omega)] at hadj
    dsimp [u, v] at hadj
    omega
  have hu_inj : Function.Injective u := fun i j h =>
    Fin.ext (by have := congrArg Subtype.val h; dsimp [u] at this; omega)
  have hv_inj : Function.Injective v := fun i j h =>
    Fin.ext (by have := congrArg Subtype.val h; dsimp [v] at this; omega)
  have huv_disj : ∀ i j : Fin n, u i ≠ v j := fun i j h => by
    have := congrArg Subtype.val h; dsimp [u, v] at this; omega
  have hcard := card_vertices_satCliqueGraph φ
  have hbound := cliqueDensity_le_of_complMatching (satCliqueGraph φ).induced u v hnonadj
    hu_inj hv_inj huv_disj (k := n - 1) (by rw [hcard]; omega)
  rw [hcard, show n - 1 + 1 = n by omega] at hbound
  have hratio : (1 : ℝ) - ((n : ℝ) / ((3 * n + s : ℕ) : ℝ)) ^ 2 = 160 / 169 := by
    have h4R : (3 : ℝ) * (s : ℝ) = 4 * (n : ℝ) := by exact_mod_cast h4
    have hN : ((3 * n + s : ℕ) : ℝ) = 3 * (n : ℝ) + (s : ℝ) := by push_cast; rfl
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hN_ne : (3 * (n : ℝ) + (s : ℝ)) ≠ 0 := by positivity
    rw [hN]
    field_simp
    nlinarith
  have hn_cast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [Nat.cast_sub hn]; push_cast; ring
  rw [hn_cast, hratio] at hbound
  exact hbound

/-- **Universal homology vanishing for linear-degree clique-dense graphs**
(`## Formalization Notes` for `main.tex:410-413,454-457`): for any `c > 0`, `C : ℕ`, and `d : ℕ`,
there exists `N₀` such that EVERY graph `G` on `N ≥ N₀` vertices and EVERY linear dimension `k`
(`c * N ≤ k + 1 < N`) satisfying the polynomial clique-density condition
`choose N (k + 1) ≤ C · (N + 1)^d · |S_k(Cl(G))|` has `β_k(Cl(G); ℂ) = 0`. -/
theorem bettiNumber_eq_zero_of_linear_cliqueDense {c : ℝ} (hc : 0 < c) (C d : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (G : SimpleGraph (Fin N)) (k : ℕ),
      c * (N : ℝ) ≤ (k + 1 : ℝ) → k + 1 < N →
      (Nat.choose N (k + 1) : ℝ) ≤
        (C : ℝ) * (N + 1 : ℝ) ^ d *
          (simplexCount (cliqueComplex G).toPreAbstractSimplicialComplex k : ℝ) →
      simplicialBettiNumber (cliqueComplex G) ℂ k = 0 := by
  classical
  -- If `c ≥ 1`, the hypothesis `c * N ≤ k + 1 < N` is vacuously impossible for `N ≥ 1`.
  by_cases hc1 : 1 ≤ c
  · refine ⟨1, fun N hN _ k hck hk _ => ?_⟩
    exfalso
    have h1 : (k + 1 : ℝ) < (N : ℝ) := by exact_mod_cast hk
    have h2 : (N : ℝ) ≤ c * (N : ℝ) := by nlinarith
    linarith
  push Not at hc1
  set ρ : ℝ := 1 - c ^ 2
  have hρ_pos : 0 < ρ := by nlinarith
  have hρ_lt : ρ < 1 := by nlinarith
  -- Choose `M` so that `ρ ^ M ≤ 1 / 2`, then use `(N + 1)^{d + 1} * (1/2)^{...} → 0`.
  have hlim : Filter.Tendsto
      (fun N : ℕ => ((C + 1 : ℝ) * ((N : ℝ) + 1) ^ (d + 1)) * (ρ ^ (c / 4)) ^ N)
      Filter.atTop (nhds 0) := by
    have hbase_lt : ρ ^ (c / 4) < 1 := Real.rpow_lt_one (le_of_lt hρ_pos) hρ_lt (by linarith)
    have hbase_nonneg : 0 ≤ ρ ^ (c / 4) := Real.rpow_nonneg (le_of_lt hρ_pos) _
    have ht := tendsto_pow_const_mul_const_pow_of_lt_one (d + 1) hbase_nonneg hbase_lt
    -- Compare `(N + 1)^{d + 1}` with `2^{d + 1} * N^{d + 1}` for `N ≥ 1`.
    refine squeeze_zero_norm' ?_ (by simpa using ht.const_mul ((C + 1 : ℝ) * (2 : ℝ) ^ (d + 1)))
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [Real.norm_of_nonneg (by positivity)]
    have hN1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hpow : ((N : ℝ) + 1) ^ (d + 1) ≤ (2 : ℝ) ^ (d + 1) * (N : ℝ) ^ (d + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hN1 (d + 1)
    have hmul :
        (C + 1 : ℝ) * ((N : ℝ) + 1) ^ (d + 1) ≤
          (C + 1 : ℝ) * (2 : ℝ) ^ (d + 1) * (N : ℝ) ^ (d + 1) := by
      have := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ C + 1 by positivity)
      linarith
    calc ((C + 1 : ℝ) * ((N : ℝ) + 1) ^ (d + 1)) * (ρ ^ (c / 4)) ^ N
        ≤ ((C + 1 : ℝ) * (2 : ℝ) ^ (d + 1) * (N : ℝ) ^ (d + 1)) * (ρ ^ (c / 4)) ^ N :=
          mul_le_mul_of_nonneg_right hmul (pow_nonneg hbase_nonneg N)
      _ = (C + 1 : ℝ) * (2 : ℝ) ^ (d + 1) * ((N : ℝ) ^ (d + 1) * (ρ ^ (c / 4)) ^ N) := by ring
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
  -- Also require `N ≥ 4 / c` so `c * N ≥ 4` (giving `k ≥ 1` and `k / 2 ≥ c * N / 4`).
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 / c)
  refine ⟨max N₁ N₂, fun N hN G k hck hk hdense => ?_⟩
  have hN_ge1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge2 : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hcN_ge4 : 4 ≤ c * (N : ℝ) := by
    have h1 : 4 / c < (N : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hN_ge2)
    have := (div_lt_iff₀ hc).mp h1
    linarith
  have hk1 : 1 ≤ k := by
    have : (4 : ℝ) ≤ (k + 1 : ℝ) := le_trans hcN_ge4 hck
    have : 4 ≤ k + 1 := by exact_mod_cast this
    omega
  -- Choose a maximal matching `M` of non-edges (as 2-element `Finset`s) in `Gᶜ`.
  let isMatching (M : Finset (Finset (Fin N))) : Prop :=
    (∀ e ∈ M, e.card = 2 ∧ ∃ a ∈ e, ∃ b ∈ e, a ≠ b ∧ ¬G.Adj a b) ∧
    (M : Set (Finset (Fin N))).PairwiseDisjoint id
  have hex_max : ∃ M : Finset (Finset (Fin N)),
      isMatching M ∧ ∀ M', isMatching M' → M'.card ≤ M.card := by
    let allM := (Finset.univ : Finset (Finset (Finset (Fin N)))).filter isMatching
    have hne : allM.Nonempty := ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩⟩⟩
    obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image allM Finset.card hne
    exact ⟨M, (Finset.mem_filter.mp hM_mem).2,
      fun M' hM' => hM_max M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'⟩)⟩
  obtain ⟨M, ⟨hM_edges, hM_disj⟩, hM_max⟩ := hex_max
  let W : Finset (Fin N) := M.biUnion id
  have hW_card : W.card = 2 * M.card := by
    rw [Finset.card_biUnion hM_disj]
    have h2 : ∀ e ∈ M, (id e).card = 2 := fun e he => (hM_edges e he).1
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hW_cover : ∀ a ∉ W, ∀ b ∉ W, a ≠ b → G.Adj a b := by
    intro a ha b hb hab
    by_contra hnadj
    let e0 : Finset (Fin N) := {a, b}
    have he0_not : e0 ∉ M := fun h =>
      ha (Finset.mem_biUnion.mpr ⟨e0, h, Finset.mem_insert_self a {b}⟩)
    have hM'_match : isMatching (insert e0 M) := by
      refine ⟨fun e he => ?_, ?_⟩
      · rcases Finset.mem_insert.mp he with rfl | heM
        · exact ⟨Finset.card_pair hab, a, Finset.mem_insert_self a {b},
            b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hab, hnadj⟩
        · exact hM_edges e heM
      · intro e₁ he₁ e₂ he₂ hne
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at he₁ he₂
        rcases he₁ with rfl | h1 <;> rcases he₂ with rfl | h2
        · exact (hne rfl).elim
        · rw [Function.onFun, Finset.disjoint_left]
          intro x hx1 hx2
          simp only [id, e0, Finset.mem_insert, Finset.mem_singleton] at hx1
          rcases hx1 with rfl | rfl
          · exact ha (Finset.mem_biUnion.mpr ⟨e₂, h2, hx2⟩)
          · exact hb (Finset.mem_biUnion.mpr ⟨e₂, h2, hx2⟩)
        · rw [Function.onFun, Finset.disjoint_right]
          intro x hx2 hx1
          simp only [id, e0, Finset.mem_insert, Finset.mem_singleton] at hx2
          rcases hx2 with rfl | rfl
          · exact ha (Finset.mem_biUnion.mpr ⟨e₁, h1, hx1⟩)
          · exact hb (Finset.mem_biUnion.mpr ⟨e₁, h1, hx1⟩)
        · exact hM_disj h1 h2 hne
    have hle := hM_max (insert e0 M) hM'_match
    rw [Finset.card_insert_of_notMem he0_not] at hle
    omega
  -- Show `W.card ≤ k` by contradiction with the complement-matching clique-density bound!
  have hW_le : W.card ≤ k := by
    by_contra hgt
    push Not at hgt
    set t := M.card
    have ht_lb : c / 4 * (N : ℝ) ≤ (t : ℝ) := by
      have h2t : k + 1 ≤ 2 * t := by omega
      have h2tR : (k + 1 : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast h2t
      linarith
    -- Enumerate `M` as `Fin t` and extract endpoints `(u i, v i)`.
    let eFin : Fin t ≃ {e // e ∈ M} := (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
    let u : Fin t → Fin N := fun i => (hM_edges (eFin i).1 (eFin i).2).2.choose
    let v : Fin t → Fin N := fun i => (hM_edges (eFin i).1 (eFin i).2).2.choose_spec.2.choose
    have huv_spec : ∀ i : Fin t,
        u i ∈ (eFin i).1 ∧ v i ∈ (eFin i).1 ∧ u i ≠ v i ∧ ¬G.Adj (u i) (v i) := fun i => by
      have h1 := (hM_edges (eFin i).1 (eFin i).2).2.choose_spec
      have h2 := h1.2.choose_spec
      exact ⟨h1.1, h2.1, h2.2.1, h2.2.2⟩
    have hu_inj : Function.Injective u := by
      intro i j hij
      by_contra hne
      have hdisj := hM_disj (eFin i).2 (eFin j).2 (fun h => hne (eFin.injective (Subtype.ext h)))
      exact Finset.disjoint_left.mp hdisj (huv_spec i).1 (hij ▸ (huv_spec j).1)
    have hv_inj : Function.Injective v := by
      intro i j hij
      by_contra hne
      have hdisj := hM_disj (eFin i).2 (eFin j).2 (fun h => hne (eFin.injective (Subtype.ext h)))
      exact Finset.disjoint_left.mp hdisj (huv_spec i).2.1 (hij ▸ (huv_spec j).2.1)
    have huv_disj : ∀ i j : Fin t, u i ≠ v j := by
      intro i j hij
      by_cases hEq : i = j
      · subst hEq; exact (huv_spec i).2.2.1 hij
      · have hdisj := hM_disj (eFin i).2 (eFin j).2 (fun h => hEq (eFin.injective (Subtype.ext h)))
        exact Finset.disjoint_left.mp hdisj (huv_spec i).1 (hij ▸ (huv_spec j).2.1)
    have hbound := cliqueDensity_le_of_complMatching G u v
      (fun i => ⟨(huv_spec i).2.2.1, (huv_spec i).2.2.2⟩) hu_inj hv_inj huv_disj
      (k := k) (by simpa using hk)
    rw [Fintype.card_fin] at hbound
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hsq : c ^ 2 ≤ ((k + 1 : ℝ) / (N : ℝ)) ^ 2 := by
      have hc_le : c ≤ (k + 1 : ℝ) / (N : ℝ) := (le_div_iff₀ hN_pos).mpr hck
      exact pow_le_pow_left₀ (le_of_lt hc) hc_le 2
    have hρ_ge : (1 - ((k + 1 : ℝ) / (N : ℝ)) ^ 2) ^ t ≤ ρ ^ t := by
      have hnn : 0 ≤ 1 - ((k + 1 : ℝ) / (N : ℝ)) ^ 2 := by
        have hlt1 : (k + 1 : ℝ) / (N : ℝ) ≤ 1 := by
          rw [div_le_one hN_pos]; exact_mod_cast le_of_lt hk
        have h0 : 0 ≤ (k + 1 : ℝ) / (N : ℝ) := by positivity
        nlinarith
      exact pow_le_pow_left₀ hnn (by dsimp [ρ]; linarith) t
    have hρ_exp : ρ ^ t ≤ (ρ ^ (c / 4)) ^ N := by
      rw [← Real.rpow_natCast ρ t, ← Real.rpow_natCast (ρ ^ (c / 4)) N,
        ← Real.rpow_mul (le_of_lt hρ_pos)]
      exact Real.rpow_le_rpow_of_exponent_ge hρ_pos (le_of_lt hρ_lt) ht_lb
    have hch_pos : (0 : ℝ) < (Nat.choose N (k + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (le_of_lt hk)
    have hS_pos :
        (1 : ℝ) ≤ ((C + 1 : ℝ) * ((N : ℝ) + 1) ^ (d + 1)) * (ρ ^ (c / 4)) ^ N := by
      have h1 : (Nat.choose N (k + 1) : ℝ) ≤
          (C + 1 : ℝ) * ((N : ℝ) + 1) ^ d *
            (simplexCount (cliqueComplex G).toPreAbstractSimplicialComplex k : ℝ) := by
        have hnn : 0 ≤ ((N : ℝ) + 1) ^ d *
            (simplexCount (cliqueComplex G).toPreAbstractSimplicialComplex k : ℝ) := by positivity
        nlinarith
      have h2 : (simplexCount (cliqueComplex G).toPreAbstractSimplicialComplex k : ℝ) ≤
          (Nat.choose N (k + 1) : ℝ) * (((N : ℝ) + 1) * (ρ ^ (c / 4)) ^ N) := by
        have hb := (div_le_iff₀ hch_pos).mp hbound
        have h3 : ((N : ℝ) + 1) * (1 - ((k + 1 : ℝ) / (N : ℝ)) ^ 2) ^ t ≤
            ((N : ℝ) + 1) * (ρ ^ (c / 4)) ^ N :=
          mul_le_mul_of_nonneg_left (hρ_ge.trans hρ_exp) (by positivity)
        calc (simplexCount (cliqueComplex G).toPreAbstractSimplicialComplex k : ℝ)
            ≤ ((N : ℝ) + 1) * (1 - ((k + 1 : ℝ) / (N : ℝ)) ^ 2) ^ t *
                (Nat.choose N (k + 1) : ℝ) := hb
          _ ≤ ((N : ℝ) + 1) * (ρ ^ (c / 4)) ^ N * (Nat.choose N (k + 1) : ℝ) :=
              mul_le_mul_of_nonneg_right h3 (le_of_lt hch_pos)
          _ = (Nat.choose N (k + 1) : ℝ) * (((N : ℝ) + 1) * (ρ ^ (c / 4)) ^ N) := by ring
      have h3 : (Nat.choose N (k + 1) : ℝ) ≤
          (Nat.choose N (k + 1) : ℝ) *
            (((C + 1 : ℝ) * ((N : ℝ) + 1) ^ (d + 1)) * (ρ ^ (c / 4)) ^ N) := by
        calc (Nat.choose N (k + 1) : ℝ)
            ≤ (C + 1 : ℝ) * ((N : ℝ) + 1) ^ d *
                (simplexCount (cliqueComplex G).toPreAbstractSimplicialComplex k : ℝ) := h1
          _ ≤ (C + 1 : ℝ) * ((N : ℝ) + 1) ^ d *
                ((Nat.choose N (k + 1) : ℝ) * (((N : ℝ) + 1) * (ρ ^ (c / 4)) ^ N)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (Nat.choose N (k + 1) : ℝ) *
                (((C + 1 : ℝ) * ((N : ℝ) + 1) ^ (d + 1)) * (ρ ^ (c / 4)) ^ N) := by
              rw [pow_succ]; ring
      nlinarith
    have hlt1 := hN₁ N hN_ge1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt1
    linarith
  exact simplicialBettiNumber_cliqueComplex_eq_zero_of_vertexCover G W hW_cover ℂ hk1 hW_le

end Papers.arxiv_2209_14286
