module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renzo Gómez, Juan Gutiérrez, "Path
   eccentricity of graphs", arXiv:2202.02599 (v1), https://arxiv.org/abs/2202.02599. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.Basic
public import Papers.arxiv_2202_02599.KConnected
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tightness Constructions for Path Eccentricity in $k$-Connected Graphs

Tightness families and $k$-matching constructions for path eccentricity $\mathrm{pe}(G)$ in
$k$-vertex-connected graphs from Section 3 of Gómez and Gutiérrez, *Path eccentricity of graphs*
(`arXiv:2202.02599v1`), formalized under standard Lean axioms.

## Main declarations

- **$K_{k, k+2}$ ($\ell = 1$)**: `isVertexConnected_completeBipartite_k_kAddTwo`,
  `natCard_completeBipartite_k_kAddTwo`, `pathEccent_completeBipartite_k_kAddTwo`,
  `pathEccent_completeBipartite_k_kAddTwo_eq_div`,
  `pathEccent_completeBipartite_k_kAddTwo_eq_bound`,
  `exists_kConnected_tight_one`.
- **Subdivided $K_{2,4}$ ($k = 2$, $\ell \ge 1$)**: `subdividedK24`, `subdividedK24OneIso`,
  `natCard_subdividedK24`, `isVertexConnected_subdividedK24`, `pathEccent_subdividedK24`,
  `cor_twoConnected_tight_for_all_ell`.
- **$k$-matching $G_1 \overset{k}{\equiv} G_2$**: `kMatching`, `isVertexConnected_kMatching`,
  `isVertexConnected_kMatching_top_left`.
- **Matching chain $P^k_\ell$ and glued graph $H^k_\ell$**: `matchingChainGraph`,
  `natCard_matchingChainGraph`, `matchingChainGraphSuccIso`, `isVertexConnected_matchingChainGraph`,
  `eccent_matchingChainGraph_tail`, `diam_matchingChainGraph`, `gluedMatchingGraph`,
  `natCard_gluedMatchingGraph_raw`, `natCard_gluedMatchingGraph`, `gluedMatchingBranchEmb`,
  `isVertexConnected_gluedMatchingGraph`, `pathEccent_gluedMatchingGraph`,
  `pathEccent_gluedMatchingGraph_eq_diam`.
- **Tightness regimes of $H^k_\ell$**: `gluedMatchingGraph_tight_iff`,
  `gluedMatchingGraph_div_eq_iff`, `gluedMatchingGraph_final_ineq_k_eq_three`,
  `gluedMatchingGraph_final_ineq_k_eq_four`, `gluedMatchingGraph_final_ineq_five_le_k`,
  `gluedMatchingGraph_tight_cases_iff`, `exists_kConnected_tight_cases`.

## Source correspondence

- `kcon.tex` lines 157–205: `pathEccent_completeBipartite_k_kAddTwo`, `subdividedK24`,
  `cor_twoConnected_tight_for_all_ell`, `kMatching`, `isVertexConnected_kMatching`.
- `kcon.tex` lines 214–280: `matchingChainGraph`,
  `gluedMatchingGraph`, `pathEccent_gluedMatchingGraph`, `gluedMatchingGraph_tight_iff`,
  `gluedMatchingGraph_tight_cases_iff`, `exists_kConnected_tight_cases`.

## Formalization Notes

None in the material formalized in this module.
-/

public section

namespace Papers.arxiv_2202_02599

open SimpleGraph

private theorem pot_le_add_length {V : Type*} {G : SimpleGraph V} {f : V → ℕ}
    (hstep : ∀ ⦃u v : V⦄, G.Adj u v → f u ≤ f v + 1) {x y : V} (W : G.Walk x y) :
    f x ≤ f y + W.length := by
  induction W with
  | nil => simp
  | cons huv _ ih => have := hstep huv; simp only [Walk.length_cons]; omega

private def connectedComponentEquivOfSection {W ι : Type*} {H : SimpleGraph W}
    (idx : W → ι) (rep : ι → W) (hrep : ∀ a, idx (rep a) = a)
    (hadj : ∀ ⦃x y : W⦄, H.Adj x y → idx x = idx y)
    (hreach : ∀ w : W, H.Reachable (rep (idx w)) w) : H.ConnectedComponent ≃ ι where
  toFun := ConnectedComponent.lift idx fun _ _ p hp ↦ by
    induction p with
    | nil => rfl
    | cons hxy _ ih => exact (hadj hxy).trans (ih hp.of_cons)
  invFun a := SimpleGraph.connectedComponentMk H (rep a)
  left_inv := ConnectedComponent.ind fun w ↦ ConnectedComponent.eq.mpr (hreach w)
  right_inv a := hrep a

/-! ### 1. Complete Bipartite Tightness $K_{k, k+2}$ for $\ell = 1$ -/

section CompleteBipartiteTightness

/-- For every `k ≥ 1`, the complete bipartite graph $K_{k, k+2}$ is $k$-vertex-connected. -/
theorem isVertexConnected_completeBipartite_k_kAddTwo {k : ℕ} (hk : 1 ≤ k) :
    (completeBipartiteGraph (Fin k) (Fin (k + 2))).IsVertexConnected k :=
  isVertexConnected_completeBipartiteGraph hk le_rfl (Nat.le_add_right k 2)

/-- The complete bipartite graph $K_{k, k+2}$ has $2k + 2$ vertices. -/
theorem natCard_completeBipartite_k_kAddTwo (k : ℕ) :
    Nat.card (Fin k ⊕ Fin (k + 2)) = 2 * k + 2 := by
  rw [Nat.card_sum, Nat.card_fin, Nat.card_fin]; omega

/-- For every `k ≥ 1`, the complete bipartite graph $K_{k, k+2}$ has path eccentricity $1$. -/
theorem pathEccent_completeBipartite_k_kAddTwo {k : ℕ} (hk : 1 ≤ k) :
    pathEccent (completeBipartiteGraph (Fin k) (Fin (k + 2))) = 1 := by
  let G := completeBipartiteGraph (Fin k) (Fin (k + 2))
  have hconn : G.Connected :=
    (isVertexConnected_completeBipartite_k_kAddTwo hk).connected (by positivity)
  have : Nonempty (Fin k ⊕ Fin (k + 2)) := hconn.nonempty
  apply le_antisymm
  · rw [pathEccent_le_iff]
    let u₀ : Fin k := ⟨0, hk⟩
    let v₀ : Fin (k + 2) := ⟨0, by omega⟩
    have hadj : G.Adj (Sum.inl u₀) (Sum.inr v₀) := Or.inl ⟨rfl, rfl⟩
    have hpath : hadj.toWalk.IsPath :=
      (Walk.cons_isPath_iff hadj Walk.nil).mpr ⟨Walk.IsPath.nil, by simp⟩
    refine ⟨Sum.inl u₀, Sum.inr v₀, hadj.toWalk, hpath, walkEccent_le_iff_exists_mem.mpr ?_⟩
    rintro (i | j)
    · have he : G.Adj (Sum.inl i) (Sum.inr v₀) := Or.inl ⟨rfl, rfl⟩
      exact ⟨Sum.inr v₀, by simp, G.dist_le he.toWalk⟩
    · have he : G.Adj (Sum.inr j) (Sum.inl u₀) := Or.inr ⟨rfl, rfl⟩
      exact ⟨Sum.inl u₀, by simp, G.dist_le he.toWalk⟩
  · rcases Nat.eq_zero_or_pos (pathEccent G) with h0 | hpos
    · exfalso; obtain ⟨_, _, P, hHam⟩ := (pathEccent_eq_zero_iff hconn).mp h0
      have hcov : (Set.range (Sum.inl : Fin k → Fin k ⊕ Fin (k + 2))) ∪
          Set.range Sum.inr = Set.univ := by ext (_ | _) <;> simp
      have hbal : (Set.range (Sum.inl : Fin k → Fin k ⊕ Fin (k + 2))).ncard + 2 ≤
          (Set.range (Sum.inr : Fin (k + 2) → Fin k ⊕ Fin (k + 2))).ncard := by
        rw [Set.ncard_range_of_injective Sum.inl_injective,
          Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin, Nat.card_fin]
      exact (IsBipartiteWith.completeBipartiteGraph (Fin k)
        (Fin (k + 2))).not_isHamiltonian_walk_of_add_two_le_ncard hcov hbal P hHam
    · exact hpos

/-- Natural-number floor-division tightness for $K_{k, k+2}$ (`k ≥ 1`). -/
theorem pathEccent_completeBipartite_k_kAddTwo_eq_div {k : ℕ} (hk : 1 ≤ k) :
    pathEccent (completeBipartiteGraph (Fin k) (Fin (k + 2))) =
      (Nat.card (Fin k ⊕ Fin (k + 2)) + k) / (3 * k + 2) := by
  rw [pathEccent_completeBipartite_k_kAddTwo hk, natCard_completeBipartite_k_kAddTwo]
  have heq : 2 * k + 2 + k = 3 * k + 2 := by omega
  rw [heq, Nat.div_self (by positivity)]

/-- Real-valued exact tightness $\mathrm{pe}(K_{k, k+2}) = 1 = \frac{n + k}{3k + 2}$ (`k ≥ 1`). -/
theorem pathEccent_completeBipartite_k_kAddTwo_eq_bound {k : ℕ} (hk : 1 ≤ k) :
    (pathEccent (completeBipartiteGraph (Fin k) (Fin (k + 2))) : ℝ) =
      (Nat.card (Fin k ⊕ Fin (k + 2)) + k : ℝ) / (3 * k + 2) := by
  rw [pathEccent_completeBipartite_k_kAddTwo hk, natCard_completeBipartite_k_kAddTwo]
  have hden : (3 * (k : ℝ) + 2) ≠ 0 := by positivity
  push_cast; field_simp [hden]; ring

/-- For `k ≥ 2`, some finite $k$-connected graph attains $\mathrm{pe}(G) = 1 = \frac{n+k}{3k+2}$. -/
theorem exists_kConnected_tight_one {k : ℕ} (hk2 : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.IsVertexConnected k ∧ pathEccent G = 1 ∧
        (pathEccent G : ℝ) = (Nat.card V + k : ℝ) / (3 * k + 2) :=
  have hk1 : 1 ≤ k := by omega
  ⟨Fin k ⊕ Fin (k + 2), inferInstance, completeBipartiteGraph (Fin k) (Fin (k + 2)),
    isVertexConnected_completeBipartite_k_kAddTwo hk1,
    pathEccent_completeBipartite_k_kAddTwo hk1,
    pathEccent_completeBipartite_k_kAddTwo_eq_bound hk1⟩

end CompleteBipartiteTightness

/-! ### 2. Subdivided $K_{2, 4}$ Tightness Family for $k = 2$ and All $\ell \ge 1$ -/

section SubdividedK24

/-- The graph obtained from $K_{2, 4}$ by subdividing each of its eight edges $\ell - 1$ times:
`Sum.inl 0`, `Sum.inl 1` are $\{v_1, v_2\}$ and `Sum.inr (a, ℓ - 1)` is midpoint $u_a$. -/
@[expose] def subdividedK24 (ℓ : ℕ) : SimpleGraph (Fin 2 ⊕ (Fin 4 × Fin (2 * ℓ - 1))) where
  Adj x y :=
    match x, y with
    | Sum.inl i, Sum.inr (_, j) => (i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val + 1 = 2 * ℓ - 1)
    | Sum.inr (_, j), Sum.inl i => (i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val + 1 = 2 * ℓ - 1)
    | Sum.inr (a₁, j₁), Sum.inr (a₂, j₂) =>
        a₁ = a₂ ∧ (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val)
    | Sum.inl _, Sum.inl _ => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> first | exact h | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with _ | ⟨_, _⟩
    · exact h
    · omega⟩

/-- Definitional expansion of adjacency in `subdividedK24 ℓ`. -/
theorem subdividedK24_def (ℓ : ℕ) (x y : Fin 2 ⊕ (Fin 4 × Fin (2 * ℓ - 1))) :
    (subdividedK24 ℓ).Adj x y =
      match x, y with
      | Sum.inl i, Sum.inr (_, j) => (i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val + 1 = 2 * ℓ - 1)
      | Sum.inr (_, j), Sum.inl i => (i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val + 1 = 2 * ℓ - 1)
      | Sum.inr (a₁, j₁), Sum.inr (a₂, j₂) =>
          a₁ = a₂ ∧ (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val)
      | Sum.inl _, Sum.inl _ => False := rfl

@[simp, grind =] theorem subdividedK24_adj_inl_inr {ℓ : ℕ} (i : Fin 2) (a : Fin 4)
    (j : Fin (2 * ℓ - 1)) : (subdividedK24 ℓ).Adj (Sum.inl i) (Sum.inr (a, j)) ↔
      (i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val + 1 = 2 * ℓ - 1) := Iff.rfl
@[simp, grind =] theorem subdividedK24_adj_inr_inl {ℓ : ℕ} (a : Fin 4) (j : Fin (2 * ℓ - 1))
    (i : Fin 2) : (subdividedK24 ℓ).Adj (Sum.inr (a, j)) (Sum.inl i) ↔
      (i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val + 1 = 2 * ℓ - 1) := Iff.rfl
@[simp, grind =] theorem subdividedK24_adj_inr_inr {ℓ : ℕ} (a₁ a₂ : Fin 4)
    (j₁ j₂ : Fin (2 * ℓ - 1)) : (subdividedK24 ℓ).Adj (Sum.inr (a₁, j₁)) (Sum.inr (a₂, j₂)) ↔
      a₁ = a₂ ∧ (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val) := Iff.rfl
@[simp] theorem subdividedK24_adj_inl_inl (ℓ : ℕ) (i₁ i₂ : Fin 2) :
    ¬ (subdividedK24 ℓ).Adj (Sum.inl i₁) (Sum.inl i₂) := id

private def subdividedK24OneEquiv :
    (Fin 2 ⊕ (Fin 4 × Fin (2 * 1 - 1))) ≃ (Fin 2 ⊕ Fin 4) where
  toFun | Sum.inl i => Sum.inl i | Sum.inr (a, _) => Sum.inr a
  invFun | Sum.inl i => Sum.inl i | Sum.inr a => Sum.inr (a, ⟨0, by decide⟩)
  left_inv x := by
    rcases x with _ | ⟨a, _⟩
    · rfl
    · exact congrArg (fun t ↦ Sum.inr (a, t)) (Fin.ext (by omega))
  right_inv y := by rcases y with _ | _ <;> rfl

/-- At `ℓ = 1` (zero subdivisions), `subdividedK24 1` is canonically isomorphic to $K_{2, 4}$. -/
def subdividedK24OneIso : subdividedK24 1 ≃g completeBipartiteGraph (Fin 2) (Fin 4) :=
  { subdividedK24OneEquiv with
    map_rel_iff' := by
      rintro (i₁ | ⟨a₁, j₁⟩) (i₂ | ⟨a₂, j₂⟩)
      · rw [iff_false_right (subdividedK24_adj_inl_inl 1 i₁ i₂)]; simp [subdividedK24OneEquiv]
      · rw [subdividedK24_adj_inl_inr]; fin_cases i₁ <;> simp [subdividedK24OneEquiv]
      · rw [subdividedK24_adj_inr_inl]; fin_cases i₂ <;> simp [subdividedK24OneEquiv]
      · rw [subdividedK24_adj_inr_inr]; simp [subdividedK24OneEquiv] }

/-- For every `ℓ ≥ 1`, `subdividedK24 ℓ` has $8\ell - 2$ vertices. -/
theorem natCard_subdividedK24 {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Nat.card (Fin 2 ⊕ (Fin 4 × Fin (2 * ℓ - 1))) = 8 * ℓ - 2 := by
  rw [Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.card_fin]; omega

private theorem reachable_subdividedK24_seg {ℓ : ℕ}
    {s : Set (Fin 2 ⊕ (Fin 4 × Fin (2 * ℓ - 1)))} (a : Fin 4) {m₁ m₂ : ℕ}
    (hle : m₁ ≤ m₂) (hm₂ : m₂ < 2 * ℓ - 1)
    (hs : ∀ k (hk : k < 2 * ℓ - 1), m₁ ≤ k → k ≤ m₂ → Sum.inr (a, ⟨k, hk⟩) ∉ s) :
    ((subdividedK24 ℓ).induce sᶜ).Reachable
      ⟨Sum.inr (a, ⟨m₁, by omega⟩), hs m₁ (by omega) le_rfl hle⟩
      ⟨Sum.inr (a, ⟨m₂, hm₂⟩), hs m₂ hm₂ hle le_rfl⟩ := by
  induction m₂ with
  | zero => have hm₁ : m₁ = 0 := by omega
            subst hm₁; exact Reachable.rfl
  | succ m₂ ih =>
    by_cases h : m₁ ≤ m₂
    · have hm₂' : m₂ < 2 * ℓ - 1 := Nat.lt_of_succ_lt hm₂
      have hstep : ((subdividedK24 ℓ).induce sᶜ).Adj
          ⟨Sum.inr (a, ⟨m₂, hm₂'⟩), hs m₂ hm₂' h (Nat.le_succ m₂)⟩
          ⟨Sum.inr (a, ⟨m₂ + 1, hm₂⟩), hs (m₂ + 1) hm₂ hle le_rfl⟩ := by simp
      exact (ih h hm₂' (fun k hk h1 h2 ↦ hs k hk h1 (h2.trans (Nat.le_succ m₂)))).trans
        hstep.reachable
    · have heq : m₁ = m₂ + 1 := by omega
      subst heq; exact Reachable.rfl

/-- For every `ℓ ≥ 1`, `subdividedK24 ℓ` is $2$-vertex-connected. -/
theorem isVertexConnected_subdividedK24 {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (subdividedK24 ℓ).IsVertexConnected 2 := by
  rw [isVertexConnected_iff]
  refine ⟨?_, fun {s} hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_natCard, natCard_subdividedK24 hℓ]
    exact_mod_cast (by omega : 3 ≤ 8 * ℓ - 2)
  · have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp (ENat.lt_two_iff.mp hs)
    have ⟨a₀, ha₀⟩ : ∃ a : Fin 4, ∀ j : Fin (2 * ℓ - 1), Sum.inr (a, j) ∉ s := by
      by_cases h0 : ∃ j, Sum.inr ((0 : Fin 4), j) ∈ s
      · obtain ⟨j₀, hj₀⟩ := h0
        exact ⟨1, fun j hj ↦ by have := hsub hj₀ hj; simp at this⟩
      · push Not at h0; exact ⟨0, h0⟩
    let hub : ↑sᶜ := ⟨Sum.inr (a₀, ⟨0, by omega⟩), ha₀ _⟩
    let end₀ : ↑sᶜ := ⟨Sum.inr (a₀, ⟨2 * ℓ - 2, by omega⟩), ha₀ _⟩
    have hhub_end : ((subdividedK24 ℓ).induce sᶜ).Reachable hub end₀ :=
      reachable_subdividedK24_seg a₀ (Nat.zero_le _) (by omega) (fun k hk _ _ ↦ ha₀ ⟨k, hk⟩)
    have hhub_inl0 : ∀ h0 : (Sum.inl 0 : Fin 2 ⊕ _) ∉ s,
        ((subdividedK24 ℓ).induce sᶜ).Reachable hub ⟨Sum.inl 0, h0⟩ := fun h0 ↦
      (induce_adj.mpr (by simp [hub]) : _).reachable
    have hhub_inl1 : ∀ h1 : (Sum.inl 1 : Fin 2 ⊕ _) ∉ s,
        ((subdividedK24 ℓ).induce sᶜ).Reachable hub ⟨Sum.inl 1, h1⟩ := fun h1 ↦
      hhub_end.trans (induce_adj.mpr (by simp [end₀]; omega) : _).reachable
    suffices hreach : ∀ w : ↑sᶜ, ((subdividedK24 ℓ).induce sᶜ).Reachable hub w from
      fun x y ↦ (hreach x).symm.trans (hreach y)
    rintro ⟨i | ⟨a, ⟨m, hm⟩⟩, hw⟩
    · fin_cases i
      · exact hhub_inl0 hw
      · exact hhub_inl1 hw
    · by_cases hleft : (Sum.inl 0 : Fin 2 ⊕ _) ∉ s ∧
          ∀ k (hk : k < 2 * ℓ - 1), k ≤ m → Sum.inr (a, ⟨k, hk⟩) ∉ s
      · have hadj : ((subdividedK24 ℓ).induce sᶜ).Adj ⟨Sum.inl 0, hleft.1⟩
            ⟨Sum.inr (a, ⟨0, by omega⟩), hleft.2 0 (by omega) (Nat.zero_le m)⟩ := by simp
        exact (hhub_inl0 hleft.1).trans (hadj.reachable.trans
          (reachable_subdividedK24_seg a (Nat.zero_le m) hm (fun k hk _ hkm ↦ hleft.2 k hk hkm)))
      · have ⟨z, hzs, hzleft⟩ : ∃ z ∈ s, z = Sum.inl 0 ∨
            ∃ (k₀ : ℕ) (hk₀ : k₀ < 2 * ℓ - 1), k₀ < m ∧ z = Sum.inr (a, ⟨k₀, hk₀⟩) := by
          by_cases h0 : (Sum.inl 0 : Fin 2 ⊕ _) ∈ s
          · exact ⟨Sum.inl 0, h0, Or.inl rfl⟩
          · have hnot : ¬ ∀ k (hk : k < 2 * ℓ - 1), k ≤ m → Sum.inr (a, ⟨k, hk⟩) ∉ s :=
              fun hall ↦ hleft ⟨h0, hall⟩
            push Not at hnot; obtain ⟨k₀, hk₀, hk₀m, hmem⟩ := hnot
            exact ⟨Sum.inr (a, ⟨k₀, hk₀⟩), hmem, Or.inr ⟨k₀, hk₀,
              Nat.lt_of_le_of_ne hk₀m (fun heq ↦ by subst heq; exact hw hmem), rfl⟩⟩
        have h1 : (Sum.inl 1 : Fin 2 ⊕ _) ∉ s := fun h1s ↦ by
          have heq := hsub hzs h1s; rcases hzleft with rfl | ⟨_, _, _, rfl⟩ <;> simp at heq
        have hseg : ∀ k (hk : k < 2 * ℓ - 1), m ≤ k → Sum.inr (a, ⟨k, hk⟩) ∉ s := by
          intro k hk _ hks; have heq := hsub hzs hks
          rcases hzleft with rfl | ⟨_, _, _, rfl⟩
          · simp at heq
          · simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at heq; omega
        have hadj : ((subdividedK24 ℓ).induce sᶜ).Adj ⟨Sum.inl 1, h1⟩
            ⟨Sum.inr (a, ⟨2 * ℓ - 2, by omega⟩), hseg _ (by omega) (by omega)⟩ := by simp; omega
        exact (hhub_inl1 h1).trans (hadj.reachable.trans
          (reachable_subdividedK24_seg a (by omega : m ≤ 2 * ℓ - 2) (by omega)
            (fun k hk hmk _ ↦ hseg k hk hmk)).symm)

/-- For every `ℓ ≥ 1`, `subdividedK24 ℓ` is connected. -/
theorem connected_subdividedK24 {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : (subdividedK24 ℓ).Connected :=
  (isVertexConnected_subdividedK24 hℓ).connected (by decide)

private def k24Pot (ℓ : ℕ) : Fin 2 ⊕ (Fin 4 × Fin (2 * ℓ - 1)) → ℕ
  | Sum.inl _ => 0 | Sum.inr (_, j) => min (j.val + 1) (2 * ℓ - 1 - j.val)

private theorem k24Pot_step {ℓ : ℕ} ⦃u v : Fin 2 ⊕ (Fin 4 × Fin (2 * ℓ - 1))⦄
    (huv : (subdividedK24 ℓ).Adj u v) : k24Pot ℓ u ≤ k24Pot ℓ v + 1 := by
  rcases u with i₁ | ⟨a₁, j₁⟩ <;> rcases v with i₂ | ⟨a₂, j₂⟩
  · exact ((subdividedK24_adj_inl_inl ℓ i₁ i₂) huv).elim
  · simp [k24Pot]
  · simp only [subdividedK24_adj_inr_inl] at huv; simp only [k24Pot]; omega
  · simp only [subdividedK24_adj_inr_inr] at huv; simp only [k24Pot]; omega

private def k24Branch {ℓ : ℕ} :
    ↑((Set.range (Sum.inl : Fin 2 → Fin 2 ⊕ (Fin 4 × Fin (2 * ℓ - 1))))ᶜ) → Fin 4
  | ⟨Sum.inl i, hx⟩ => (hx ⟨i, rfl⟩).elim | ⟨Sum.inr (a, _), _⟩ => a

/-- For every `ℓ ≥ 1`, `subdividedK24 ℓ` has exact path eccentricity `ℓ`. -/
theorem pathEccent_subdividedK24 {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    pathEccent (subdividedK24 ℓ) = ℓ := by
  apply le_antisymm
  · have hbound :=
      thm_kConnected_pathEccent_bound_nat (isVertexConnected_subdividedK24 hℓ) (by decide)
    rw [natCard_subdividedK24 hℓ] at hbound
    change 8 * pathEccent (subdividedK24 ℓ) ≤ 8 * ℓ - 2 + 2 at hbound; omega
  · let S : Set (Fin 2 ⊕ (Fin 4 × Fin (2 * ℓ - 1))) := Set.range Sum.inl
    have hS_nonempty : S.Nonempty := ⟨Sum.inl 0, 0, rfl⟩
    let rep : Fin 4 → ↑Sᶜ := fun a ↦ ⟨Sum.inr (a, ⟨0, by omega⟩), by simp [S]⟩
    let hequiv : ((subdividedK24 ℓ).induce Sᶜ).ConnectedComponent ≃ Fin 4 :=
      connectedComponentEquivOfSection k24Branch rep (fun _ ↦ rfl)
        (fun ⟨u, hu⟩ ⟨v, hv⟩ hxy ↦ by
          rcases u with i₁ | ⟨a₁, j₁⟩
          · exact (hu ⟨i₁, rfl⟩).elim
          · rcases v with i₂ | ⟨a₂, j₂⟩
            · exact (hv ⟨i₂, rfl⟩).elim
            · exact ((subdividedK24_adj_inr_inr a₁ a₂ j₁ j₂).mp hxy).1)
        (fun ⟨u, hu⟩ ↦ by
          rcases u with i | ⟨a, ⟨m, hm⟩⟩
          · exact (hu ⟨i, rfl⟩).elim
          · exact reachable_subdividedK24_seg a (Nat.zero_le m) hm (fun _ _ _ _ ↦ by simp [S]))
    have hcard_S : S.ncard = 2 := by
      rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
    have hcard_comp : Nat.card ((subdividedK24 ℓ).induce Sᶜ).ConnectedComponent = 4 := by
      simpa using Nat.card_congr hequiv
    refine le_pathEccent_of_forall_compEccent (S := S) (connected_subdividedK24 hℓ)
      (by omega) fun C ↦ ?_
    rw [le_compEccent_iff]
    let mid : ↑Sᶜ := ⟨Sum.inr (hequiv C, ⟨ℓ - 1, by omega⟩), by simp [S]⟩
    have hmid_mem : mid ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr <|
      (ConnectedComponent.eq.mpr (reachable_subdividedK24_seg (hequiv C)
        (Nat.zero_le (ℓ - 1)) (by omega) (fun _ _ _ _ ↦ by simp [S])).symm).trans
        (hequiv.symm_apply_apply C)
    refine ⟨mid, hmid_mem, (le_distToSet_iff hS_nonempty).mpr fun v hv ↦ ?_⟩
    rcases hv with ⟨i, rfl⟩
    obtain ⟨W, hWlen⟩ := (connected_subdividedK24 hℓ).exists_walk_length_eq_dist mid.1 (Sum.inl i)
    have hpot := pot_le_add_length k24Pot_step W
    simp only [k24Pot, mid] at hpot; omega

/-- For every `ℓ ≥ 1`, `subdividedK24 ℓ` attains $\mathrm{pe}(G) = \frac{n + 2}{8}$. -/
theorem pathEccent_subdividedK24_eq_bound {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (pathEccent (subdividedK24 ℓ) : ℝ) =
      (Nat.card (Fin 2 ⊕ (Fin 4 × Fin (2 * ℓ - 1))) + 2 : ℝ) / 8 := by
  rw [pathEccent_subdividedK24 hℓ, natCard_subdividedK24 hℓ, Nat.cast_sub (by omega : 2 ≤ 8 * ℓ)]
  push_cast; ring

/-- For every `ℓ ≥ 1`, some finite $2$-connected graph attains $\mathrm{pe}(G) = \ell = (n+2)/8$. -/
theorem cor_twoConnected_tight_for_all_ell :
    ∀ ℓ ≥ 1, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.IsVertexConnected 2 ∧ pathEccent G = ℓ ∧ (ℓ : ℝ) = (Nat.card V + 2 : ℝ) / 8 := by
  intro ℓ hℓ
  have heq := pathEccent_subdividedK24_eq_bound hℓ; rw [pathEccent_subdividedK24 hℓ] at heq
  exact ⟨Fin 2 ⊕ (Fin 4 × Fin (2 * ℓ - 1)), inferInstance, subdividedK24 ℓ,
    isVertexConnected_subdividedK24 hℓ, pathEccent_subdividedK24 hℓ, heq⟩

end SubdividedK24

/-! ### 3. The $k$-Matching Operation $G_1 \overset{k}{\equiv} G_2$ -/

section KMatching

/-- A **$k$-matching** $G_1 \overset{k}{\equiv} G_2$ along embeddings `u : Fin k ↪ V₁` and
`v : Fin k ↪ V₂`. -/
@[expose] def kMatching {V₁ V₂ : Type*} {k : ℕ} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u : Fin k ↪ V₁) (v : Fin k ↪ V₂) : SimpleGraph (V₁ ⊕ V₂) where
  Adj x y :=
    match x, y with
    | Sum.inl x₁, Sum.inl y₁ => G₁.Adj x₁ y₁
    | Sum.inr x₂, Sum.inr y₂ => G₂.Adj x₂ y₂
    | Sum.inl x₁, Sum.inr y₂ => ∃ i : Fin k, u i = x₁ ∧ v i = y₂
    | Sum.inr x₂, Sum.inl y₁ => ∃ i : Fin k, u i = y₁ ∧ v i = x₂
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun | Sum.inl _, h => G₁.loopless.irrefl _ h
                   | Sum.inr _, h => G₂.loopless.irrefl _ h⟩

/-- Definitional expansion of adjacency in `kMatching G₁ G₂ u v`. -/
theorem kMatching_def {V₁ V₂ : Type*} {k : ℕ} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u : Fin k ↪ V₁) (v : Fin k ↪ V₂) (x y : V₁ ⊕ V₂) :
    (kMatching G₁ G₂ u v).Adj x y =
      match x, y with
      | Sum.inl x₁, Sum.inl y₁ => G₁.Adj x₁ y₁
      | Sum.inr x₂, Sum.inr y₂ => G₂.Adj x₂ y₂
      | Sum.inl x₁, Sum.inr y₂ => ∃ i : Fin k, u i = x₁ ∧ v i = y₂
      | Sum.inr x₂, Sum.inl y₁ => ∃ i : Fin k, u i = y₁ ∧ v i = x₂ := rfl

@[simp, grind =] theorem kMatching_adj_inl_inl {V₁ V₂ : Type*} {k : ℕ} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {u : Fin k ↪ V₁} {v : Fin k ↪ V₂} (x₁ y₁ : V₁) :
    (kMatching G₁ G₂ u v).Adj (Sum.inl x₁) (Sum.inl y₁) ↔ G₁.Adj x₁ y₁ := Iff.rfl
@[simp, grind =] theorem kMatching_adj_inr_inr {V₁ V₂ : Type*} {k : ℕ} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {u : Fin k ↪ V₁} {v : Fin k ↪ V₂} (x₂ y₂ : V₂) :
    (kMatching G₁ G₂ u v).Adj (Sum.inr x₂) (Sum.inr y₂) ↔ G₂.Adj x₂ y₂ := Iff.rfl
@[simp, grind =] theorem kMatching_adj_inl_inr {V₁ V₂ : Type*} {k : ℕ} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {u : Fin k ↪ V₁} {v : Fin k ↪ V₂} (x₁ : V₁) (y₂ : V₂) :
    (kMatching G₁ G₂ u v).Adj (Sum.inl x₁) (Sum.inr y₂) ↔ ∃ i : Fin k, u i = x₁ ∧ v i = y₂ :=
  Iff.rfl
@[simp, grind =] theorem kMatching_adj_inr_inl {V₁ V₂ : Type*} {k : ℕ} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {u : Fin k ↪ V₁} {v : Fin k ↪ V₂} (x₂ : V₂) (y₁ : V₁) :
    (kMatching G₁ G₂ u v).Adj (Sum.inr x₂) (Sum.inl y₁) ↔ ∃ i : Fin k, u i = y₁ ∧ v i = x₂ :=
  Iff.rfl

/-- Each matching pair `(Sum.inl (u i), Sum.inr (v i))` is adjacent in `kMatching G₁ G₂ u v`. -/
theorem kMatching_adj_matching {V₁ V₂ : Type*} {k : ℕ} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u : Fin k ↪ V₁) (v : Fin k ↪ V₂) (i : Fin k) :
    (kMatching G₁ G₂ u v).Adj (Sum.inl (u i)) (Sum.inr (v i)) := ⟨i, rfl, rfl⟩

private theorem isVertexConnected_kMatching_of_preconnected_left {V₁ V₂ : Type*} {k : ℕ}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (u : Fin k ↪ V₁) (v : Fin k ↪ V₂)
    (h₁ : ∀ ⦃s₁ : Set V₁⦄, s₁.encard < (k : ℕ∞) → (G₁.induce s₁ᶜ).Preconnected)
    (h₂ : G₂.IsVertexConnected k) : (kMatching G₁ G₂ u v).IsVertexConnected k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [Nat.cast_zero, isVertexConnected_zero] at h₂ ⊢; exact ⟨Sum.inr h₂.some⟩
  · rw [isVertexConnected_iff] at h₂ ⊢
    refine ⟨h₂.1.trans (ENat.card_le_card_of_injective Sum.inr_injective), fun {s} hs ↦ ?_⟩
    have hpre₁ := h₁ ((Set.encard_le_encard_of_injOn (Set.mapsTo_preimage Sum.inl s)
      Sum.inl_injective.injOn).trans_lt hs)
    have hpre₂ := h₂.2 ((Set.encard_le_encard_of_injOn (Set.mapsTo_preimage Sum.inr s)
      Sum.inr_injective.injOn).trans_lt hs)
    have ⟨i₀, hu₀, hv₀⟩ : ∃ i : Fin k, Sum.inl (u i) ∉ s ∧ Sum.inr (v i) ∉ s := by
      by_contra! hall
      have hex : ∀ i : Fin k, ∃ x : ↑s, x.1 = Sum.inl (u i) ∨ x.1 = Sum.inr (v i) := fun i ↦ by
        by_cases hi : Sum.inl (u i) ∈ s
        · exact ⟨⟨Sum.inl (u i), hi⟩, Or.inl rfl⟩
        · exact ⟨⟨Sum.inr (v i), hall i hi⟩, Or.inr rfl⟩
      choose f hf using hex
      have hfinj : Function.Injective f := fun i j hij ↦ by
        have heq : (f i).1 = (f j).1 := congrArg Subtype.val hij
        rcases hf i with hi | hi <;> rcases hf j with hj | hj <;> rw [hi, hj] at heq
        · exact u.injective (Sum.inl.inj heq)
        · cases heq
        · cases heq
        · exact v.injective (Sum.inr.inj heq)
      have hcard := ENat.card_le_card_of_injective hfinj
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.card_coe_set_eq] at hcard
      exact hs.not_ge hcard
    let inlHom : G₁.induce (Sum.inl ⁻¹' s)ᶜ →g (kMatching G₁ G₂ u v).induce sᶜ :=
      { toFun := fun x ↦ ⟨Sum.inl x.1, x.2⟩, map_rel' := fun h ↦ h }
    let inrHom : G₂.induce (Sum.inr ⁻¹' s)ᶜ →g (kMatching G₁ G₂ u v).induce sᶜ :=
      { toFun := fun y ↦ ⟨Sum.inr y.1, y.2⟩, map_rel' := fun h ↦ h }
    have hbridge : ((kMatching G₁ G₂ u v).induce sᶜ).Adj
        ⟨Sum.inl (u i₀), hu₀⟩ ⟨Sum.inr (v i₀), hv₀⟩ := ⟨i₀, rfl, rfl⟩
    suffices hreach : ∀ w : ↑sᶜ,
        ((kMatching G₁ G₂ u v).induce sᶜ).Reachable ⟨Sum.inl (u i₀), hu₀⟩ w from
      fun x y ↦ (hreach x).symm.trans (hreach y)
    rintro ⟨x₁ | x₂, hw⟩
    · exact (hpre₁ ⟨u i₀, hu₀⟩ ⟨x₁, hw⟩).map inlHom
    · exact hbridge.reachable.trans ((hpre₂ ⟨v i₀, hv₀⟩ ⟨x₂, hw⟩).map inrHom)

/-- Any $k$-matching of two $k$-vertex-connected graphs is $k$-vertex-connected. -/
theorem isVertexConnected_kMatching {V₁ V₂ : Type*} {k : ℕ} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (u : Fin k ↪ V₁) (v : Fin k ↪ V₂)
    (h₁ : G₁.IsVertexConnected k) (h₂ : G₂.IsVertexConnected k) :
    (kMatching G₁ G₂ u v).IsVertexConnected k :=
  isVertexConnected_kMatching_of_preconnected_left u v (isVertexConnected_iff.mp h₁).2 h₂

/-- Attaching $K_k$ to a $k$-vertex-connected graph `G₂` via a $k$-matching preserves
$k$-vertex-connectivity. -/
theorem isVertexConnected_kMatching_top_left {V₂ : Type*} {k : ℕ} {G₂ : SimpleGraph V₂}
    (v : Fin k ↪ V₂) (h₂ : G₂.IsVertexConnected k) :
    (kMatching (⊤ : SimpleGraph (Fin k)) G₂ (Function.Embedding.refl (Fin k)) v).IsVertexConnected
      k := by
  refine isVertexConnected_kMatching_of_preconnected_left _ v (fun _ _ x y ↦ ?_) h₂
  rcases eq_or_ne x y with rfl | hne
  · exact Reachable.rfl
  · exact (induce_adj.mpr (Subtype.coe_ne_coe.mpr hne)).reachable

end KMatching

/-! ### 4. Matching-Chain Graph $P^k_\ell$ and Glued Graph $H^k_\ell$ -/

section MatchingChainAndGlued

/-- The **matching-chain graph** $P^k_\ell = G_1 \overset{k}{\equiv} \cdots \overset{k}{\equiv}
G_\ell$ on `(Fin ℓ × Fin k) ⊕ Unit`, with $K_k$ tail at `t = 0` and $K_{k+1}$ head at
`t = ℓ - 1`. -/
@[expose] def matchingChainGraph (k ℓ : ℕ) : SimpleGraph ((Fin ℓ × Fin k) ⊕ Unit) where
  Adj x y :=
    match x, y with
    | Sum.inl (t₁, j₁), Sum.inl (t₂, j₂) =>
        (t₁ = t₂ ∧ j₁ ≠ j₂) ∨ (j₁ = j₂ ∧ (t₁.val + 1 = t₂.val ∨ t₂.val + 1 = t₁.val))
    | Sum.inl (t, _), Sum.inr () => t.val + 1 = ℓ
    | Sum.inr (), Sum.inl (t, _) => t.val + 1 = ℓ
    | Sum.inr (), Sum.inr () => False
  symm := ⟨fun x y h ↦ by
    rcases x with ⟨_, _⟩ | ⟨⟩ <;> rcases y with ⟨_, _⟩ | ⟨⟩ <;>
      first | exact h
            | exact h.imp (fun ⟨a, b⟩ ↦ ⟨a.symm, b.symm⟩) (fun ⟨a, b⟩ ↦ ⟨a.symm, b.symm⟩)⟩
  loopless := ⟨fun x h ↦ by
    rcases x with ⟨_, _⟩ | ⟨⟩
    · rcases h with ⟨_, hne⟩ | ⟨_, _⟩
      · exact hne rfl
      · omega
    · exact h⟩

/-- Definitional expansion of adjacency in `matchingChainGraph k ℓ`. -/
theorem matchingChainGraph_def (k ℓ : ℕ) (x y : (Fin ℓ × Fin k) ⊕ Unit) :
    (matchingChainGraph k ℓ).Adj x y =
      match x, y with
      | Sum.inl (t₁, j₁), Sum.inl (t₂, j₂) =>
          (t₁ = t₂ ∧ j₁ ≠ j₂) ∨ (j₁ = j₂ ∧ (t₁.val + 1 = t₂.val ∨ t₂.val + 1 = t₁.val))
      | Sum.inl (t, _), Sum.inr () => t.val + 1 = ℓ
      | Sum.inr (), Sum.inl (t, _) => t.val + 1 = ℓ
      | Sum.inr (), Sum.inr () => False := rfl

@[simp, grind =] theorem matchingChainGraph_adj_inl_inl {k ℓ : ℕ} (t₁ t₂ : Fin ℓ) (j₁ j₂ : Fin k) :
    (matchingChainGraph k ℓ).Adj (Sum.inl (t₁, j₁)) (Sum.inl (t₂, j₂)) ↔
      (t₁ = t₂ ∧ j₁ ≠ j₂) ∨ (j₁ = j₂ ∧ (t₁.val + 1 = t₂.val ∨ t₂.val + 1 = t₁.val)) := Iff.rfl
@[simp, grind =] theorem matchingChainGraph_adj_inl_inr {k ℓ : ℕ} (t : Fin ℓ) (j : Fin k) :
    (matchingChainGraph k ℓ).Adj (Sum.inl (t, j)) (Sum.inr ()) ↔ t.val + 1 = ℓ := Iff.rfl
@[simp, grind =] theorem matchingChainGraph_adj_inr_inl {k ℓ : ℕ} (t : Fin ℓ) (j : Fin k) :
    (matchingChainGraph k ℓ).Adj (Sum.inr ()) (Sum.inl (t, j)) ↔ t.val + 1 = ℓ := Iff.rfl
theorem matchingChainGraph_adj_inr_inr (k ℓ : ℕ) :
    ¬ (matchingChainGraph k ℓ).Adj (Sum.inr ()) (Sum.inr ()) := id

/-- `matchingChainGraph k ℓ` has $\ell k + 1$ vertices. -/
theorem natCard_matchingChainGraph (k ℓ : ℕ) :
    Nat.card ((Fin ℓ × Fin k) ⊕ Unit) = ℓ * k + 1 := by
  rw [Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.card_unique]

/-- Embedding of the $k$-vertex tail layer `t = 0` into `matchingChainGraph k ℓ` (`1 ≤ ℓ`). -/
@[expose] def matchingChainTailEmb (k ℓ : ℕ) (hℓ : 1 ≤ ℓ) : Fin k ↪ (Fin ℓ × Fin k) ⊕ Unit where
  toFun j := Sum.inl (⟨0, hℓ⟩, j)
  inj' _ _ h := (Prod.mk.inj (Sum.inl.inj h)).2

@[simp, grind =] theorem matchingChainTailEmb_apply (k ℓ : ℕ) (hℓ : 1 ≤ ℓ) (j : Fin k) :
    matchingChainTailEmb k ℓ hℓ j = Sum.inl (⟨0, hℓ⟩, j) := rfl

private def matchingChainSuccEquiv (k ℓ : ℕ) :
    Fin k ⊕ ((Fin ℓ × Fin k) ⊕ Unit) ≃ ((Fin (ℓ + 1) × Fin k) ⊕ Unit) where
  toFun
    | Sum.inl j => Sum.inl (0, j)
    | Sum.inr (Sum.inl (t, j)) => Sum.inl (t.succ, j)
    | Sum.inr (Sum.inr ()) => Sum.inr ()
  invFun
    | Sum.inl (t, j) => Fin.cases (Sum.inl j) (fun t' ↦ Sum.inr (Sum.inl (t', j))) t
    | Sum.inr () => Sum.inr (Sum.inr ())
  left_inv x := by
    rcases x with _ | (⟨_, _⟩ | u)
    · simp
    · simp
    · cases u; rfl
  right_inv y := by
    rcases y with ⟨t, _⟩ | u
    · cases t using Fin.cases <;> simp
    · cases u; rfl

/-- Inductive $k$-matching decomposition $P^k_{\ell + 1} \cong K_k \overset{k}{\equiv} P^k_\ell$
(`1 ≤ ℓ`). -/
def matchingChainGraphSuccIso (k : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    kMatching (⊤ : SimpleGraph (Fin k)) (matchingChainGraph k ℓ)
      (Function.Embedding.refl (Fin k)) (matchingChainTailEmb k ℓ hℓ) ≃g
      matchingChainGraph k (ℓ + 1) :=
  { matchingChainSuccEquiv k ℓ with
    map_rel_iff' := by
      rintro (j₁ | (⟨t₁, j₁⟩ | u₁)) (j₂ | (⟨t₂, j₂⟩ | u₂))
      · simp [matchingChainSuccEquiv]
      · simp only [matchingChainSuccEquiv, Equiv.coe_fn_mk, matchingChainGraph_adj_inl_inl,
          Fin.val_zero, Fin.val_succ, zero_add, kMatching_adj_inl_inr,
          Function.Embedding.refl_apply, matchingChainTailEmb_apply, Sum.inl.injEq, Prod.mk.injEq]
        refine ⟨?_, ?_⟩
        · rintro (⟨h0, _⟩ | ⟨rfl, h1 | h2⟩)
          · exact absurd (congrArg Fin.val h0) (by simp)
          · exact ⟨j₁, rfl, Fin.ext (by simp; omega), rfl⟩
          · omega
        · rintro ⟨_, rfl, ht, rfl⟩; exact Or.inr ⟨rfl, Or.inl (by simp [← ht])⟩
      · cases u₂; simp [matchingChainSuccEquiv]; omega
      · simp only [matchingChainSuccEquiv, Equiv.coe_fn_mk, matchingChainGraph_adj_inl_inl,
          Fin.val_succ, Fin.val_zero, zero_add, kMatching_adj_inr_inl,
          Function.Embedding.refl_apply, matchingChainTailEmb_apply, Sum.inl.injEq, Prod.mk.injEq]
        refine ⟨?_, ?_⟩
        · rintro (⟨h0, _⟩ | ⟨rfl, h1 | h2⟩)
          · exact absurd (congrArg Fin.val h0) (by simp)
          · omega
          · exact ⟨j₁, rfl, Fin.ext (by simp; omega), rfl⟩
        · rintro ⟨_, rfl, ht, rfl⟩; exact Or.inr ⟨rfl, Or.inr (by simp [← ht])⟩
      · simp [matchingChainSuccEquiv, Fin.succ_inj]
      · cases u₂; simp [matchingChainSuccEquiv]
      · cases u₁; simp [matchingChainSuccEquiv]; omega
      · cases u₁; simp [matchingChainSuccEquiv]
      · cases u₁; cases u₂; simp [matchingChainSuccEquiv] }

/-- For all `k : ℕ` and `1 ≤ ℓ`, the matching-chain graph $P^k_\ell$ is $k$-vertex-connected. -/
theorem isVertexConnected_matchingChainGraph {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (matchingChainGraph k ℓ).IsVertexConnected k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hℓ; clear hℓ
  induction d with
  | zero =>
    change (matchingChainGraph k 1).IsVertexConnected k
    have htop : matchingChainGraph k 1 = ⊤ := by
      ext x y; rcases x with ⟨t₁, _⟩ | u₁ <;> rcases y with ⟨t₂, _⟩ | u₂
      · fin_cases t₁; fin_cases t₂; simp
      · cases u₂; fin_cases t₁; simp
      · cases u₁; fin_cases t₂; simp
      · cases u₁; cases u₂; simp
    rw [htop, isVertexConnected_top_iff, ENat.card_eq_coe_natCard, natCard_matchingChainGraph]
    exact_mod_cast (by omega : k + 1 ≤ 1 * k + 1)
  | succ d ih =>
    have h1 : 1 ≤ 1 + d := by omega
    have heq : 1 + (d + 1) = (1 + d) + 1 := by omega
    rw [heq]
    exact (matchingChainGraphSuccIso k h1).symm.isVertexConnected_iff.mp
      (isVertexConnected_kMatching_top_left (matchingChainTailEmb k (1 + d) h1) ih)

/-- For all `1 ≤ k` and `1 ≤ ℓ`, `matchingChainGraph k ℓ` is connected. -/
theorem connected_matchingChainGraph {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (matchingChainGraph k ℓ).Connected :=
  (isVertexConnected_matchingChainGraph hℓ).connected (by positivity)

private def chainApexPot (k ℓ : ℕ) : (Fin ℓ × Fin k) ⊕ Unit → ℕ
  | Sum.inl (t, _) => t.val | Sum.inr () => ℓ

private theorem chainApexPot_step {k ℓ : ℕ} ⦃u v : (Fin ℓ × Fin k) ⊕ Unit⦄
    (huv : (matchingChainGraph k ℓ).Adj u v) :
    chainApexPot k ℓ u ≤ chainApexPot k ℓ v + 1 := by
  rcases u with ⟨t₁, j₁⟩ | u₁ <;> rcases v with ⟨t₂, j₂⟩ | u₂
  · simp only [matchingChainGraph_adj_inl_inl] at huv
    simp only [chainApexPot]; rcases huv with ⟨rfl, _⟩ | ⟨_, _⟩ <;> omega
  · cases u₂; simp only [chainApexPot]; omega
  · cases u₁; simp only [matchingChainGraph_adj_inr_inl] at huv; simp only [chainApexPot]; omega
  · cases u₁; cases u₂; exact ((matchingChainGraph_adj_inr_inr k ℓ) huv).elim

private theorem exists_walk_matchingChain_horiz (k ℓ : ℕ) (j : Fin k) :
    ∀ {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (hm₂ : m₂ < ℓ),
      ∃ W : (matchingChainGraph k ℓ).Walk (Sum.inl (⟨m₁, by omega⟩, j)) (Sum.inl (⟨m₂, hm₂⟩, j)),
        W.length = m₂ - m₁ := by
  intro m₁ m₂ hle hm₂; induction m₂ with
  | zero => have hm₁ : m₁ = 0 := by omega
            subst hm₁; exact ⟨Walk.nil, rfl⟩
  | succ m₂ ih =>
    by_cases h : m₁ ≤ m₂
    · have hm₂' : m₂ < ℓ := Nat.lt_of_succ_lt hm₂
      obtain ⟨W, hW⟩ := ih h hm₂'
      have hadj : (matchingChainGraph k ℓ).Adj
          (Sum.inl (⟨m₂, hm₂'⟩, j)) (Sum.inl (⟨m₂ + 1, hm₂⟩, j)) := by simp
      exact ⟨W.append hadj.toWalk, by rw [Walk.length_append, hW]; simp; omega⟩
    · have heq : m₁ = m₂ + 1 := by omega
      subst heq; exact ⟨Walk.nil, by simp⟩

private theorem dist_matchingChain_inl_inl_le {k ℓ m₁ m₂ : ℕ}
    (hm₁ : m₁ < ℓ) (hm₂ : m₂ < ℓ) (hle : m₁ ≤ m₂) (j₁ j₂ : Fin k) :
    (matchingChainGraph k ℓ).dist (Sum.inl (⟨m₁, hm₁⟩, j₁)) (Sum.inl (⟨m₂, hm₂⟩, j₂)) ≤ ℓ := by
  by_cases hj : j₁ = j₂
  · subst hj; obtain ⟨W, hW⟩ := exists_walk_matchingChain_horiz k ℓ j₁ hle hm₂
    exact ((matchingChainGraph k ℓ).dist_le W).trans (by omega)
  · have hadj : (matchingChainGraph k ℓ).Adj
        (Sum.inl (⟨m₁, hm₁⟩, j₁)) (Sum.inl (⟨m₁, hm₁⟩, j₂)) := by simp [hj]
    obtain ⟨W, hW⟩ := exists_walk_matchingChain_horiz k ℓ j₂ hle hm₂
    exact ((matchingChainGraph k ℓ).dist_le (Walk.cons hadj W)).trans
      (by rw [Walk.length_cons, hW]; omega)

private theorem dist_matchingChain_inl_inr_le {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (t : Fin ℓ) (j : Fin k) :
    (matchingChainGraph k ℓ).dist (Sum.inl (t, j)) (Sum.inr ()) ≤ ℓ := by
  obtain ⟨W, hW⟩ := exists_walk_matchingChain_horiz k ℓ j (by omega : t.val ≤ ℓ - 1) (by omega)
  have hadj : (matchingChainGraph k ℓ).Adj (Sum.inl (⟨ℓ - 1, by omega⟩, j)) (Sum.inr ()) := by
    simp; omega
  exact ((matchingChainGraph k ℓ).dist_le (W.append hadj.toWalk)).trans
    (by rw [Walk.length_append, hW]; simp; omega)

private theorem dist_matchingChainGraph_le {k ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (x y : (Fin ℓ × Fin k) ⊕ Unit) : (matchingChainGraph k ℓ).dist x y ≤ ℓ := by
  rcases x with ⟨⟨m₁, hm₁⟩, j₁⟩ | u₁ <;> rcases y with ⟨⟨m₂, hm₂⟩, j₂⟩ | u₂
  · rcases le_total m₁ m₂ with hle | hle
    · exact dist_matchingChain_inl_inl_le hm₁ hm₂ hle j₁ j₂
    · rw [dist_comm]; exact dist_matchingChain_inl_inl_le hm₂ hm₁ hle j₂ j₁
  · cases u₂; exact dist_matchingChain_inl_inr_le hℓ ⟨m₁, hm₁⟩ j₁
  · cases u₁; rw [dist_comm]; exact dist_matchingChain_inl_inr_le hℓ ⟨m₂, hm₂⟩ j₂
  · cases u₁; cases u₂; simp

/-- Every tail vertex `Sum.inl (⟨0, hℓ⟩, j)` of $P^k_\ell$ lies at distance `ℓ` from
`Sum.inr ()`. -/
theorem dist_matchingChainGraph_tail_apex {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (j : Fin k) :
    (matchingChainGraph k ℓ).dist (Sum.inl (⟨0, hℓ⟩, j)) (Sum.inr ()) = ℓ := by
  apply le_antisymm (dist_matchingChainGraph_le hℓ _ _)
  obtain ⟨W, hW⟩ := (connected_matchingChainGraph hk hℓ).exists_walk_length_eq_dist
    (Sum.inr ()) (Sum.inl (⟨0, hℓ⟩, j))
  have hpot := pot_le_add_length chainApexPot_step W
  simp only [chainApexPot] at hpot; rw [dist_comm] at hW; omega

/-- Every vertex in the tail of $P^k_\ell$ (`1 ≤ k`, `1 ≤ ℓ`) has vertex eccentricity `ℓ`. -/
theorem eccent_matchingChainGraph_tail {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (j : Fin k) :
    (matchingChainGraph k ℓ).eccent (Sum.inl (⟨0, hℓ⟩, j)) = ℓ := by
  have hconn := connected_matchingChainGraph hk hℓ
  apply le_antisymm
  · rw [eccent_le_iff]; intro v; rw [← (hconn _ v).coe_dist_eq_edist]
    exact Nat.cast_le.mpr (dist_matchingChainGraph_le hℓ _ v)
  · calc (ℓ : ℕ∞)
        = ((matchingChainGraph k ℓ).dist (Sum.inl (⟨0, hℓ⟩, j)) (Sum.inr ()) : ℕ∞) := by
          rw [dist_matchingChainGraph_tail_apex hk hℓ j]
      _ = (matchingChainGraph k ℓ).edist (Sum.inl (⟨0, hℓ⟩, j)) (Sum.inr ()) :=
          (hconn _ _).coe_dist_eq_edist
      _ ≤ (matchingChainGraph k ℓ).eccent (Sum.inl (⟨0, hℓ⟩, j)) := edist_le_eccent

/-- For all `1 ≤ k` and `1 ≤ ℓ`, the extended diameter of $P^k_\ell$ is `ℓ`. -/
theorem ediam_matchingChainGraph {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (matchingChainGraph k ℓ).ediam = ℓ := by
  have hconn := connected_matchingChainGraph hk hℓ
  apply le_antisymm
  · rw [ediam_le_iff]; intro u v; rw [← (hconn u v).coe_dist_eq_edist]
    exact Nat.cast_le.mpr (dist_matchingChainGraph_le hℓ u v)
  · exact (eccent_matchingChainGraph_tail hk hℓ ⟨0, hk⟩).symm.trans_le eccent_le_ediam

/-- For all `1 ≤ k` and `1 ≤ ℓ`, the diameter of $P^k_\ell$ is `ℓ`. -/
theorem diam_matchingChainGraph {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (matchingChainGraph k ℓ).diam = ℓ := by
  rw [SimpleGraph.diam, ediam_matchingChainGraph hk hℓ, ENat.toNat_natCast]

private abbrev GluedVert (k ℓ : ℕ) := Fin k ⊕ (Fin (k + 2) × ((Fin (ℓ - 1) × Fin k) ⊕ Unit))

/-- The **glued matching-chain graph** $H^k_\ell$ obtained by taking $k + 2$ copies of $P^k_\ell$
and identifying their $k$-vertex tails vertex-by-vertex into a single $k$-clique *base*. -/
@[expose] def gluedMatchingGraph (k ℓ : ℕ) :
    SimpleGraph (Fin k ⊕ (Fin (k + 2) × ((Fin (ℓ - 1) × Fin k) ⊕ Unit))) where
  Adj x y :=
    match x, y with
    | Sum.inl j₁, Sum.inl j₂ => j₁ ≠ j₂
    | Sum.inl j₁, Sum.inr (_, Sum.inl (s, j₂)) => s.val = 0 ∧ j₁ = j₂
    | Sum.inr (_, Sum.inl (s, j₂)), Sum.inl j₁ => s.val = 0 ∧ j₁ = j₂
    | Sum.inl _, Sum.inr (_, Sum.inr ()) => ℓ = 1
    | Sum.inr (_, Sum.inr ()), Sum.inl _ => ℓ = 1
    | Sum.inr (b₁, Sum.inl (s₁, j₁)), Sum.inr (b₂, Sum.inl (s₂, j₂)) =>
        b₁ = b₂ ∧
          ((s₁ = s₂ ∧ j₁ ≠ j₂) ∨ (j₁ = j₂ ∧ (s₁.val + 1 = s₂.val ∨ s₂.val + 1 = s₁.val)))
    | Sum.inr (b₁, Sum.inl (s, _)), Sum.inr (b₂, Sum.inr ()) => b₁ = b₂ ∧ s.val + 1 = ℓ - 1
    | Sum.inr (b₁, Sum.inr ()), Sum.inr (b₂, Sum.inl (s, _)) => b₁ = b₂ ∧ s.val + 1 = ℓ - 1
    | Sum.inr (_, Sum.inr ()), Sum.inr (_, Sum.inr ()) => False
  symm := ⟨fun x y h ↦ by
    rcases x with _ | ⟨_, ⟨_, _⟩ | ⟨⟩⟩ <;> rcases y with _ | ⟨_, ⟨_, _⟩ | ⟨⟩⟩ <;>
      first | exact h | exact h.symm | exact ⟨h.1.symm, h.2⟩
            | exact ⟨h.1.symm, h.2.imp (fun ⟨a, b⟩ ↦ ⟨a.symm, b.symm⟩)
                (fun ⟨a, b⟩ ↦ ⟨a.symm, b.symm⟩)⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with _ | ⟨_, ⟨_, _⟩ | ⟨⟩⟩
    · exact h rfl
    · rcases h.2 with ⟨_, hj⟩ | ⟨_, _⟩
      · exact hj rfl
      · omega
    · exact h⟩

/-- Definitional expansion of adjacency in `gluedMatchingGraph k ℓ`. -/
theorem gluedMatchingGraph_def (k ℓ : ℕ)
    (x y : Fin k ⊕ (Fin (k + 2) × ((Fin (ℓ - 1) × Fin k) ⊕ Unit))) :
    (gluedMatchingGraph k ℓ).Adj x y =
      match x, y with
      | Sum.inl j₁, Sum.inl j₂ => j₁ ≠ j₂
      | Sum.inl j₁, Sum.inr (_, Sum.inl (s, j₂)) => s.val = 0 ∧ j₁ = j₂
      | Sum.inr (_, Sum.inl (s, j₂)), Sum.inl j₁ => s.val = 0 ∧ j₁ = j₂
      | Sum.inl _, Sum.inr (_, Sum.inr ()) => ℓ = 1
      | Sum.inr (_, Sum.inr ()), Sum.inl _ => ℓ = 1
      | Sum.inr (b₁, Sum.inl (s₁, j₁)), Sum.inr (b₂, Sum.inl (s₂, j₂)) =>
          b₁ = b₂ ∧
            ((s₁ = s₂ ∧ j₁ ≠ j₂) ∨ (j₁ = j₂ ∧ (s₁.val + 1 = s₂.val ∨ s₂.val + 1 = s₁.val)))
      | Sum.inr (b₁, Sum.inl (s, _)), Sum.inr (b₂, Sum.inr ()) => b₁ = b₂ ∧ s.val + 1 = ℓ - 1
      | Sum.inr (b₁, Sum.inr ()), Sum.inr (b₂, Sum.inl (s, _)) => b₁ = b₂ ∧ s.val + 1 = ℓ - 1
      | Sum.inr (_, Sum.inr ()), Sum.inr (_, Sum.inr ()) => False := rfl

@[simp, grind =] theorem gluedMatchingGraph_adj_base_base {k ℓ : ℕ} (j₁ j₂ : Fin k) :
    (gluedMatchingGraph k ℓ).Adj (Sum.inl j₁) (Sum.inl j₂) ↔ j₁ ≠ j₂ := Iff.rfl
@[simp, grind =] theorem gluedMatchingGraph_adj_base_layer {k ℓ : ℕ} (j₁ : Fin k)
    (b : Fin (k + 2)) (s : Fin (ℓ - 1)) (j₂ : Fin k) :
    (gluedMatchingGraph k ℓ).Adj (Sum.inl j₁) (Sum.inr (b, Sum.inl (s, j₂))) ↔
      s.val = 0 ∧ j₁ = j₂ := Iff.rfl
@[simp, grind =] theorem gluedMatchingGraph_adj_layer_base {k ℓ : ℕ} (b : Fin (k + 2))
    (s : Fin (ℓ - 1)) (j₂ j₁ : Fin k) :
    (gluedMatchingGraph k ℓ).Adj (Sum.inr (b, Sum.inl (s, j₂))) (Sum.inl j₁) ↔
      s.val = 0 ∧ j₁ = j₂ := Iff.rfl
@[simp, grind =] theorem gluedMatchingGraph_adj_base_apex {k ℓ : ℕ} (j : Fin k)
    (b : Fin (k + 2)) :
    (gluedMatchingGraph k ℓ).Adj (Sum.inl j) (Sum.inr (b, Sum.inr ())) ↔ ℓ = 1 := Iff.rfl
@[simp, grind =] theorem gluedMatchingGraph_adj_apex_base {k ℓ : ℕ} (b : Fin (k + 2))
    (j : Fin k) :
    (gluedMatchingGraph k ℓ).Adj (Sum.inr (b, Sum.inr ())) (Sum.inl j) ↔ ℓ = 1 := Iff.rfl
@[simp, grind =] theorem gluedMatchingGraph_adj_layer_layer {k ℓ : ℕ} (b₁ b₂ : Fin (k + 2))
    (s₁ s₂ : Fin (ℓ - 1)) (j₁ j₂ : Fin k) :
    (gluedMatchingGraph k ℓ).Adj (Sum.inr (b₁, Sum.inl (s₁, j₁)))
      (Sum.inr (b₂, Sum.inl (s₂, j₂))) ↔
      b₁ = b₂ ∧
        ((s₁ = s₂ ∧ j₁ ≠ j₂) ∨ (j₁ = j₂ ∧ (s₁.val + 1 = s₂.val ∨ s₂.val + 1 = s₁.val))) := Iff.rfl
@[simp, grind =] theorem gluedMatchingGraph_adj_layer_apex {k ℓ : ℕ} (b₁ b₂ : Fin (k + 2))
    (s : Fin (ℓ - 1)) (j : Fin k) :
    (gluedMatchingGraph k ℓ).Adj (Sum.inr (b₁, Sum.inl (s, j))) (Sum.inr (b₂, Sum.inr ())) ↔
      b₁ = b₂ ∧ s.val + 1 = ℓ - 1 := Iff.rfl
@[simp, grind =] theorem gluedMatchingGraph_adj_apex_layer {k ℓ : ℕ} (b₁ b₂ : Fin (k + 2))
    (s : Fin (ℓ - 1)) (j : Fin k) :
    (gluedMatchingGraph k ℓ).Adj (Sum.inr (b₁, Sum.inr ())) (Sum.inr (b₂, Sum.inl (s, j))) ↔
      b₁ = b₂ ∧ s.val + 1 = ℓ - 1 := Iff.rfl
@[simp] theorem gluedMatchingGraph_adj_apex_apex (k ℓ : ℕ) (b₁ b₂ : Fin (k + 2)) :
    ¬ (gluedMatchingGraph k ℓ).Adj (Sum.inr (b₁, Sum.inr ())) (Sum.inr (b₂, Sum.inr ())) := id

/-- Factored vertex count of $H^k_\ell$: $(k + 2)((\ell - 1)k + 1) + k$. -/
theorem natCard_gluedMatchingGraph_raw (k ℓ : ℕ) :
    Nat.card (Fin k ⊕ (Fin (k + 2) × ((Fin (ℓ - 1) × Fin k) ⊕ Unit))) =
      (k + 2) * ((ℓ - 1) * k + 1) + k := by
  rw [Nat.card_sum, Nat.card_prod, Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_fin,
    Nat.card_fin, Nat.card_unique]; ring

/-- Expanded vertex count of $H^k_\ell$: $|V(H^k_\ell)| = (k + 2)k(\ell - 1) + 2k + 2$. -/
theorem natCard_gluedMatchingGraph (k ℓ : ℕ) :
    Nat.card (Fin k ⊕ (Fin (k + 2) × ((Fin (ℓ - 1) × Fin k) ⊕ Unit))) =
      (k + 2) * k * (ℓ - 1) + 2 * k + 2 := by
  rw [natCard_gluedMatchingGraph_raw]; ring

private def gluedBranchFun (k ℓ : ℕ) (b : Fin (k + 2)) :
    (Fin ℓ × Fin k) ⊕ Unit → GluedVert k ℓ
  | Sum.inl p =>
      if _ : p.1.val = 0 then Sum.inl p.2 else Sum.inr (b, Sum.inl (⟨p.1.val - 1, by omega⟩, p.2))
  | Sum.inr () => Sum.inr (b, Sum.inr ())

private theorem gluedBranchFun_inj (k ℓ : ℕ) (b : Fin (k + 2)) :
    Function.Injective (gluedBranchFun k ℓ b) := by
  rintro (⟨t₁, j₁⟩ | u₁) (⟨t₂, j₂⟩ | u₂) h
  · simp only [gluedBranchFun] at h; split_ifs at h with ht₁ ht₂
    · have ht : t₁ = t₂ := Fin.ext (by omega)
      exact congrArg Sum.inl (Prod.ext ht (Sum.inl.inj h))
    · have hp := Prod.mk.inj (Sum.inl.inj (Prod.mk.inj (Sum.inr.inj h)).2)
      have hm : t₁.val - 1 = t₂.val - 1 := congrArg Fin.val hp.1
      have ht : t₁ = t₂ := Fin.ext (by omega)
      exact congrArg Sum.inl (Prod.ext ht hp.2)
  · cases u₂; simp only [gluedBranchFun] at h; split_ifs at h
    nomatch (Prod.mk.inj (Sum.inr.inj h)).2
  · cases u₁; simp only [gluedBranchFun] at h; split_ifs at h
    nomatch (Prod.mk.inj (Sum.inr.inj h)).2
  · cases u₁; cases u₂; rfl

/-- Induced subgraph embedding of the $b$-th copy $H_b \cong P^k_\ell$ into $H^k_\ell$ (`1 ≤ ℓ`). -/
def gluedMatchingBranchEmb (k : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (b : Fin (k + 2)) :
    matchingChainGraph k ℓ ↪g gluedMatchingGraph k ℓ where
  toFun := gluedBranchFun k ℓ b
  inj' := gluedBranchFun_inj k ℓ b
  map_rel_iff' := by
    rintro (⟨t₁, j₁⟩ | u₁) (⟨t₂, j₂⟩ | u₂)
    · change (gluedMatchingGraph k ℓ).Adj (gluedBranchFun k ℓ b (Sum.inl (t₁, j₁)))
        (gluedBranchFun k ℓ b (Sum.inl (t₂, j₂))) ↔ _
      simp only [gluedBranchFun]; split_ifs with ht₁ ht₂ ht₂ <;>
        simp only [gluedMatchingGraph_adj_base_base, gluedMatchingGraph_adj_base_layer,
          gluedMatchingGraph_adj_layer_base, gluedMatchingGraph_adj_layer_layer, true_and,
          matchingChainGraph_adj_inl_inl, Fin.ext_iff] <;>
        by_cases hj : j₁ = j₂ <;> simp [hj] <;> omega
    · cases u₂; change (gluedMatchingGraph k ℓ).Adj (gluedBranchFun k ℓ b (Sum.inl (t₁, j₁)))
        (Sum.inr (b, Sum.inr ())) ↔ _
      simp only [gluedBranchFun]; split_ifs <;> simp <;> omega
    · cases u₁; change (gluedMatchingGraph k ℓ).Adj (Sum.inr (b, Sum.inr ()))
        (gluedBranchFun k ℓ b (Sum.inl (t₂, j₂))) ↔ _
      simp only [gluedBranchFun]; split_ifs <;> simp <;> omega
    · cases u₁; cases u₂
      change (gluedMatchingGraph k ℓ).Adj (Sum.inr (b, Sum.inr ())) (Sum.inr (b, Sum.inr ())) ↔ _
      simp

/-- `gluedMatchingBranchEmb` sends the `j`-th tail vertex of $P^k_\ell$ to `Sum.inl j`. -/
theorem gluedMatchingBranchEmb_tail (k : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (b : Fin (k + 2)) (j : Fin k) :
    gluedMatchingBranchEmb k hℓ b (Sum.inl (⟨0, hℓ⟩, j)) = Sum.inl j := by
  change gluedBranchFun k ℓ b (Sum.inl (⟨0, hℓ⟩, j)) = Sum.inl j; simp [gluedBranchFun]

private theorem gluedMatchingBranchEmb_surj_branch {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (b : Fin (k + 2))
    (z : (Fin (ℓ - 1) × Fin k) ⊕ Unit) :
    ∃ x : (Fin ℓ × Fin k) ⊕ Unit, gluedMatchingBranchEmb k hℓ b x = Sum.inr (b, z) := by
  rcases z with ⟨⟨m, hm⟩, j⟩ | u
  · refine ⟨Sum.inl (⟨m + 1, by omega⟩, j), ?_⟩
    change gluedBranchFun k ℓ b (Sum.inl (⟨m + 1, by omega⟩, j)) = Sum.inr (b, Sum.inl (⟨m, hm⟩, j))
    simp [gluedBranchFun]
  · cases u
    exact ⟨Sum.inr (), by change gluedBranchFun k ℓ b (Sum.inr ()) = _; simp [gluedBranchFun]⟩

/-- For all `1 ≤ k` and `1 ≤ ℓ`, the glued graph $H^k_\ell$ is $k$-vertex-connected. -/
theorem isVertexConnected_gluedMatchingGraph {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (gluedMatchingGraph k ℓ).IsVertexConnected k := by
  rw [isVertexConnected_iff]
  refine ⟨?_, fun {s} hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_natCard, natCard_gluedMatchingGraph]
    exact_mod_cast (by omega : k + 1 ≤ (k + 2) * k * (ℓ - 1) + 2 * k + 2)
  · have ⟨j₀, hj₀⟩ : ∃ j : Fin k, (Sum.inl j : GluedVert k ℓ) ∉ s := by
      by_contra! hall
      have hfinj : Function.Injective (fun j : Fin k ↦ (⟨Sum.inl j, hall j⟩ : ↑s)) :=
        fun _ _ hij ↦ Sum.inl.inj (congrArg Subtype.val hij)
      have hcard := ENat.card_le_card_of_injective hfinj
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.card_coe_set_eq] at hcard
      exact hs.not_ge hcard
    have hP := isVertexConnected_matchingChainGraph (k := k) hℓ
    suffices hreach : ∀ w : ↑sᶜ,
        ((gluedMatchingGraph k ℓ).induce sᶜ).Reachable ⟨Sum.inl j₀, hj₀⟩ w from
      fun x y ↦ (hreach x).symm.trans (hreach y)
    rintro ⟨j | ⟨b, z⟩, hw⟩
    · rcases eq_or_ne j₀ j with rfl | hne
      · exact Reachable.rfl
      · exact (induce_adj.mpr (gluedMatchingGraph_adj_base_base j₀ j |>.mpr hne)).reachable
    · obtain ⟨x, hx⟩ := gluedMatchingBranchEmb_surj_branch hℓ b z
      let emb := gluedMatchingBranchEmb k hℓ b
      have hvr := (hP.isVertexReachable (Sum.inl (⟨0, hℓ⟩, j₀)) x).map emb.toHom emb.injective
      have h0 : emb.toHom (Sum.inl (⟨0, hℓ⟩, j₀)) = Sum.inl j₀ :=
        gluedMatchingBranchEmb_tail k hℓ b j₀
      have hx' : emb.toHom x = Sum.inr (b, z) := hx
      rw [h0, hx'] at hvr; exact isVertexReachable_def.mp hvr hs hj₀ hw

/-- For all `1 ≤ k` and `1 ≤ ℓ`, `gluedMatchingGraph k ℓ` is connected. -/
theorem connected_gluedMatchingGraph {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (gluedMatchingGraph k ℓ).Connected :=
  (isVertexConnected_gluedMatchingGraph hk hℓ).connected (by positivity)

private theorem exists_baseCliquePath {k : ℕ} (hk : 1 ≤ k) (ℓ : ℕ) :
    ∀ (m : ℕ) (hm : m < k),
      ∃ Q : (gluedMatchingGraph k ℓ).Walk (Sum.inl ⟨m, hm⟩) (Sum.inl ⟨0, hk⟩),
        Q.IsPath ∧ ∀ i (hi : i < k), (Sum.inl ⟨i, hi⟩ : GluedVert k ℓ) ∈ Q.support ↔ i ≤ m := by
  intro m; induction m with
  | zero =>
    intro _; refine ⟨Walk.nil, Walk.IsPath.nil, fun i hi ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_singleton, Sum.inl.injEq, Fin.ext_iff]; omega
  | succ m ih =>
    intro hm; have hm' : m < k := Nat.lt_of_succ_lt hm; obtain ⟨Q, hQpath, hQsupp⟩ := ih hm'
    have hadj : (gluedMatchingGraph k ℓ).Adj (Sum.inl ⟨m + 1, hm⟩) (Sum.inl ⟨m, hm'⟩) := by
      simp [Fin.ext_iff]
    have hnot : (Sum.inl ⟨m + 1, hm⟩ : GluedVert k ℓ) ∉ Q.support := by
      rw [hQsupp (m + 1) hm]; omega
    refine ⟨Walk.cons hadj Q, (Walk.cons_isPath_iff hadj Q).mpr ⟨hQpath, hnot⟩, fun i hi ↦ ?_⟩
    rw [Walk.support_cons, List.mem_cons, hQsupp i hi]; simp only [Sum.inl.injEq, Fin.ext_iff]
    omega

private def gluedPot (k ℓ : ℕ) : GluedVert k ℓ → ℕ
  | Sum.inl _ => 0 | Sum.inr (_, Sum.inl (s, _)) => s.val + 1 | Sum.inr (_, Sum.inr ()) => ℓ

private theorem gluedPot_step {k ℓ : ℕ} ⦃u v : GluedVert k ℓ⦄
    (huv : (gluedMatchingGraph k ℓ).Adj u v) : gluedPot k ℓ u ≤ gluedPot k ℓ v + 1 := by
  rcases u with _ | ⟨b₁, ⟨_, _⟩ | u₁⟩ <;> rcases v with _ | ⟨b₂, ⟨_, _⟩ | u₂⟩
  · simp [gluedPot]
  · simp [gluedPot]
  · cases u₂; simp [gluedPot]
  · simp only [gluedMatchingGraph_adj_layer_base] at huv; simp only [gluedPot, huv.1, le_rfl]
  · simp only [gluedMatchingGraph_adj_layer_layer] at huv; simp only [gluedPot]
    rcases huv.2 with ⟨rfl, _⟩ | ⟨_, _⟩ <;> omega
  · cases u₂; simp only [gluedPot]; omega
  · cases u₁; simp only [gluedMatchingGraph_adj_apex_base] at huv; simp only [gluedPot, huv, le_rfl]
  · cases u₁; simp only [gluedMatchingGraph_adj_apex_layer] at huv; simp only [gluedPot]; omega
  · cases u₁; cases u₂; exact ((gluedMatchingGraph_adj_apex_apex k ℓ b₁ b₂) huv).elim

private def gluedBranch {k ℓ : ℕ} :
    ↑((Set.range (Sum.inl : Fin k → GluedVert k ℓ))ᶜ) → Fin (k + 2)
  | ⟨Sum.inl j, hx⟩ => (hx ⟨j, rfl⟩).elim | ⟨Sum.inr (b, _), _⟩ => b

private theorem reachable_gluedBranch_induce {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (b : Fin (k + 2)) (z : (Fin (ℓ - 1) × Fin k) ⊕ Unit) :
    (((gluedMatchingGraph k ℓ).induce (Set.range (Sum.inl : Fin k → GluedVert k ℓ))ᶜ).Reachable
      ⟨Sum.inr (b, Sum.inr ()), by simp⟩ ⟨Sum.inr (b, z), by simp⟩) := by
  rcases eq_or_lt_of_le hℓ with rfl | hℓ2
  · rcases z with ⟨s, _⟩ | u
    · exact Fin.elim0 s
    · cases u; exact Reachable.rfl
  · have hconn' := connected_matchingChainGraph hk (by omega : 1 ≤ ℓ - 1)
    let hom : matchingChainGraph k (ℓ - 1) →g
        (gluedMatchingGraph k ℓ).induce (Set.range (Sum.inl : Fin k → GluedVert k ℓ))ᶜ :=
      { toFun := fun w ↦ ⟨Sum.inr (b, w), by simp⟩
        map_rel' := fun {x y} h ↦ by
          rcases x with ⟨_, _⟩ | u₁ <;> rcases y with ⟨_, _⟩ | u₂
          · simpa using h
          · cases u₂; simpa using h
          · cases u₁; simpa using h
          · cases u₁; cases u₂; simp at h }
    exact (hconn' (Sum.inr ()) z).map hom

/-- For all `1 ≤ k` and `1 ≤ ℓ`, $H^k_\ell$ has exact path eccentricity
$\mathrm{pe}(H^k_\ell) = \ell$. -/
theorem pathEccent_gluedMatchingGraph {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    pathEccent (gluedMatchingGraph k ℓ) = ℓ := by
  have hconn := connected_gluedMatchingGraph hk hℓ
  have : Nonempty (GluedVert k ℓ) := hconn.nonempty
  apply le_antisymm
  · rw [pathEccent_le_iff]
    obtain ⟨Q, hQpath, hQsupp⟩ := exists_baseCliquePath hk ℓ (k - 1) (by omega)
    refine ⟨Sum.inl ⟨k - 1, by omega⟩, Sum.inl ⟨0, hk⟩, Q, hQpath,
      walkEccent_le_iff_exists_mem.mpr ?_⟩
    rintro (j | ⟨b, z⟩)
    · exact ⟨Sum.inl j, (hQsupp j.val j.isLt).mpr (by omega), by simp⟩
    · obtain ⟨x, hx⟩ := gluedMatchingBranchEmb_surj_branch hℓ b z
      let emb := gluedMatchingBranchEmb k hℓ b
      obtain ⟨W, hWlen⟩ := (connected_matchingChainGraph hk hℓ).exists_walk_length_eq_dist
        x (Sum.inl (⟨0, hℓ⟩, ⟨0, hk⟩))
      have h0 : emb.toHom (Sum.inl (⟨0, hℓ⟩, ⟨0, hk⟩)) = Sum.inl ⟨0, hk⟩ :=
        gluedMatchingBranchEmb_tail k hℓ b ⟨0, hk⟩
      have hlen : ((W.map emb.toHom).copy hx h0).length =
          (matchingChainGraph k ℓ).dist x (Sum.inl (⟨0, hℓ⟩, ⟨0, hk⟩)) := by
        rw [Walk.length_copy, Walk.length_map, hWlen]
      have hdist_le : (gluedMatchingGraph k ℓ).dist (Sum.inr (b, z)) (Sum.inl ⟨0, hk⟩) ≤ ℓ :=
        ((gluedMatchingGraph k ℓ).dist_le ((W.map emb.toHom).copy hx h0)).trans
          (hlen.le.trans (dist_matchingChainGraph_le hℓ _ _))
      exact ⟨Sum.inl ⟨0, hk⟩, Q.end_mem_support, hdist_le⟩
  · let S : Set (GluedVert k ℓ) := Set.range Sum.inl
    have hS_nonempty : S.Nonempty := ⟨Sum.inl ⟨0, hk⟩, ⟨0, hk⟩, rfl⟩
    let rep : Fin (k + 2) → ↑Sᶜ := fun b ↦ ⟨Sum.inr (b, Sum.inr ()), by simp [S]⟩
    let hequiv : ((gluedMatchingGraph k ℓ).induce Sᶜ).ConnectedComponent ≃ Fin (k + 2) :=
      connectedComponentEquivOfSection gluedBranch rep (fun _ ↦ rfl)
        (fun ⟨u, hu⟩ ⟨v, hv⟩ hxy ↦ by
          rcases u with j₁ | ⟨b₁, z₁⟩
          · exact (hu ⟨j₁, rfl⟩).elim
          · rcases v with j₂ | ⟨b₂, z₂⟩
            · exact (hv ⟨j₂, rfl⟩).elim
            · rcases z₁ with ⟨s₁, j₁⟩ | u₁ <;> rcases z₂ with ⟨s₂, j₂⟩ | u₂
              · exact ((gluedMatchingGraph_adj_layer_layer b₁ b₂ s₁ s₂ j₁ j₂).mp hxy).1
              · cases u₂; exact ((gluedMatchingGraph_adj_layer_apex b₁ b₂ s₁ j₁).mp hxy).1
              · cases u₁; exact ((gluedMatchingGraph_adj_apex_layer b₁ b₂ s₂ j₂).mp hxy).1
              · cases u₁; cases u₂; exact ((gluedMatchingGraph_adj_apex_apex k ℓ b₁ b₂) hxy).elim)
        (fun ⟨u, hu⟩ ↦ by
          rcases u with j | ⟨b, z⟩
          · exact (hu ⟨j, rfl⟩).elim
          · exact reachable_gluedBranch_induce hk hℓ b z)
    have hcard_S : S.ncard = k := by
      rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
    have hcard_comp : Nat.card ((gluedMatchingGraph k ℓ).induce Sᶜ).ConnectedComponent = k + 2 := by
      simpa using Nat.card_congr hequiv
    refine le_pathEccent_of_forall_compEccent (S := S) hconn (by omega) fun C ↦ ?_
    rw [le_compEccent_iff]
    let apex : ↑Sᶜ := rep (hequiv C)
    have hapex_mem : apex ∈ C.supp :=
      (ConnectedComponent.mem_supp_iff _ _).mpr (hequiv.symm_apply_apply C)
    refine ⟨apex, hapex_mem, (le_distToSet_iff hS_nonempty).mpr fun v hv ↦ ?_⟩
    rcases hv with ⟨j, rfl⟩
    obtain ⟨W, hWlen⟩ := hconn.exists_walk_length_eq_dist apex.1 (Sum.inl j)
    have hpot := pot_le_add_length gluedPot_step W
    simp only [gluedPot, apex, rep] at hpot; omega

/-- For all `1 ≤ k` and `1 ≤ ℓ`, $\mathrm{pe}(H^k_\ell) = \mathrm{diam}(P^k_\ell)$. -/
theorem pathEccent_gluedMatchingGraph_eq_diam {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    pathEccent (gluedMatchingGraph k ℓ) = (matchingChainGraph k ℓ).diam := by
  rw [pathEccent_gluedMatchingGraph hk hℓ, diam_matchingChainGraph hk hℓ]

end MatchingChainAndGlued

/-! ### 5. Tightness Regime Analysis of $H^k_\ell$ -/

section GluedTightnessAnalysis

/-- Lower half of the tightness sandwich: $\ell \le \frac{|V(H^k_\ell)| + k}{3k + 2}$
(`2 ≤ k`, `1 ≤ ℓ`). -/
theorem gluedMatchingGraph_bound_ge {k ℓ : ℕ} (hk2 : 2 ≤ k) (hℓ : 1 ≤ ℓ) :
    (ℓ : ℝ) ≤ (Nat.card (Fin k ⊕ (Fin (k + 2) × ((Fin (ℓ - 1) × Fin k) ⊕ Unit))) + k : ℝ) /
      (3 * k + 2) := by
  have hk1 : 1 ≤ k := by omega
  have h := thm_kConnected_pathEccent_bound (isVertexConnected_gluedMatchingGraph hk1 hℓ) hk2
  rwa [pathEccent_gluedMatchingGraph hk1 hℓ] at h

/-- Equivalence between $\frac{|V(H^k_\ell)| + k}{3k + 2} < \ell + 1$ and
$\ell k + 2(\ell + k) - (\ell - 1)k^2 > 0$ (`1 ≤ ℓ`). -/
theorem gluedMatchingGraph_tight_iff {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ((Nat.card (Fin k ⊕ (Fin (k + 2) × ((Fin (ℓ - 1) × Fin k) ⊕ Unit))) + k : ℝ) /
        (3 * k + 2) < (ℓ + 1 : ℝ)) ↔
      (ℓ : ℤ) * k + 2 * (ℓ + k) - (ℓ - 1) * k ^ 2 > 0 := by
  rw [natCard_gluedMatchingGraph, div_lt_iff₀ (by positivity)]
  have hcast_r : (((k + 2) * k * (ℓ - 1) + 2 * k + 2 : ℕ) : ℝ) + k =
      ((k : ℝ) + 2) * k * ((ℓ : ℝ) - 1) + 3 * k + 2 := by push_cast [Nat.cast_sub hℓ]; ring
  rw [hcast_r]
  have hdiff_r : ((ℓ : ℝ) + 1) * (3 * k + 2) -
      (((k : ℝ) + 2) * k * ((ℓ : ℝ) - 1) + 3 * k + 2) =
      ((ℓ : ℤ) * k + 2 * (ℓ + k) - (ℓ - 1) * k ^ 2 : ℤ) := by push_cast; ring
  constructor
  · intro hlt
    have hpos_r : (0 : ℝ) < ((ℓ : ℤ) * k + 2 * (ℓ + k) - (ℓ - 1) * k ^ 2 : ℤ) := by linarith
    exact_mod_cast hpos_r
  · intro hpos_z
    have hpos_r : (0 : ℝ) < ((ℓ : ℤ) * k + 2 * (ℓ + k) - (ℓ - 1) * k ^ 2 : ℤ) := by
      exact_mod_cast hpos_z
    linarith

/-- Floor-division tightness equivalence for $H^k_\ell$ (`2 ≤ k`, `1 ≤ ℓ`). -/
theorem gluedMatchingGraph_div_eq_iff {k ℓ : ℕ} (hk2 : 2 ≤ k) (hℓ : 1 ≤ ℓ) :
    (Nat.card (Fin k ⊕ (Fin (k + 2) × ((Fin (ℓ - 1) × Fin k) ⊕ Unit))) + k) / (3 * k + 2) = ℓ ↔
      (ℓ : ℤ) * k + 2 * (ℓ + k) - (ℓ - 1) * k ^ 2 > 0 := by
  let N := Nat.card (GluedVert k ℓ) + k
  have hk1 : 1 ≤ k := by omega
  have hge_mul : ℓ * (3 * k + 2) ≤ N := by
    have h := thm_kConnected_pathEccent_bound_nat
      (isVertexConnected_gluedMatchingGraph hk1 hℓ) hk2
    rwa [pathEccent_gluedMatchingGraph hk1 hℓ, Nat.mul_comm] at h
  have hle_div : ℓ ≤ N / (3 * k + 2) := (Nat.le_div_iff_mul_le (by positivity)).mpr hge_mul
  have hdiv_eq : N / (3 * k + 2) = ℓ ↔ N < (ℓ + 1) * (3 * k + 2) := by
    rw [le_antisymm_iff, and_iff_left hle_div, ← Nat.lt_succ_iff,
      Nat.div_lt_iff_lt_mul (by positivity)]
  rw [hdiv_eq, ← gluedMatchingGraph_tight_iff hℓ, div_lt_iff₀ (by positivity),
    ← Nat.cast_lt (α := ℝ)]
  dsimp only [N]; push_cast; rfl

/-- At `k = 3` (`1 ≤ ℓ`), $\ell k + 2(\ell + k) - (\ell - 1)k^2 > 0$ iff $\ell \in \{1, 2, 3\}$. -/
theorem gluedMatchingGraph_final_ineq_k_eq_three {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ((ℓ : ℤ) * 3 + 2 * (ℓ + 3) - (ℓ - 1) * 3 ^ 2 > 0) ↔ ℓ ∈ ({1, 2, 3} : Set ℕ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- At `k = 4` (`1 ≤ ℓ`), $\ell k + 2(\ell + k) - (\ell - 1)k^2 > 0$ iff $\ell \in \{1, 2\}$. -/
theorem gluedMatchingGraph_final_ineq_k_eq_four {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ((ℓ : ℤ) * 4 + 2 * (ℓ + 4) - (ℓ - 1) * 4 ^ 2 > 0) ↔ ℓ ∈ ({1, 2} : Set ℕ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- For `5 ≤ k` and `1 ≤ ℓ`, $\ell k + 2(\ell + k) - (\ell - 1)k^2 > 0$ holds iff $\ell = 1$. -/
theorem gluedMatchingGraph_final_ineq_five_le_k {k ℓ : ℕ} (hk5 : 5 ≤ k) (hℓ : 1 ≤ ℓ) :
    ((ℓ : ℤ) * k + 2 * (ℓ + k) - (ℓ - 1) * k ^ 2 > 0) ↔ ℓ = 1 := by
  constructor
  · intro hpos; by_contra hne
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk5
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ ℓ)
    have hid :
        ((2 + d : ℕ) : ℤ) * ((5 + m : ℕ) : ℤ) + 2 * (((2 + d : ℕ) : ℤ) + ((5 + m : ℕ) : ℤ)) -
          (((2 + d : ℕ) : ℤ) - 1) * ((5 + m : ℕ) : ℤ) ^ 2 =
        -(((d : ℤ) * (m : ℤ) ^ 2 + 9 * (d : ℤ) * (m : ℤ) + 18 * (d : ℤ) +
            (m : ℤ) ^ 2 + 6 * (m : ℤ) + 1)) := by push_cast; ring
    rw [hid] at hpos
    have hnonneg : (0 : ℤ) ≤ (d : ℤ) * (m : ℤ) ^ 2 + 9 * (d : ℤ) * (m : ℤ) + 18 * (d : ℤ) +
        (m : ℤ) ^ 2 + 6 * (m : ℤ) := by positivity
    omega
  · rintro rfl; simp only [Nat.cast_one, sub_self, zero_mul, sub_zero]; omega

/-- Negative regime for $H^3_\ell$: when `4 ≤ ℓ`, the floor upper bound is not tight. -/
theorem gluedMatchingGraph_not_tight_three_of_four_le {ℓ : ℕ} (hℓ4 : 4 ≤ ℓ) :
    (Nat.card (Fin 3 ⊕ (Fin (3 + 2) × ((Fin (ℓ - 1) × Fin 3) ⊕ Unit))) + 3) / (3 * 3 + 2) ≠
      pathEccent (gluedMatchingGraph 3 ℓ) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  rw [ne_eq, pathEccent_gluedMatchingGraph (by decide) hℓ1,
    gluedMatchingGraph_div_eq_iff (by decide) hℓ1]; norm_num; omega

/-- Negative regime for $H^4_\ell$: when `3 ≤ ℓ`, the floor upper bound is not tight. -/
theorem gluedMatchingGraph_not_tight_four_of_three_le {ℓ : ℕ} (hℓ3 : 3 ≤ ℓ) :
    (Nat.card (Fin 4 ⊕ (Fin (4 + 2) × ((Fin (ℓ - 1) × Fin 4) ⊕ Unit))) + 4) / (3 * 4 + 2) ≠
      pathEccent (gluedMatchingGraph 4 ℓ) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  rw [ne_eq, pathEccent_gluedMatchingGraph (by decide) hℓ1,
    gluedMatchingGraph_div_eq_iff (by decide) hℓ1]; norm_num; omega

/-- Negative regime for $H^k_\ell$ (`5 ≤ k`): when `2 ≤ ℓ`, the floor upper bound is not tight. -/
theorem gluedMatchingGraph_not_tight_five_le_of_two_le {k ℓ : ℕ} (hk5 : 5 ≤ k) (hℓ2 : 2 ≤ ℓ) :
    (Nat.card (Fin k ⊕ (Fin (k + 2) × ((Fin (ℓ - 1) × Fin k) ⊕ Unit))) + k) / (3 * k + 2) ≠
      pathEccent (gluedMatchingGraph k ℓ) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  rw [ne_eq, pathEccent_gluedMatchingGraph (by omega) hℓ1,
    gluedMatchingGraph_div_eq_iff (by omega) hℓ1,
    gluedMatchingGraph_final_ineq_five_le_k hk5 hℓ1]; omega

/-- Complete classification of the tightness cases of $H^k_\ell$ for `3 ≤ k` and `1 ≤ ℓ`. -/
theorem gluedMatchingGraph_tight_cases_iff {k ℓ : ℕ} (hk3 : 3 ≤ k) (hℓ : 1 ≤ ℓ) :
    (Nat.card (Fin k ⊕ (Fin (k + 2) × ((Fin (ℓ - 1) × Fin k) ⊕ Unit))) + k) / (3 * k + 2) =
        pathEccent (gluedMatchingGraph k ℓ) ↔
      (k = 3 ∧ ℓ ∈ ({1, 2, 3} : Set ℕ)) ∨ (k = 4 ∧ ℓ ∈ ({1, 2} : Set ℕ)) ∨ (5 ≤ k ∧ ℓ = 1) := by
  rw [pathEccent_gluedMatchingGraph (by omega) hℓ, gluedMatchingGraph_div_eq_iff (by omega) hℓ]
  rcases eq_or_lt_of_le hk3 with rfl | hk4
  · norm_num; omega
  · rcases eq_or_lt_of_le (by omega : 4 ≤ k) with rfl | hk5
    · norm_num; omega
    · have hk5' : 5 ≤ k := by omega
      have hne3 : k ≠ 3 := by omega
      have hne4 : k ≠ 4 := by omega
      rw [gluedMatchingGraph_final_ineq_five_le_k hk5' hℓ]; simp [hne3, hne4, hk5']

/-- Existential tightness summary for `3 ≤ k` and `1 ≤ ℓ`: in each tight regime
$(k = 3, \ell \in \{1, 2, 3\})$, $(k = 4, \ell \in \{1, 2\})$, and $(k \ge 5, \ell = 1)$, there
exists a finite $k$-connected graph `G` with
$\mathrm{pe}(G) = \ell = \lfloor(n+k)/(3k+2)\rfloor$. -/
theorem exists_kConnected_tight_cases {k ℓ : ℕ} (hk3 : 3 ≤ k) (hℓ : 1 ≤ ℓ)
    (hcase : (k = 3 ∧ ℓ ∈ ({1, 2, 3} : Set ℕ)) ∨
      (k = 4 ∧ ℓ ∈ ({1, 2} : Set ℕ)) ∨ (5 ≤ k ∧ ℓ = 1)) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.IsVertexConnected k ∧ pathEccent G = ℓ ∧
        (Nat.card V + k) / (3 * k + 2) = ℓ ∧
        (ℓ : ℝ) ≤ (Nat.card V + k : ℝ) / (3 * k + 2) ∧
        (Nat.card V + k : ℝ) / (3 * k + 2) < (ℓ + 1 : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hpe := pathEccent_gluedMatchingGraph hk1 hℓ
  have hdiv := (gluedMatchingGraph_tight_cases_iff hk3 hℓ).mpr hcase
  rw [hpe] at hdiv
  have hlt := (gluedMatchingGraph_tight_iff hℓ).mpr ((gluedMatchingGraph_div_eq_iff hk2 hℓ).mp hdiv)
  exact ⟨GluedVert k ℓ, inferInstance, gluedMatchingGraph k ℓ,
    isVertexConnected_gluedMatchingGraph hk1 hℓ, hpe, hdiv,
    gluedMatchingGraph_bound_ge hk2 hℓ, hlt⟩

end GluedTightnessAnalysis

end Papers.arxiv_2202_02599
