module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Y. Chen, "An Improved A* Search
   Algorithm for Road Networks Using New Heuristic Estimation", arXiv:2208.00312,
   https://arxiv.org/abs/2208.00312. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00312.DijkstraAndAStar

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Theory of the `k`-Step Look-Ahead Heuristic and Sharp Optimality Repairs

Formalizes Section 4.4 of `arXiv:2208.00312` (`main.tex:238-291`), including Algorithm 3
(`2-step Look-ahead`, `main.tex:255-288`), dominance over direct Euclidean distance
(`main.tex:290`), monotonicity in `k` and exactness for `k ≥ |V| - 1`, sharp repaired
admissibility (`X = ∅`), `k = 1` consistency and Algorithm 2 optimality, and A* with node
reopening guaranteeing optimality for all `k ∈ ℕ` (`X = ∅`).

## Main definitions

* `twoStepLookAhead`: explicit formalization of Algorithm 3 (`main.tex:255-288`).
* `AStarReopenState`, `AStarReopenState.init`, `relaxAStarReopen`, `AStarReopenStep`,
  `AStarReopenTrace`, `AStarReopenInv`: A* with node reopening (removing the visited-neighbor
  skip of Algorithm 2 lines 218–220 so admissible inconsistent heuristics remain optimal).

## Main results

* `lookAhead_zero_eq`, `lookAhead_one_eq`, `twoStepLookAhead_eq_lookAhead_two`: exact
  specializations for `k = 0` (`main.tex:385`), `k = 1` (`main.tex:244`), and Algorithm 3
  (`k = 2`, `main.tex:255-288`).
* `le_lookAhead_of_isConsistent`, `euclidean_le_lookAhead`, `lookAhead_empty_mono_steps`:
  dominance over Euclidean distance (`main.tex:290`) and monotonicity in `k`.
* `lookAhead_le_optDist_of_exists_avoiding`, `isAdmissible_lookAhead_empty`,
  `lookAhead_empty_eq_optDist_of_card_le`: sharp repaired admissibility and exactness.
* `isConsistent_lookAhead_one_empty`, `astar_lookAhead_one_empty_optimal`: `k = 1` (`X = ∅`)
  consistency and Algorithm 2 optimality without reopening.
* `astarReopen_optimal_at_target`, `astarReopen_terminates`,
  `astarReopen_lookAhead_empty_optimal`: optimality and termination of A* with node reopening
  for every admissible heuristic and every `k`-step look-ahead heuristic (`X = ∅`).
-/

open scoped ENNReal NNReal

public section

namespace Papers.arxiv_2208_00312

section LookAheadTheory

variable {V : Type*}

/-! ### Path-Cutting and Composition Helpers -/

private theorem cutPath_score_eq {G : WeightedDigraph V} {h₀ : V → ℝ≥0∞}
    {t a b u : G.Vertex} {p : Quiver.Path a b} {q : Quiver.Path a u}
    (h : G.cutPath t p = ⟨u, q⟩) :
    G.pathCost (G.cutPath t p).2 + h₀ (G.cutPath t p).1.val = G.pathCost q + h₀ u.val := by
  rw [h]

private theorem avoidsTail_comp_left {G : WeightedDigraph V} {X : Set V}
    {a b c : G.Vertex} {p₁ : Quiver.Path a b} {p₂ : Quiver.Path b c}
    (h : G.AvoidsTail X (p₁.comp p₂)) : G.AvoidsTail X p₁ := by
  induction p₂ with
  | nil => exact h
  | cons q e ih =>
    rw [Quiver.Path.comp_cons] at h
    exact ih ((G.avoidsTail_cons_iff (p₁.comp q) e).mp h).1

private theorem optDist_le_pathCost_of_end_eq {G : WeightedDigraph V} {a b : G.Vertex}
    (p : Quiver.Path a b) {t : V} (hb : b = ⟨t⟩) :
    G.optDist a.val t ≤ G.pathCost p := by
  subst hb
  exact G.optDist_le_pathCost p

private theorem cutPath_comp_of_mem (G : WeightedDigraph V) {t a b c : G.Vertex}
    (p₁ : Quiver.Path a b) (p₂ : Quiver.Path b c) (ht : t ∈ p₁.vertices) :
    G.cutPath t (p₁.comp p₂) = G.cutPath t p₁ := by
  induction p₂ with
  | nil => rfl
  | cons q e ih =>
    rw [Quiver.Path.comp_cons]
    have ht' : t ∈ (p₁.comp q).vertices := by
      rw [Quiver.Path.vertices_comp, List.mem_append]
      have hsplit : t ∈ p₁.vertices.dropLast ++ [b] := by
        rwa [Quiver.Path.dropLast_append_end_eq]
      rcases List.mem_append.mp hsplit with h1 | h2
      · exact Or.inl h1
      · rw [List.mem_singleton] at h2
        rw [h2]
        exact Or.inr (Quiver.Path.start_mem_vertices q)
    rw [G.cutPath_cons_of_mem (p₁.comp q) e ht', ih]

private theorem cutPath_comp_of_notMem (G : WeightedDigraph V) {t a b c : G.Vertex}
    (p₁ : Quiver.Path a b) (p₂ : Quiver.Path b c) (ht : t ∉ p₁.vertices) :
    ∃ (r : Quiver.Path b (G.cutPath t (p₁.comp p₂)).1),
      (G.cutPath t (p₁.comp p₂)).2 = p₁.comp r := by
  induction p₂ with
  | nil =>
    rw [Quiver.Path.comp_nil, G.cutPath_eq_self_of_notMem p₁ ht]
    exact ⟨.nil, rfl⟩
  | @cons x y q e ih =>
    by_cases htq : t ∈ (p₁.comp q).vertices
    · obtain ⟨r, hr⟩ := ih
      rw [Quiver.Path.comp_cons, G.cutPath_cons_of_mem (p₁.comp q) e htq]
      exact ⟨r, hr⟩
    · rw [Quiver.Path.comp_cons, G.cutPath_cons_of_notMem (p₁.comp q) e htq]
      exact ⟨q.cons e, rfl⟩

/-! ### Specializations: Target, `k = 0`, `k = 1`, and Algorithm 3 (`k = 2`) -/

/-- At the target node `t`, `lookAhead` evaluates to `0` whenever `h₀ t = 0`
(`main.tex:263-264`). -/
@[simp]
theorem lookAhead_self (G : WeightedDigraph V) {h₀ : V → ℝ≥0∞} (t : V) (ht : h₀ t = 0)
    (X : Set V) (k : ℕ) :
    G.lookAhead h₀ X k t t = 0 := by
  apply le_antisymm _ zero_le
  have hle := G.lookAhead_le h₀ (X := X) (k := k) (t := t) (n := t)
    (Quiver.Path.nil : Quiver.Path (⟨t⟩ : G.Vertex) ⟨t⟩)
    (by simp [Quiver.Path.vertices_nil]) (G.avoidsTail_nil X ⟨t⟩) (Or.inr ⟨Nat.zero_le k, rfl⟩)
  rw [cutPath_score_eq (G.cutPath_nil ⟨t⟩ ⟨t⟩), G.pathCost_nil, zero_add, ht] at hle
  exact hle

/-- The `0`-step look-ahead heuristic coincides with the base heuristic `h₀` (standard A*,
`main.tex:385`). -/
@[simp]
theorem lookAhead_zero_eq (G : WeightedDigraph V) (h₀ : V → ℝ≥0∞) (X : Set V) (t n : V) :
    G.lookAhead h₀ X 0 t n = h₀ n := by
  apply le_antisymm
  · have hle := G.lookAhead_le h₀ (X := X) (k := 0) (t := t) (n := n)
      (Quiver.Path.nil : Quiver.Path (⟨n⟩ : G.Vertex) ⟨n⟩)
      (by simp [Quiver.Path.vertices_nil]) (G.avoidsTail_nil X ⟨n⟩) (Or.inl rfl)
    rw [cutPath_score_eq (G.cutPath_nil ⟨t⟩ ⟨n⟩), G.pathCost_nil, zero_add] at hle
    exact hle
  · refine G.le_lookAhead h₀ fun v p _ _ hterm => ?_
    have hlen : p.length = 0 := by
      rcases hterm with h0 | ⟨h0, _⟩
      · exact h0
      · exact Nat.eq_zero_of_le_zero h0
    obtain rfl := Quiver.Path.eq_of_length_zero p hlen
    obtain rfl := Quiver.Path.eq_nil_of_length_zero p hlen
    rw [cutPath_score_eq (G.cutPath_nil ⟨t⟩ ⟨n⟩), G.pathCost_nil, zero_add]

/-- The `1`-step look-ahead heuristic for `n ≠ t` matches `min_{n' ∉ X} (c(n, n') + h₀(n'))`
over unvisited neighbors `n' ≠ n` (`main.tex:244`). -/
theorem lookAhead_one_eq (G : WeightedDigraph V) {h₀ : V → ℝ≥0∞} (X : Set V) {t n : V}
    (hne : n ≠ t) :
    G.lookAhead h₀ X 1 t n =
      ⨅ (n₁ : V) (_ : n₁ ≠ n) (_ : n₁ ∉ X) (c : ℝ≥0) (_ : G.weight n n₁ = some c),
        (c : ℝ≥0∞) + h₀ n₁ := by
  apply le_antisymm
  · refine le_iInf fun n₁ => le_iInf fun hn₁ => le_iInf fun hX₁ =>
      le_iInf fun c => le_iInf fun hw => ?_
    let e : (⟨n⟩ : G.Vertex) ⟶ ⟨n₁⟩ := ⟨c, hw⟩
    have hnodup : e.toPath.vertices.Nodup := by
      rw [Quiver.Path.vertices_toPath]
      simp [WeightedDigraph.Vertex.ext_iff, hn₁.symm]
    have hav : G.AvoidsTail X e.toPath := by
      intro w hw'
      rw [Quiver.Path.vertices_toPath_tail, List.mem_singleton] at hw'
      rw [hw']
      exact hX₁
    have hcut : G.cutPath ⟨t⟩ e.toPath = ⟨⟨n₁⟩, e.toPath⟩ := by
      refine G.cutPath_cons_of_notMem Quiver.Path.nil e ?_
      simp [Quiver.Path.vertices_nil, WeightedDigraph.Vertex.ext_iff, hne.symm]
    have hle := G.lookAhead_le h₀ (X := X) (k := 1) (t := t) (n := n)
      e.toPath hnodup hav (Or.inl rfl)
    rw [cutPath_score_eq hcut, G.pathCost_toPath] at hle
    exact hle
  · refine G.le_lookAhead h₀ fun v p hnodup hav hterm => ?_
    cases p with
    | nil =>
      rcases hterm with h1 | ⟨_, hnt⟩
      · exact absurd h1 (by simp)
      · exact absurd hnt hne
    | @cons mid _ p' e =>
      cases p' with
      | nil =>
        have hvn : v.val ≠ n := by
          rw [Quiver.Path.vertices_cons, Quiver.Path.vertices_nil] at hnodup
          simp only [List.concat_eq_append, List.cons_append, List.nil_append, List.nodup_cons,
            List.mem_singleton, List.nodup_nil, and_true] at hnodup
          intro heq
          exact hnodup.1 (WeightedDigraph.Vertex.ext heq.symm)
        have hvX : v.val ∉ X := (G.avoidsTail_cons_iff Quiver.Path.nil e |>.mp hav).2
        have hcut : G.cutPath ⟨t⟩ (Quiver.Path.nil.cons e) = ⟨v, Quiver.Path.nil.cons e⟩ := by
          refine G.cutPath_cons_of_notMem Quiver.Path.nil e ?_
          simp [Quiver.Path.vertices_nil, WeightedDigraph.Vertex.ext_iff, hne.symm]
        rw [cutPath_score_eq hcut]
        refine iInf_le_of_le v.val (iInf_le_of_le hvn (iInf_le_of_le hvX
          (iInf_le_of_le e.1 (iInf_le_of_le e.2 ?_))))
        rw [G.pathCost_cons_coe, G.pathCost_nil, zero_add]
      | cons p'' e' =>
        have hlen : (p''.cons e' |>.cons e).length ≤ 1 := by
          rcases hterm with h1 | ⟨h1, _⟩
          · exact h1.le
          · exact h1
        simp at hlen

/-- Algorithm 3 (`2-step Look-ahead(G, n, t)`, `main.tex:255-288`): returns `0` if `n = t`,
and otherwise minimizes over unvisited neighbors `n₁ ≠ n` either `c(n, n₁)` (if `n₁ = t`)
or `c(n, n₁) + c(n₁, n₂) + h₀(n₂)` over unvisited `n₂ ∉ {n, n₁}` adjacent to `n₁`. -/
noncomputable def twoStepLookAhead (G : WeightedDigraph V) (h₀ : V → ℝ≥0∞)
    (X : Set V) (t n : V) : ℝ≥0∞ :=
  let _ := Classical.propDecidable (n = t)
  if n = t then 0
  else
    ⨅ (n₁ : V) (_ : n₁ ≠ n) (_ : n₁ ∉ X) (c₁ : ℝ≥0) (_ : G.weight n n₁ = some c₁),
      let _ := Classical.propDecidable (n₁ = t)
      if n₁ = t then (c₁ : ℝ≥0∞)
      else
        ⨅ (n₂ : V) (_ : n₂ ≠ n) (_ : n₂ ≠ n₁) (_ : n₂ ∉ X)
          (c₂ : ℝ≥0) (_ : G.weight n₁ n₂ = some c₂),
          (c₁ : ℝ≥0∞) + (c₂ : ℝ≥0∞) + h₀ n₂

/-- Algorithm 3 returns `0` when evaluated at the target node `t` (`main.tex:263-264`). -/
@[simp]
theorem twoStepLookAhead_self (G : WeightedDigraph V) (h₀ : V → ℝ≥0∞) (X : Set V) (t : V) :
    twoStepLookAhead G h₀ X t t = 0 := by
  simp only [twoStepLookAhead, ↓reduceIte]

/-- Upper bound for Algorithm 3 via a direct unvisited edge `(n, t)` (`main.tex:267-273`). -/
theorem twoStepLookAhead_le_direct (G : WeightedDigraph V) (h₀ : V → ℝ≥0∞)
    {X : Set V} {t n : V} (hnt : n ≠ t) (htX : t ∉ X) {c₁ : ℝ≥0} (hw : G.weight n t = some c₁) :
    twoStepLookAhead G h₀ X t n ≤ (c₁ : ℝ≥0∞) := by
  simp only [twoStepLookAhead, hnt, ↓reduceIte]
  refine iInf_le_of_le t (iInf_le_of_le hnt.symm (iInf_le_of_le htX
    (iInf_le_of_le c₁ (iInf_le_of_le hw ?_))))
  simp only [↓reduceIte, le_rfl]

/-- Upper bound for Algorithm 3 via a two-step unvisited path `n → n₁ → n₂`
(`main.tex:274-286`). -/
theorem twoStepLookAhead_le_two_step (G : WeightedDigraph V) (h₀ : V → ℝ≥0∞)
    {X : Set V} {t n n₁ n₂ : V} (hnt : n ≠ t) (hn₁ : n₁ ≠ n) (hn₁t : n₁ ≠ t) (hX₁ : n₁ ∉ X)
    {c₁ : ℝ≥0} (hw₁ : G.weight n n₁ = some c₁)
    (hn₂n : n₂ ≠ n) (hn₂n₁ : n₂ ≠ n₁) (hX₂ : n₂ ∉ X)
    {c₂ : ℝ≥0} (hw₂ : G.weight n₁ n₂ = some c₂) :
    twoStepLookAhead G h₀ X t n ≤ (c₁ : ℝ≥0∞) + (c₂ : ℝ≥0∞) + h₀ n₂ := by
  simp only [twoStepLookAhead, hnt, ↓reduceIte]
  refine iInf_le_of_le n₁ (iInf_le_of_le hn₁ (iInf_le_of_le hX₁
    (iInf_le_of_le c₁ (iInf_le_of_le hw₁ ?_))))
  simp only [hn₁t, ↓reduceIte]
  exact iInf_le_of_le n₂ (iInf_le_of_le hn₂n (iInf_le_of_le hn₂n₁
    (iInf_le_of_le hX₂ (iInf_le_of_le c₂ (iInf_le_of_le hw₂ le_rfl)))))

/-- Lower bound characterization for Algorithm 3 at a non-target node `n ≠ t`
(`main.tex:255-288`). -/
theorem le_twoStepLookAhead (G : WeightedDigraph V) (h₀ : V → ℝ≥0∞)
    {X : Set V} {t n : V} {a : ℝ≥0∞} (hnt : n ≠ t)
    (hdirect : ∀ c₁ : ℝ≥0, t ∉ X → G.weight n t = some c₁ → a ≤ (c₁ : ℝ≥0∞))
    (hstep : ∀ n₁ : V, n₁ ≠ n → n₁ ≠ t → n₁ ∉ X → ∀ c₁ : ℝ≥0, G.weight n n₁ = some c₁ →
      ∀ n₂ : V, n₂ ≠ n → n₂ ≠ n₁ → n₂ ∉ X → ∀ c₂ : ℝ≥0, G.weight n₁ n₂ = some c₂ →
        a ≤ (c₁ : ℝ≥0∞) + (c₂ : ℝ≥0∞) + h₀ n₂) :
    a ≤ twoStepLookAhead G h₀ X t n := by
  simp only [twoStepLookAhead, hnt, ↓reduceIte]
  refine le_iInf fun n₁ => le_iInf fun hn₁ => le_iInf fun hX₁ =>
    le_iInf fun c₁ => le_iInf fun hw₁ => ?_
  by_cases hn₁t : n₁ = t
  · subst hn₁t
    simp only [↓reduceIte]
    exact hdirect c₁ hX₁ hw₁
  · simp only [hn₁t, ↓reduceIte]
    refine le_iInf fun n₂ => le_iInf fun hn₂n => le_iInf fun hn₂n₁ => le_iInf fun hX₂ =>
      le_iInf fun c₂ => le_iInf fun hw₂ =>
        hstep n₁ hn₁ hn₁t hX₁ c₁ hw₁ n₂ hn₂n hn₂n₁ hX₂ c₂ hw₂

/-- Algorithm 3 (`twoStepLookAhead`, `main.tex:255-288`) computes the exact value of
`G.lookAhead h₀ X 2 t n` whenever `h₀ t = 0`. -/
theorem twoStepLookAhead_eq_lookAhead_two (G : WeightedDigraph V) {h₀ : V → ℝ≥0∞}
    (t : V) (ht : h₀ t = 0) (X : Set V) (n : V) :
    twoStepLookAhead G h₀ X t n = G.lookAhead h₀ X 2 t n := by
  by_cases hnt : n = t
  · subst hnt
    rw [lookAhead_self G n ht X 2]
    simp only [twoStepLookAhead, ↓reduceIte]
  · apply le_antisymm
    · refine G.le_lookAhead h₀ fun v p hnodup hav hterm => ?_
      simp only [twoStepLookAhead, hnt, ↓reduceIte]
      cases p with
      | nil =>
        rcases hterm with h2 | ⟨_, hvt⟩
        · exact absurd h2 (by simp)
        · exact absurd hvt hnt
      | @cons mid _ p' e₁ =>
        cases p' with
        | nil =>
          rcases hterm with h2 | ⟨_, hvt⟩
          · exact absurd h2 (by simp)
          · have hvn : v.val ≠ n := by
              rw [Quiver.Path.vertices_cons, Quiver.Path.vertices_nil] at hnodup
              simp only [List.concat_eq_append, List.cons_append, List.nil_append, List.nodup_cons,
                List.mem_singleton, List.nodup_nil, and_true] at hnodup
              intro heq
              exact hnodup.1 (WeightedDigraph.Vertex.ext heq.symm)
            have hvX : v.val ∉ X := (G.avoidsTail_cons_iff Quiver.Path.nil e₁ |>.mp hav).2
            have hcut : G.cutPath ⟨t⟩ (Quiver.Path.nil.cons e₁) =
                ⟨v, Quiver.Path.nil.cons e₁⟩ := by
              refine G.cutPath_cons_of_notMem Quiver.Path.nil e₁ ?_
              simp [Quiver.Path.vertices_nil, WeightedDigraph.Vertex.ext_iff, Ne.symm hnt]
            rw [cutPath_score_eq hcut]
            refine iInf_le_of_le v.val (iInf_le_of_le hvn (iInf_le_of_le hvX
              (iInf_le_of_le e₁.1 (iInf_le_of_le e₁.2 ?_))))
            rw [G.pathCost_cons_coe, G.pathCost_nil, zero_add]
            simp [hvt, ht]
        | @cons mid₂ _ p'' e₀ =>
          cases p'' with
          | nil =>
            have hverts : ((Quiver.Path.nil.cons e₀).cons e₁).vertices = [⟨n⟩, mid, v] := by
              simp [Quiver.Path.vertices_cons, Quiver.Path.vertices_nil]
            rw [hverts] at hnodup
            simp only [List.nodup_cons, List.mem_cons, not_or,
              List.nodup_nil, and_true] at hnodup
            have hm_ne_n : mid.val ≠ n := fun h => hnodup.1.1 (WeightedDigraph.Vertex.ext h.symm)
            have hv_ne_n : v.val ≠ n := fun h => hnodup.1.2.1 (WeightedDigraph.Vertex.ext h.symm)
            have hv_ne_m : v.val ≠ mid.val :=
              fun h => hnodup.2.1.1 (WeightedDigraph.Vertex.ext h.symm)
            have hav1 := G.avoidsTail_cons_iff (Quiver.Path.nil.cons e₀) e₁ |>.mp hav
            have hvX : v.val ∉ X := hav1.2
            have hmX : mid.val ∉ X := (G.avoidsTail_cons_iff Quiver.Path.nil e₀ |>.mp hav1.1).2
            by_cases hmt : mid.val = t
            · have htmem : (⟨t⟩ : G.Vertex) ∈ (Quiver.Path.nil.cons e₀).vertices := by
                rw [Quiver.Path.mem_vertices_cons]
                exact Or.inr (WeightedDigraph.Vertex.ext hmt.symm)
              have hcut0 : G.cutPath ⟨t⟩ (Quiver.Path.nil.cons e₀) =
                  ⟨mid, Quiver.Path.nil.cons e₀⟩ := by
                refine G.cutPath_cons_of_notMem Quiver.Path.nil e₀ ?_
                simp [Quiver.Path.vertices_nil, WeightedDigraph.Vertex.ext_iff, Ne.symm hnt]
              have hcut : G.cutPath ⟨t⟩ ((Quiver.Path.nil.cons e₀).cons e₁) =
                  ⟨mid, Quiver.Path.nil.cons e₀⟩ := by
                rw [G.cutPath_cons_of_mem _ e₁ htmem, hcut0]
              rw [cutPath_score_eq hcut]
              refine iInf_le_of_le mid.val (iInf_le_of_le hm_ne_n (iInf_le_of_le hmX
                (iInf_le_of_le e₀.1 (iInf_le_of_le e₀.2 ?_))))
              rw [G.pathCost_cons_coe, G.pathCost_nil, zero_add]
              simp [hmt, ht]
            · have htnot : (⟨t⟩ : G.Vertex) ∉ (Quiver.Path.nil.cons e₀).vertices := by
                rw [Quiver.Path.mem_vertices_cons, Quiver.Path.vertices_nil, List.mem_singleton]
                rintro (h | h)
                · exact hnt (congrArg WeightedDigraph.Vertex.val h).symm
                · exact hmt (congrArg WeightedDigraph.Vertex.val h).symm
              have hcut := G.cutPath_cons_of_notMem (Quiver.Path.nil.cons e₀) e₁ htnot
              rw [cutPath_score_eq hcut]
              refine iInf_le_of_le mid.val (iInf_le_of_le hm_ne_n (iInf_le_of_le hmX
                (iInf_le_of_le e₀.1 (iInf_le_of_le e₀.2 ?_))))
              simp only [hmt, ↓reduceIte]
              refine iInf_le_of_le v.val (iInf_le_of_le hv_ne_n (iInf_le_of_le hv_ne_m
                (iInf_le_of_le hvX (iInf_le_of_le e₁.1 (iInf_le_of_le e₁.2 ?_)))))
              rw [G.pathCost_cons_coe, G.pathCost_cons_coe, G.pathCost_nil, zero_add]
          | cons p''' e''' =>
            have hlen : (((p'''.cons e''').cons e₀).cons e₁).length ≤ 2 := by
              rcases hterm with h2 | ⟨h2, _⟩
              · exact h2.le
              · exact h2
            simp at hlen
    · simp only [twoStepLookAhead, hnt, ↓reduceIte]
      refine le_iInf fun n₁ => le_iInf fun hn₁ => le_iInf fun hX₁ =>
        le_iInf fun c₁ => le_iInf fun hw₁ => ?_
      let e₁ : (⟨n⟩ : G.Vertex) ⟶ ⟨n₁⟩ := ⟨c₁, hw₁⟩
      by_cases h₁t : n₁ = t
      · simp only [h₁t, ↓reduceIte]
        have hnodup : e₁.toPath.vertices.Nodup := by
          rw [Quiver.Path.vertices_toPath]
          simp [WeightedDigraph.Vertex.ext_iff, hn₁.symm]
        have hav : G.AvoidsTail X e₁.toPath := by
          intro w hw'
          rw [Quiver.Path.vertices_toPath_tail, List.mem_singleton] at hw'
          rw [hw']
          exact hX₁
        have hcut : G.cutPath ⟨t⟩ e₁.toPath = ⟨⟨n₁⟩, e₁.toPath⟩ := by
          refine G.cutPath_cons_of_notMem Quiver.Path.nil e₁ ?_
          simp [Quiver.Path.vertices_nil, WeightedDigraph.Vertex.ext_iff, Ne.symm hnt]
        have hle := G.lookAhead_le h₀ (X := X) (k := 2) (t := t) (n := n)
          e₁.toPath hnodup hav (Or.inr ⟨by simp, h₁t⟩)
        rw [cutPath_score_eq hcut, G.pathCost_toPath] at hle
        change G.lookAhead h₀ X 2 t n ≤ (c₁ : ℝ≥0∞) + h₀ n₁ at hle
        rw [h₁t, ht, add_zero] at hle
        exact hle
      · simp only [h₁t, ↓reduceIte]
        refine le_iInf fun n₂ => le_iInf fun hn₂n => le_iInf fun hn₂n₁ =>
          le_iInf fun hX₂ => le_iInf fun c₂ => le_iInf fun hw₂ => ?_
        let e₂ : (⟨n₁⟩ : G.Vertex) ⟶ ⟨n₂⟩ := ⟨c₂, hw₂⟩
        let p : Quiver.Path (⟨n⟩ : G.Vertex) ⟨n₂⟩ := e₁.toPath.cons e₂
        have hnodup : p.vertices.Nodup := by
          have hv : p.vertices = [⟨n⟩, ⟨n₁⟩, ⟨n₂⟩] := by
            simp [p, Quiver.Hom.toPath, Quiver.Path.vertices_cons, Quiver.Path.vertices_nil]
          rw [hv]
          simp [WeightedDigraph.Vertex.ext_iff, hn₁.symm, hn₂n.symm, hn₂n₁.symm]
        have hav : G.AvoidsTail X p := by
          rw [G.avoidsTail_cons_iff]
          refine ⟨?_, hX₂⟩
          intro w hw'
          rw [Quiver.Path.vertices_toPath_tail, List.mem_singleton] at hw'
          rw [hw']
          exact hX₁
        have hcut : G.cutPath ⟨t⟩ p = ⟨⟨n₂⟩, p⟩ := by
          refine G.cutPath_cons_of_notMem e₁.toPath e₂ ?_
          rw [Quiver.Path.vertices_toPath]
          simp [WeightedDigraph.Vertex.ext_iff, Ne.symm hnt, Ne.symm h₁t]
        have hle := G.lookAhead_le h₀ (X := X) (k := 2) (t := t) (n := n)
          p hnodup hav (Or.inl rfl)
        rw [cutPath_score_eq hcut] at hle
        rw [show G.pathCost p = (c₁ : ℝ≥0∞) + (c₂ : ℝ≥0∞) by
          simp only [p, G.pathCost_cons_coe, G.pathCost_toPath, e₁, e₂]] at hle
        exact hle

/-! ### Dominance, Monotonicity, and Repaired Admissibility (Section 4.4, `main.tex:290`) -/

/-- For every `k` and every visited set `X`, the `k`-step look-ahead heuristic dominates any
consistent base heuristic `h₀` (`main.tex:290`). -/
theorem le_lookAhead_of_isConsistent {G : WeightedDigraph V} {t : V} {h₀ : V → ℝ≥0∞}
    (hc : G.IsConsistent t h₀) (X : Set V) (k : ℕ) (n : V) :
    h₀ n ≤ G.lookAhead h₀ X k t n := by
  refine G.le_lookAhead h₀ fun v p _ _ _ => ?_
  exact le_pathCost_add_of_isConsistent hc (G.cutPath ⟨t⟩ p).2

/-- The literal `k`-step look-ahead formula (`main.tex:242`) also dominates any consistent base
heuristic `h₀`. -/
theorem le_literalLookAhead_of_isConsistent {G : WeightedDigraph V} {t : V} {h₀ : V → ℝ≥0∞}
    (hc : G.IsConsistent t h₀) (X : Set V) (k : ℕ) (n : V) :
    h₀ n ≤ G.literalLookAhead h₀ X k t n := by
  refine G.le_literalLookAhead h₀ fun v p _ _ _ => ?_
  exact le_pathCost_add_of_isConsistent hc (G.cutPath ⟨t⟩ p).2

/-- On any Euclidean / metric-lower-bounded network, the `k`-step look-ahead heuristic is at least
as large as direct Euclidean distance (`main.tex:290`). -/
theorem euclidean_le_lookAhead {E : Type*} [PseudoMetricSpace E]
    {G : WeightedDigraph V} {pos : V → E} (hmet : G.IsMetricLowerBound pos)
    (X : Set V) (k : ℕ) (t n : V) :
    WeightedDigraph.euclideanHeuristic pos t n ≤
      G.lookAhead (WeightedDigraph.euclideanHeuristic pos t) X k t n :=
  le_lookAhead_of_isConsistent (isConsistent_euclidean hmet t) X k n

/-- Enlarging the excluded visited set `X` can only increase `lookAhead`. -/
theorem lookAhead_mono_visited (G : WeightedDigraph V) (h₀ : V → ℝ≥0∞)
    {X₁ X₂ : Set V} (hX : X₁ ⊆ X₂) (k : ℕ) (t n : V) :
    G.lookAhead h₀ X₁ k t n ≤ G.lookAhead h₀ X₂ k t n := by
  refine G.le_lookAhead h₀ fun v p hnodup hav hterm => ?_
  exact G.lookAhead_le h₀ p hnodup (fun w hw hwX => hav w hw (hX hwX)) hterm

/-- With `X = ∅` and a consistent base heuristic `h₀`, `lookAhead` is monotone nondecreasing in
the look-ahead depth `k`. -/
theorem lookAhead_empty_mono_steps {G : WeightedDigraph V} {t : V} {h₀ : V → ℝ≥0∞}
    (hc : G.IsConsistent t h₀) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (n : V) :
    G.lookAhead h₀ ∅ k₁ t n ≤ G.lookAhead h₀ ∅ k₂ t n := by
  refine G.le_lookAhead h₀ fun v p hnodup _ hterm => ?_
  by_cases hle : p.length ≤ k₁
  · have hterm₁ : p.length = k₁ ∨ (p.length ≤ k₁ ∧ v.val = t) := by
      rcases hterm with hlen | ⟨_, hvt⟩
      · exact Or.inl (le_antisymm hle (hlen ▸ hk))
      · exact Or.inr ⟨hle, hvt⟩
    exact G.lookAhead_le h₀ p hnodup (fun _ _ h => h) hterm₁
  · have hk₁_le : k₁ ≤ p.length := Nat.le_of_lt (Nat.lt_of_not_ge hle)
    obtain ⟨u, p₁, p₂, hcomp, hp₁_len⟩ := Quiver.Path.exists_eq_comp_of_le_length p hk₁_le
    have hp₁_nodup : p₁.vertices.Nodup := by
      rw [hcomp, Quiver.Path.vertices_comp] at hnodup
      have hsub : p₁.vertices = p₁.vertices.dropLast ++ [u] :=
        (Quiver.Path.dropLast_append_end_eq p₁).symm
      rw [hsub, List.nodup_append]
      refine ⟨(List.nodup_append.mp hnodup).1, List.nodup_singleton u, ?_⟩
      intro x hx y hy
      rw [List.mem_singleton] at hy
      rw [hy]
      exact (List.nodup_append.mp hnodup).2.2 x hx u (Quiver.Path.start_mem_vertices p₂)
    have hstep₁ := G.lookAhead_le h₀ (X := ∅) (k := k₁) (t := t) p₁ hp₁_nodup
      (fun _ _ h => h) (Or.inl hp₁_len)
    refine hstep₁.trans ?_
    by_cases ht₁ : (⟨t⟩ : G.Vertex) ∈ p₁.vertices
    · rw [hcomp, cutPath_comp_of_mem G p₁ p₂ ht₁]
    · rw [cutPath_score_eq (G.cutPath_eq_self_of_notMem p₁ ht₁), hcomp]
      obtain ⟨r, hr⟩ := cutPath_comp_of_notMem G (t := ⟨t⟩) p₁ p₂ ht₁
      rw [hr, G.pathCost_comp, add_assoc]
      exact add_le_add_right (le_pathCost_add_of_isConsistent hc r) _

/-- Conditional admissibility: if `h₀` is admissible and there exists an acyclic shortest path
from `n` to `t` whose successor vertices avoid `X`, then
`G.lookAhead h₀ X k t n ≤ G.optDist n t`. -/
theorem lookAhead_le_optDist_of_exists_avoiding {G : WeightedDigraph V} {t n : V} {h₀ : V → ℝ≥0∞}
    (hadm : G.IsAdmissible t h₀) (X : Set V) (k : ℕ)
    (hex : ∃ p : Quiver.Path (⟨n⟩ : G.Vertex) ⟨t⟩,
      p.vertices.Nodup ∧ G.AvoidsTail X p ∧ G.IsShortestPath p) :
    G.lookAhead h₀ X k t n ≤ G.optDist n t := by
  obtain ⟨p, hnodup, hav, hshort⟩ := hex
  have ht0 : h₀ t = 0 := by
    have hle := hadm t
    rw [G.optDist_self] at hle
    exact le_antisymm hle zero_le
  by_cases hlen : p.length ≤ k
  · have hcut : G.cutPath ⟨t⟩ p = ⟨⟨t⟩, p⟩ := G.cutPath_eq_self_of_nodup_end hnodup
    have hle := G.lookAhead_le h₀ (X := X) (k := k) (t := t) p hnodup hav (Or.inr ⟨hlen, rfl⟩)
    rw [cutPath_score_eq hcut, ht0, add_zero] at hle
    exact hle.trans_eq hshort
  · have hk_le : k ≤ p.length := Nat.le_of_lt (Nat.lt_of_not_ge hlen)
    obtain ⟨u, p₁, p₂, hcomp, hp₁_len⟩ := Quiver.Path.exists_eq_comp_of_le_length p hk_le
    have hp₁_nodup : p₁.vertices.Nodup := by
      rw [hcomp, Quiver.Path.vertices_comp] at hnodup
      have hsub : p₁.vertices = p₁.vertices.dropLast ++ [u] :=
        (Quiver.Path.dropLast_append_end_eq p₁).symm
      rw [hsub, List.nodup_append]
      refine ⟨(List.nodup_append.mp hnodup).1, List.nodup_singleton u, ?_⟩
      intro x hx y hy
      rw [List.mem_singleton] at hy
      rw [hy]
      exact (List.nodup_append.mp hnodup).2.2 x hx u (Quiver.Path.start_mem_vertices p₂)
    have hp₁_av : G.AvoidsTail X p₁ := avoidsTail_comp_left (hcomp ▸ hav)
    have ht_not_p₁ : (⟨t⟩ : G.Vertex) ∉ p₁.vertices := by
      intro htmem
      have hp₂_pos : 0 < p₂.length := by
        have hlenp : p.length = p₁.length + p₂.length := by
          rw [hcomp, Quiver.Path.length_comp]
        omega
      rw [hcomp, Quiver.Path.vertices_comp, List.nodup_append] at hnodup
      have hsub : p₁.vertices = p₁.vertices.dropLast ++ [u] :=
        (Quiver.Path.dropLast_append_end_eq p₁).symm
      rw [hsub, List.mem_append, List.mem_singleton] at htmem
      rcases htmem with ht1 | htu
      · exact hnodup.2.2 ⟨t⟩ ht1 ⟨t⟩ (Quiver.Path.end_mem_vertices p₂) rfl
      · cases p₂ with
        | nil => simp at hp₂_pos
        | cons q₂ e₂ =>
          have hnodup₂ := hnodup.2.1
          rw [Quiver.Path.vertices_cons, List.concat_eq_append, List.nodup_append] at hnodup₂
          have hu_mem : u ∈ q₂.vertices := Quiver.Path.start_mem_vertices q₂
          exact hnodup₂.2.2 u hu_mem ⟨t⟩ (List.mem_singleton.mpr rfl) htu.symm
    have hcut : G.cutPath ⟨t⟩ p₁ = ⟨u, p₁⟩ := G.cutPath_eq_self_of_notMem p₁ ht_not_p₁
    have hle := G.lookAhead_le h₀ (X := X) (k := k) (t := t) p₁ hp₁_nodup hp₁_av (Or.inl hp₁_len)
    rw [cutPath_score_eq hcut] at hle
    calc
      G.lookAhead h₀ X k t n ≤ G.pathCost p₁ + h₀ u.val := hle
      _ ≤ G.pathCost p₁ + G.optDist u.val t := add_le_add_right (hadm u.val) _
      _ ≤ G.pathCost p₁ + G.pathCost p₂ := add_le_add_right (G.optDist_le_pathCost p₂) _
      _ = G.pathCost p := by rw [← G.pathCost_comp, ← hcomp]
      _ = G.optDist n t := hshort

/-- **Repaired Admissibility Theorem (Section 4.4, `main.tex:290`)**: on any finite graph, when
the visited exclusion set is empty (`X = ∅`) and paths terminating at `t` of length `≤ k` are
included (as in Algorithm 3), the `k`-step look-ahead heuristic is admissible for every `k ∈ ℕ`. -/
theorem isAdmissible_lookAhead_empty [Finite V] {G : WeightedDigraph V} {t : V} {h₀ : V → ℝ≥0∞}
    (hadm : G.IsAdmissible t h₀) (k : ℕ) :
    G.IsAdmissible t (G.lookAhead h₀ ∅ k t) := by
  intro n
  by_cases hfin : G.optDist n t = ⊤
  · rw [hfin]; exact le_top
  · obtain ⟨p, hnodup, hshort⟩ := G.exists_shortest_acyclic_path hfin
    exact lookAhead_le_optDist_of_exists_avoiding hadm ∅ k ⟨p, hnodup, fun _ _ h => h, hshort⟩

/-- Specialization of repaired admissibility to any finite metric-lower-bounded (Euclidean)
network (`main.tex:290`). -/
theorem isAdmissible_lookAhead_empty_euclidean [Finite V] {E : Type*} [PseudoMetricSpace E]
    {G : WeightedDigraph V} {pos : V → E} (hmet : G.IsMetricLowerBound pos) (k : ℕ) (t : V) :
    G.IsAdmissible t (G.lookAhead (WeightedDigraph.euclideanHeuristic pos t) ∅ k t) :=
  isAdmissible_lookAhead_empty (isAdmissible_euclidean hmet t) k

/-- On a finite graph with `|V|` vertices, once `k ≥ |V| - 1`, `lookAhead` with `X = ∅` equals
the exact shortest-path distance `G.optDist n t`. -/
theorem lookAhead_empty_eq_optDist_of_card_le [Fintype V] {G : WeightedDigraph V} {t : V}
    {h₀ : V → ℝ≥0∞} (hadm : G.IsAdmissible t h₀) {k : ℕ} (hk : Fintype.card V ≤ k + 1) (n : V) :
    G.lookAhead h₀ ∅ k t n = G.optDist n t := by
  classical
  apply le_antisymm (isAdmissible_lookAhead_empty hadm k n)
  refine G.le_lookAhead h₀ fun v p hnodup _ hterm => ?_
  have ht_mem : (⟨t⟩ : G.Vertex) ∈ p.vertices := by
    rcases hterm with hlen | ⟨_, hvt⟩
    · have hlt : p.length < Fintype.card V := G.acyclic_length_lt_card hnodup
      have hcard_eq : (p.vertices.map WeightedDigraph.Vertex.val).length = Fintype.card V := by
        rw [List.length_map, Quiver.Path.vertices_length]
        omega
      have hnodup_val : (p.vertices.map WeightedDigraph.Vertex.val).Nodup :=
        hnodup.map (fun _ _ h => WeightedDigraph.Vertex.ext h)
      have hfin_eq : (p.vertices.map WeightedDigraph.Vertex.val).toFinset = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [List.toFinset_card_of_nodup hnodup_val, hcard_eq]
      have ht_in : t ∈ p.vertices.map WeightedDigraph.Vertex.val := by
        rw [← List.mem_toFinset, hfin_eq]
        exact Finset.mem_univ t
      obtain ⟨w, hw, hwt⟩ := List.mem_map.mp ht_in
      rwa [WeightedDigraph.Vertex.ext hwt.symm]
    · have hveq : v = ⟨t⟩ := WeightedDigraph.Vertex.ext hvt
      rw [← hveq]
      exact Quiver.Path.end_mem_vertices p
  have hcut_end : (G.cutPath ⟨t⟩ p).1 = ⟨t⟩ :=
    (G.cutPath_fst_eq_target_iff p).mpr ht_mem
  have hle_dist : G.optDist n t ≤ G.pathCost (G.cutPath ⟨t⟩ p).2 :=
    optDist_le_pathCost_of_end_eq (G.cutPath ⟨t⟩ p).2 hcut_end
  exact hle_dist.trans le_self_add

/-! ### Sharp Repair A: `1`-Step Look-Ahead (`X = ∅`) Is Consistent and Algorithm 2 Optimal -/

/-- With `X = ∅`, the `1`-step look-ahead heuristic preserves consistency of the base heuristic `h₀`
(in particular, `1`-step Euclidean look-ahead is consistent). -/
theorem isConsistent_lookAhead_one_empty {G : WeightedDigraph V} {t : V} {h₀ : V → ℝ≥0∞}
    (hc : G.IsConsistent t h₀) :
    G.IsConsistent t (G.lookAhead h₀ ∅ 1 t) := by
  refine ⟨lookAhead_self G t hc.1 ∅ 1, fun u v c hw => ?_⟩
  by_cases hut : u = t
  · subst hut
    rw [lookAhead_self G u hc.1 ∅ 1]
    exact zero_le
  · by_cases huv : u = v
    · subst huv
      exact le_add_self
    · rw [lookAhead_one_eq G ∅ hut]
      have h1 : (⨅ (n₁ : V) (_ : n₁ ≠ u) (_ : n₁ ∉ (∅ : Set V)) (c' : ℝ≥0)
            (_ : G.weight u n₁ = some c'), (c' : ℝ≥0∞) + h₀ n₁) ≤ (c : ℝ≥0∞) + h₀ v :=
        iInf_le_of_le v (iInf_le_of_le (Ne.symm huv) (iInf_le_of_le (Set.notMem_empty v)
          (iInf_le_of_le c (iInf_le_of_le hw le_rfl))))
      exact h1.trans (add_le_add_right (le_lookAhead_of_isConsistent hc ∅ 1 v) _)

/-- **Sharp Optimality Repair A (`k = 1`, `X = ∅`)**: Algorithm 2 (without node reopening) using
the `1`-step look-ahead heuristic with `X = ∅` finds the exact shortest path on any Euclidean
network. -/
theorem astar_lookAhead_one_empty_optimal {E : Type*} [PseudoMetricSpace E]
    {G : WeightedDigraph V} {pos : V → E} (hmet : G.IsMetricLowerBound pos)
    {s t : V} {st : AStarState V}
    (htrace : AStarTrace G
      (fun _ => G.lookAhead (WeightedDigraph.euclideanHeuristic pos t) ∅ 1 t) t
      (AStarState.init
        (fun _ => G.lookAhead (WeightedDigraph.euclideanHeuristic pos t) ∅ 1 t) s) st)
    (ht : t ∈ st.visited) (hfin : G.optDist s t ≠ ⊤) :
    st.gVal t = G.optDist s t ∧
      ∃ p : Quiver.Path (⟨s⟩ : G.Vertex) ⟨t⟩, G.IsShortestPath p :=
  astar_consistent_optimal_at_target
    (isConsistent_lookAhead_one_empty (isConsistent_euclidean hmet t)) htrace ht hfin

/-- Termination and optimality of Algorithm 2 with the `1`-step Euclidean look-ahead heuristic
(`X = ∅`) on any finite metric-lower-bounded network. -/
theorem astar_lookAhead_one_empty_terminates [Finite V] {E : Type*} [PseudoMetricSpace E]
    {G : WeightedDigraph V} {pos : V → E} (hmet : G.IsMetricLowerBound pos) (s t : V) :
    ∃ st : AStarState V,
      AStarTrace G
        (fun _ => G.lookAhead (WeightedDigraph.euclideanHeuristic pos t) ∅ 1 t) t
        (AStarState.init
          (fun _ => G.lookAhead (WeightedDigraph.euclideanHeuristic pos t) ∅ 1 t) s) st ∧
      AStarTerminal t st ∧
      st.gVal t = G.optDist s t ∧
      (G.optDist s t ≠ ⊤ → t ∈ st.visited) :=
  astar_consistent_terminates
    (isConsistent_lookAhead_one_empty (isConsistent_euclidean hmet t))

end LookAheadTheory

/-! ### Sharp Repair B: A* with Node Reopening Is Optimal for All Admissible Heuristics -/

section AStarReopen

variable {V : Type*}

/-- State of A* with node reopening (modifying Algorithm 2 by removing the `if j is visited`
skip on `main.tex:218-220` and reinserting `j` into the open set whenever `g(j)` strictly
decreases). -/
@[ext]
structure AStarReopenState (V : Type*) where
  /-- Currently open frontier vertices awaiting expansion. -/
  openSet : Set V
  /-- Current best known cost `g(n)` from `s`. -/
  gVal : V → ℝ≥0∞
  /-- Current priority `f(n) = g(n) + h(n)`. -/
  fVal : V → ℝ≥0∞
  /-- Predecessor map. -/
  prev : V → Option V

/-- Initial state of A* with node reopening. -/
noncomputable def AStarReopenState.init (h : V → ℝ≥0∞) (s : V) : AStarReopenState V :=
  let _ := Classical.decEq V
  { openSet := {s}
    gVal := Function.update (fun _ => ⊤) s 0
    fVal := Function.update (fun _ => ⊤) s (h s)
    prev := fun _ => none }

/-- One expansion-and-relaxation update of A* with node reopening: removes `i` from `openSet` and
relaxes every outgoing edge `(i, j)` (even if `j` was previously expanded), inserting `j` into
`openSet` whenever `g(i) + c(i, j) < g(j)`. -/
noncomputable def relaxAStarReopen (G : WeightedDigraph V) (h : V → ℝ≥0∞)
    (st : AStarReopenState V) (i : V) : AStarReopenState V :=
  let _ := Classical.decEq V
  { openSet := (st.openSet \ {i}) ∪
      { j | ∃ c, G.weight i j = some c ∧ st.gVal i + (c : ℝ≥0∞) < st.gVal j }
    gVal := fun j =>
      match G.weight i j with
      | none => st.gVal j
      | some c =>
        let _ := Classical.propDecidable (st.gVal i + (c : ℝ≥0∞) < st.gVal j)
        if st.gVal i + (c : ℝ≥0∞) < st.gVal j then st.gVal i + (c : ℝ≥0∞) else st.gVal j
    fVal := fun j =>
      match G.weight i j with
      | none => st.fVal j
      | some c =>
        let _ := Classical.propDecidable (st.gVal i + (c : ℝ≥0∞) < st.gVal j)
        if st.gVal i + (c : ℝ≥0∞) < st.gVal j then
          st.gVal i + (c : ℝ≥0∞) + h j
        else
          st.fVal j
    prev := fun j =>
      match G.weight i j with
      | none => st.prev j
      | some c =>
        let _ := Classical.propDecidable (st.gVal i + (c : ℝ≥0∞) < st.gVal j)
        if st.gVal i + (c : ℝ≥0∞) < st.gVal j then some i else st.prev j }

/-- Single iteration of A* with node reopening: extract an open vertex `i ≠ t` of minimum finite
`f`-value and relax all outgoing edges with reopening. -/
@[expose]
def AStarReopenStep (G : WeightedDigraph V) (h : V → ℝ≥0∞) (t : V)
    (st st' : AStarReopenState V) : Prop :=
  ∃ i ∈ st.openSet,
    i ≠ t ∧
    st.fVal i ≠ ⊤ ∧
    (∀ v ∈ st.openSet, st.fVal i ≤ st.fVal v) ∧
    st' = relaxAStarReopen G h st i

/-- Multi-step execution trace of A* with node reopening. -/
@[expose]
def AStarReopenTrace (G : WeightedDigraph V) (h : V → ℝ≥0∞) (t : V) :
    AStarReopenState V → AStarReopenState V → Prop :=
  Relation.ReflTransGen (AStarReopenStep G h t)

/-- Loop invariant of A* with node reopening: holds for any heuristic `h` (without consistency). -/
structure AStarReopenInv (G : WeightedDigraph V) (h : V → ℝ≥0∞) (s : V)
    (st : AStarReopenState V) : Prop where
  /-- Source `g`-value is `0`. -/
  source_g : st.gVal s = 0
  /-- Every tentative distance bounds the true shortest-path distance from above. -/
  optDist_le : ∀ v, G.optDist s v ≤ st.gVal v
  /-- Every finite tentative distance is realized by an actual valid path from `s`. -/
  realizable : ∀ v, st.gVal v ≠ ⊤ → ∃ p : Quiver.Path (⟨s⟩ : G.Vertex) ⟨v⟩, G.pathCost p = st.gVal v
  /-- Priority `f(v)` equals `g(v) + h(v)` when `g(v) ≠ ⊤`, and `⊤` otherwise. -/
  f_eq : ∀ v, st.fVal v = if st.gVal v = ⊤ then ⊤ else st.gVal v + h v
  /-- Every closed (non-open) finite-`g` vertex has all outgoing edges relaxed. -/
  closed_relaxed : ∀ a ∉ st.openSet, st.gVal a ≠ ⊤ →
    ∀ b c, G.weight a b = some c → st.gVal b ≤ st.gVal a + (c : ℝ≥0∞)

private theorem relaxAStarReopen_gVal_le (G : WeightedDigraph V) (h : V → ℝ≥0∞)
    (st : AStarReopenState V) (i j : V) :
    (relaxAStarReopen G h st i).gVal j ≤ st.gVal j := by
  simp only [relaxAStarReopen]
  cases hw : G.weight i j with
  | none => exact le_rfl
  | some c =>
    dsimp only
    split_ifs with hlt
    · exact hlt.le
    · exact le_rfl

/-- Frontier lemma for A* with reopening: on every path `p : s ↝ v`, either `g(v) ≤ cost(p)`
already holds, or some currently open vertex `x ∈ openSet` on `p` satisfies `g(x) ≤ cost(p₁)`. -/
private theorem AStarReopenInv.frontier {G : WeightedDigraph V} {h : V → ℝ≥0∞} {s : V}
    {st : AStarReopenState V} (inv : AStarReopenInv G h s st)
    {v : G.Vertex} (p : Quiver.Path (⟨s⟩ : G.Vertex) v) :
    st.gVal v.val ≤ G.pathCost p ∨
      ∃ (x : G.Vertex) (p₁ : Quiver.Path (⟨s⟩ : G.Vertex) x) (p₂ : Quiver.Path x v),
        x.val ∈ st.openSet ∧ p = p₁.comp p₂ ∧ st.gVal x.val ≤ G.pathCost p₁ := by
  induction p with
  | nil =>
    exact Or.inl (by simp [inv.source_g])
  | @cons b v p' e ih =>
    rcases ih with hb_le | ⟨x, p₁, p₂, hx_open, hcomp, hgx⟩
    · by_cases hb_open : b.val ∈ st.openSet
      · exact Or.inr ⟨b, p', e.toPath, hb_open, rfl, hb_le⟩
      · have hgb_fin : st.gVal b.val ≠ ⊤ :=
          ne_top_of_le_ne_top (G.pathCost_ne_top p') hb_le
        left
        calc
          st.gVal v.val ≤ st.gVal b.val + (e.1 : ℝ≥0∞) :=
            inv.closed_relaxed b.val hb_open hgb_fin v.val e.1 e.2
          _ ≤ G.pathCost p' + G.arrowWeight e := add_le_add_left hb_le _
          _ = G.pathCost (p'.cons e) := (G.pathCost_cons p' e).symm
    · exact Or.inr ⟨x, p₁, p₂.cons e, hx_open, by rw [Quiver.Path.comp_cons, ← hcomp], hgx⟩

/-- `AStarReopenInv` holds at initialization. -/
theorem AStarReopenInv.init (G : WeightedDigraph V) (h : V → ℝ≥0∞) (s : V) :
    AStarReopenInv G h s (AStarReopenState.init h s) := by
  refine ⟨by simp [AStarReopenState.init], ?_, ?_, ?_, ?_⟩
  · intro v
    by_cases hv : v = s
    · subst hv; simp [AStarReopenState.init]
    · simp [AStarReopenState.init, Function.update, hv]
  · intro v hv
    by_cases hvs : v = s
    · subst hvs; exact ⟨.nil, by simp [AStarReopenState.init]⟩
    · simp [AStarReopenState.init, Function.update, hvs] at hv
  · intro v
    by_cases hv : v = s
    · subst hv; simp [AStarReopenState.init]
    · simp [AStarReopenState.init, Function.update, hv]
  · intro a ha hfin
    by_cases has : a = s
    · exact absurd (has ▸ Set.mem_singleton s) ha
    · simp [AStarReopenState.init, Function.update, has] at hfin

/-- `AStarReopenInv` is preserved by every step of A* with node reopening. -/
theorem AStarReopenInv.step {G : WeightedDigraph V} {t s : V} {h : V → ℝ≥0∞}
    {st st' : AStarReopenState V} (inv : AStarReopenInv G h s st)
    (hstep : AStarReopenStep G h t st st') :
    AStarReopenInv G h s st' := by
  obtain ⟨i, _, _, hi_fin, _, rfl⟩ := hstep
  have hgi_ne_top : st.gVal i ≠ ⊤ := by
    intro htop
    have hf := inv.f_eq i
    simp only [htop, ↓reduceIte] at hf
    exact hi_fin hf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact le_antisymm ((relaxAStarReopen_gVal_le G h st i s).trans inv.source_g.le) zero_le
  · intro v
    simp only [relaxAStarReopen]
    cases hw : G.weight i v with
    | none => exact inv.optDist_le v
    | some c =>
      dsimp only
      split_ifs with hlt
      · exact (G.optDist_le_edge hw).trans (add_le_add_left (inv.optDist_le i) _)
      · exact inv.optDist_le v
  · intro v hv_fin
    simp only [relaxAStarReopen] at hv_fin ⊢
    cases hw : G.weight i v with
    | none =>
      rw [hw] at hv_fin
      exact inv.realizable v hv_fin
    | some c =>
      rw [hw] at hv_fin
      dsimp only at hv_fin ⊢
      split_ifs at hv_fin ⊢ with hlt
      · obtain ⟨p, hp⟩ := inv.realizable i hgi_ne_top
        let e : (⟨i⟩ : G.Vertex) ⟶ ⟨v⟩ := ⟨c, hw⟩
        exact ⟨p.cons e, by rw [G.pathCost_cons, hp]; rfl⟩
      · exact inv.realizable v hv_fin
  · intro v
    simp only [relaxAStarReopen]
    by_cases hnone : G.weight i v = none
    · simp only [hnone]
      exact inv.f_eq v
    · obtain ⟨c, hw⟩ := Option.ne_none_iff_exists'.mp hnone
      simp only [hw]
      by_cases hlt : st.gVal i + (c : ℝ≥0∞) < st.gVal v
      · have hne : st.gVal i + (c : ℝ≥0∞) ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨hgi_ne_top, ENNReal.coe_ne_top⟩
        simp only [hlt, hne, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        exact inv.f_eq v
  · intro a ha_open ha_fin b c hw
    have ha_not_imp : ¬ ∃ c', G.weight i a = some c' ∧ st.gVal i + (c' : ℝ≥0∞) < st.gVal a := by
      intro himp
      exact ha_open (Or.inr himp)
    have hga_eq : (relaxAStarReopen G h st i).gVal a = st.gVal a := by
      simp only [relaxAStarReopen]
      cases hia : G.weight i a with
      | none => rfl
      | some c' =>
        dsimp only
        have hnot : ¬ (st.gVal i + (c' : ℝ≥0∞) < st.gVal a) := fun hlt => ha_not_imp ⟨c', hia, hlt⟩
        simp only [hnot, ↓reduceIte]
    rw [hga_eq] at ha_fin ⊢
    by_cases hai : a = i
    · subst hai
      simp only [relaxAStarReopen, hw]
      split_ifs with hlt
      · exact le_rfl
      · exact le_of_not_gt hlt
    · have ha_old : a ∉ st.openSet := fun h => ha_open (Or.inl ⟨h, hai⟩)
      exact (relaxAStarReopen_gVal_le G h st i b).trans (inv.closed_relaxed a ha_old ha_fin b c hw)

/-- `AStarReopenInv` holds along any multi-step trace. -/
theorem AStarReopenInv.of_trace {G : WeightedDigraph V} {t s : V} {h : V → ℝ≥0∞}
    {st : AStarReopenState V}
    (htrace : AStarReopenTrace G h t (AStarReopenState.init h s) st) :
    AStarReopenInv G h s st := by
  induction htrace with
  | refl => exact AStarReopenInv.init G h s
  | tail _ hstep ih => exact ih.step hstep

/-- Because `AStarReopenStep` never pops `t`, once `t` gets a finite `g`-value it remains in
`openSet`. -/
private theorem target_mem_openSet_of_gVal_ne_top {G : WeightedDigraph V} {t s : V}
    {h : V → ℝ≥0∞} {st : AStarReopenState V}
    (htrace : AStarReopenTrace G h t (AStarReopenState.init h s) st)
    (hgt : st.gVal t ≠ ⊤) : t ∈ st.openSet := by
  induction htrace with
  | refl =>
    by_cases hts : t = s
    · subst hts; exact Set.mem_singleton t
    · simp [AStarReopenState.init, Function.update, hts] at hgt
  | @tail st₁ st₂ _ hstep ih =>
    obtain ⟨i, _, hit, _, _, rfl⟩ := hstep
    simp only [relaxAStarReopen] at hgt ⊢
    cases hw : G.weight i t with
    | none =>
      rw [hw] at hgt
      exact Or.inl ⟨ih hgt, Ne.symm hit⟩
    | some c =>
      rw [hw] at hgt
      dsimp only at hgt
      split_ifs at hgt with hlt
      · exact Or.inr ⟨c, hw, hlt⟩
      · exact Or.inl ⟨ih hgt, Ne.symm hit⟩

/-- **Sharp Optimality Repair B (Hart–Nilsson–Raphael optimality with node reopening)**:
for *any* admissible heuristic `h` (even inconsistent, such as `k`-step look-ahead with `X = ∅`
for arbitrary `k`), whenever target `t` is the minimum-`f` vertex in `openSet`, `g(t)` equals the
exact shortest-path distance `optDist s t` and a shortest path exists. -/
theorem astarReopen_optimal_at_target {G : WeightedDigraph V} {t s : V} {h : V → ℝ≥0∞}
    (hadm : G.IsAdmissible t h) {st : AStarReopenState V}
    (htrace : AStarReopenTrace G h t (AStarReopenState.init h s) st)
    (ht_min : ∀ v ∈ st.openSet, st.fVal t ≤ st.fVal v) (hfin : G.optDist s t ≠ ⊤) :
    st.gVal t = G.optDist s t ∧
      ∃ p : Quiver.Path (⟨s⟩ : G.Vertex) ⟨t⟩, G.IsShortestPath p := by
  have inv := AStarReopenInv.of_trace htrace
  have ht0 : h t = 0 := le_antisymm ((hadm t).trans_eq (G.optDist_self t)) zero_le
  have hgt_le_ft : st.gVal t ≤ st.fVal t := by
    rw [inv.f_eq t]
    split_ifs with htop
    · rw [htop]
    · rw [ht0, add_zero]
  have hgt_eq : st.gVal t = G.optDist s t := by
    apply le_antisymm _ (inv.optDist_le t)
    refine G.le_optDist fun p => ?_
    rcases inv.frontier p with hle | ⟨x, p₁, p₂, hx_open, hcomp, hgx⟩
    · exact hle
    · have hgx_fin : st.gVal x.val ≠ ⊤ := ne_top_of_le_ne_top (G.pathCost_ne_top p₁) hgx
      have hfx : st.fVal x.val = st.gVal x.val + h x.val := by
        simpa [hgx_fin] using inv.f_eq x.val
      calc
        st.gVal t ≤ st.fVal t := hgt_le_ft
        _ ≤ st.fVal x.val := ht_min x.val hx_open
        _ = st.gVal x.val + h x.val := hfx
        _ ≤ G.pathCost p₁ + G.optDist x.val t := add_le_add hgx (hadm x.val)
        _ ≤ G.pathCost p₁ + G.pathCost p₂ := add_le_add_right (G.optDist_le_pathCost p₂) _
        _ = G.pathCost p := by rw [← G.pathCost_comp, ← hcomp]
  obtain ⟨p, hp⟩ := inv.realizable t (hgt_eq.symm ▸ hfin)
  exact ⟨hgt_eq, p, hp.trans hgt_eq⟩

/-- **Termination and optimality of A* with node reopening** on any finite graph with strictly
positive edge weights (such as real road networks) and any admissible heuristic `h`: whenever `t`
is reachable from `s`, the algorithm reaches a state where `t ∈ openSet` minimizes `fVal` and
`g(t) = optDist s t`. -/
theorem astarReopen_terminates [Finite V] {G : WeightedDigraph V} {t s : V} {h : V → ℝ≥0∞}
    (hpos : ∀ u v c, G.weight u v = some c → 0 < c)
    (hadm : G.IsAdmissible t h) (hfin : G.optDist s t ≠ ⊤) :
    ∃ st : AStarReopenState V,
      AStarReopenTrace G h t (AStarReopenState.init h s) st ∧
      t ∈ st.openSet ∧
      (∀ v ∈ st.openSet, st.fVal t ≤ st.fVal v) ∧
      st.gVal t = G.optDist s t := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let edgeWeights : Finset ℝ≥0 :=
    (Finset.univ ×ˢ Finset.univ).biUnion fun uv =>
      match G.weight uv.1 uv.2 with
      | none => ∅
      | some c => {c}
  let maxW : ℝ≥0 := edgeWeights.sup id
  have hle_maxW : ∀ u v c, G.weight u v = some c → c ≤ maxW := by
    intro u v c hw
    have hmem : c ∈ edgeWeights := by
      refine Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_univ _, ?_⟩
      simp only [hw, Finset.mem_singleton]
    exact Finset.le_sup (f := id) hmem
  let M : ℝ≥0 := (G.optDist s t).toNNReal + maxW
  have hM_bound : G.optDist s t + (maxW : ℝ≥0∞) = (M : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal hfin]
  have hminW : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ u v c, G.weight u v = some c → ε ≤ c := by
    by_cases he : edgeWeights.Nonempty
    · obtain ⟨ε, hε_mem, hε_min⟩ := edgeWeights.exists_min_image id he
      refine ⟨ε, ?_, ?_⟩
      · obtain ⟨uv, _, huv⟩ := Finset.mem_biUnion.mp hε_mem
        cases hw : G.weight uv.1 uv.2 with
        | none =>
          simp only [hw, Finset.notMem_empty] at huv
        | some c =>
          simp only [hw, Finset.mem_singleton] at huv
          rw [huv]
          exact hpos uv.1 uv.2 c hw
      · intro u v c hw
        have hmem : c ∈ edgeWeights := by
          refine Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_univ _, ?_⟩
          simp only [hw, Finset.mem_singleton]
        exact hε_min c hmem
    · refine ⟨1, zero_lt_one, fun u v c hw => ?_⟩
      have hmem : c ∈ edgeWeights := by
        refine Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_univ _, ?_⟩
        simp only [hw, Finset.mem_singleton]
      exact absurd ⟨c, hmem⟩ he
  obtain ⟨ε, hε_pos, hε_le⟩ := hminW
  have hcost_ge_len : ∀ {u v : G.Vertex} (p : Quiver.Path u v),
      ((p.length : ℕ) : ℝ≥0∞) * (ε : ℝ≥0∞) ≤ G.pathCost p := by
    intro u v p
    induction p with
    | nil => simp
    | @cons x y p' e ih =>
      rw [Quiver.Path.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, G.pathCost_cons]
      exact add_le_add ih (ENNReal.coe_le_coe.mpr (hε_le x.val y.val e.1 e.2))
  obtain ⟨L, hL⟩ : ∃ L : ℕ, M < L * ε := by
    obtain ⟨L, hL⟩ := exists_nat_gt ((M : ℝ) / (ε : ℝ))
    refine ⟨L, ?_⟩
    have hεr : (0 : ℝ) < (ε : ℝ) := hε_pos
    have hmul : (M : ℝ) < (L : ℝ) * (ε : ℝ) := (div_lt_iff₀ hεr).mp hL
    exact_mod_cast hmul
  have hlen_lt_L : ∀ {u v : G.Vertex} (p : Quiver.Path u v),
      G.pathCost p ≤ (M : ℝ≥0∞) → p.length < L := by
    intro u v p hp
    by_contra hge
    have hL_le : L ≤ p.length := Nat.le_of_not_lt hge
    have h1 : ((L : ℕ) : ℝ≥0∞) * (ε : ℝ≥0∞) ≤ (M : ℝ≥0∞) := by
      calc
        ((L : ℕ) : ℝ≥0∞) * (ε : ℝ≥0∞) ≤ ((p.length : ℕ) : ℝ≥0∞) * (ε : ℝ≥0∞) :=
          mul_le_mul_left (Nat.cast_le.mpr hL_le) _
        _ ≤ G.pathCost p := hcost_ge_len p
        _ ≤ (M : ℝ≥0∞) := hp
    have h2 : (M : ℝ≥0∞) < ((L : ℕ) : ℝ≥0∞) * (ε : ℝ≥0∞) := by
      rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul]
      exact ENNReal.coe_lt_coe.mpr hL
    exact not_lt_of_ge h1 h2
  let boundedPaths := { p : Σ v : G.Vertex, Quiver.Path (⟨s⟩ : G.Vertex) v // p.2.length < L }
  have hfin_bp : Finite boundedPaths := by
    let enc : boundedPaths → (Fin (L + 1) → Option V) := fun ⟨⟨_, p⟩, _⟩ i =>
      (p.vertices[i.1]?).map WeightedDigraph.Vertex.val
    refine Finite.of_injective enc ?_
    intro ⟨⟨v₁, p₁⟩, h₁⟩ ⟨⟨v₂, p₂⟩, h₂⟩ heq
    dsimp only at h₁ h₂
    have hverts : p₁.vertices = p₂.vertices := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < L + 1
      · have hfi := congrFun heq ⟨i, hi⟩
        change (p₁.vertices[i]?).map WeightedDigraph.Vertex.val =
          (p₂.vertices[i]?).map WeightedDigraph.Vertex.val at hfi
        cases e₁ : p₁.vertices[i]? <;> cases e₂ : p₂.vertices[i]? <;>
          simp only [e₁, e₂, Option.map_none, Option.map_some] at hfi
        · rfl
        · exact absurd hfi (by simp)
        · exact absurd hfi (by simp)
        · exact congrArg some (WeightedDigraph.Vertex.ext (Option.some.inj hfi))
      · have hi₁ : p₁.vertices.length ≤ i := by
          rw [Quiver.Path.vertices_length]; omega
        have hi₂ : p₂.vertices.length ≤ i := by
          rw [Quiver.Path.vertices_length]; omega
        rw [List.getElem?_eq_none hi₁, List.getElem?_eq_none hi₂]
    have hv : v₁ = v₂ := by
      have h1 := Quiver.Path.vertices_getLast p₁
      have h2 := Quiver.Path.vertices_getLast p₂
      rw [← h1, ← h2]
      exact List.getLast_congr p₁.vertices_ne_nil p₂.vertices_ne_nil hverts
    subst hv
    apply Subtype.ext
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
    exact G.path_eq_of_vertices_eq hverts
  have : Fintype boundedPaths := Fintype.ofFinite boundedPaths
  let costPool : Finset ℝ≥0∞ := Finset.univ.image (fun p : boundedPaths => G.pathCost p.1.2)
  have hmem_pool : ∀ {v : V} (p : Quiver.Path (⟨s⟩ : G.Vertex) ⟨v⟩),
      G.pathCost p ≤ (M : ℝ≥0∞) → G.pathCost p ∈ costPool := by
    intro v p hp
    exact Finset.mem_image.mpr ⟨⟨⟨⟨v⟩, p⟩, hlen_lt_L p hp⟩, Finset.mem_univ _, rfl⟩
  let remCost (st : AStarReopenState V) : ℕ :=
    ∑ v : V, (costPool.filter (fun c => c < st.gVal v)).card
  let openCard (st : AStarReopenState V) : ℕ :=
    (Finset.univ.filter (fun v : V => v ∈ st.openSet)).card
  -- Helper: every reachable state along a trace has a minimum-`fVal` open vertex with
  -- `f ≤ optDist`.
  have hpick : ∀ st : AStarReopenState V,
      AStarReopenTrace G h t (AStarReopenState.init h s) st →
      ∃ i ∈ st.openSet,
        (∀ v ∈ st.openSet, st.fVal i ≤ st.fVal v) ∧ st.fVal i ≤ G.optDist s t := by
    intro st htr
    have inv := AStarReopenInv.of_trace htr
    let openFin : Finset V := Finset.univ.filter (fun v : V => v ∈ st.openSet)
    have hopen_ex : ∃ x ∈ openFin, st.fVal x ≤ G.optDist s t := by
      obtain ⟨p, _, hp⟩ := G.exists_shortest_acyclic_path hfin
      rcases inv.frontier p with hle | ⟨x, p₁, p₂, hx_open, hcomp, hgx⟩
      · have hgt_fin : st.gVal t ≠ ⊤ := ne_top_of_le_ne_top (G.pathCost_ne_top p) hle
        have htm := target_mem_openSet_of_gVal_ne_top htr hgt_fin
        have ht0 : h t = 0 := le_antisymm ((hadm t).trans_eq (G.optDist_self t)) zero_le
        have hft : st.fVal t ≤ G.optDist s t := by
          rw [inv.f_eq t]
          simp only [hgt_fin, ↓reduceIte, ht0, add_zero]
          exact hle.trans_eq hp
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htm⟩, hft⟩
      · have hgx_fin : st.gVal x.val ≠ ⊤ := ne_top_of_le_ne_top (G.pathCost_ne_top p₁) hgx
        have hfx : st.fVal x.val ≤ G.optDist s t := by
          rw [inv.f_eq x.val]
          simp only [hgx_fin, ↓reduceIte]
          calc
            st.gVal x.val + h x.val ≤ G.pathCost p₁ + G.optDist x.val t :=
              add_le_add hgx (hadm x.val)
            _ ≤ G.pathCost p₁ + G.pathCost p₂ := add_le_add_right (G.optDist_le_pathCost p₂) _
            _ = G.pathCost p := by rw [← G.pathCost_comp, ← hcomp]
            _ = G.optDist s t := hp
        exact ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_open⟩, hfx⟩
    obtain ⟨x₀, hx₀_mem, hx₀_le⟩ := hopen_ex
    obtain ⟨i, hi_mem, hi_min⟩ := Finset.exists_min_image openFin st.fVal ⟨x₀, hx₀_mem⟩
    exact ⟨i, (Finset.mem_filter.mp hi_mem).2,
      fun v hv => hi_min v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩),
      (hi_min x₀ hx₀_mem).trans hx₀_le⟩
  -- Helper: expanding a non-target minimum vertex either strictly decreases `remCost` or keeps
  -- `remCost` nonincreasing while strictly decreasing `openCard`.
  have hstep_dec : ∀ st : AStarReopenState V,
      AStarReopenTrace G h t (AStarReopenState.init h s) st →
      ∀ {i : V}, i ∈ st.openSet → i ≠ t →
        (∀ v ∈ st.openSet, st.fVal i ≤ st.fVal v) → st.fVal i ≤ G.optDist s t →
        let st₁ := relaxAStarReopen G h st i
        AStarReopenStep G h t st st₁ ∧
          (remCost st₁ < remCost st ∨ (remCost st₁ ≤ remCost st ∧ openCard st₁ < openCard st)) := by
    intro st htr i hi_open hit hi_min hfi_le
    have inv := AStarReopenInv.of_trace htr
    have hfi_fin : st.fVal i ≠ ⊤ := ne_top_of_le_ne_top hfin hfi_le
    have hstep : AStarReopenStep G h t st (relaxAStarReopen G h st i) :=
      ⟨i, hi_open, hit, hfi_fin, hi_min, rfl⟩
    have hrem_le : remCost (relaxAStarReopen G h st i) ≤ remCost st := by
      refine Finset.sum_le_sum fun v _ => Finset.card_le_card ?_
      intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans_le (relaxAStarReopen_gVal_le G h st i v)⟩
    refine ⟨hstep, ?_⟩
    by_cases himp : ∃ j c, G.weight i j = some c ∧ st.gVal i + (c : ℝ≥0∞) < st.gVal j
    · left
      obtain ⟨j, c, hw, hlt⟩ := himp
      have hgi_fin : st.gVal i ≠ ⊤ := by
        intro htop
        have hf := inv.f_eq i
        simp only [htop, ↓reduceIte] at hf
        exact hfi_fin hf
      have hgi_le : st.gVal i ≤ G.optDist s t := by
        have hf := inv.f_eq i
        simp only [hgi_fin, ↓reduceIte] at hf
        exact (le_self_add.trans_eq hf.symm).trans hfi_le
      have hgj_le_M : st.gVal i + (c : ℝ≥0∞) ≤ (M : ℝ≥0∞) := by
        rw [← hM_bound]
        exact add_le_add hgi_le (ENNReal.coe_le_coe.mpr (hle_maxW i j c hw))
      obtain ⟨pi, hpi⟩ := inv.realizable i hgi_fin
      let e : (⟨i⟩ : G.Vertex) ⟶ ⟨j⟩ := ⟨c, hw⟩
      have hcost_eq : G.pathCost (pi.cons e) = st.gVal i + (c : ℝ≥0∞) := by
        rw [G.pathCost_cons, hpi]; rfl
      have hmem : st.gVal i + (c : ℝ≥0∞) ∈ costPool := by
        rw [← hcost_eq]
        exact hmem_pool (pi.cons e) (hcost_eq.le.trans hgj_le_M)
      have hgj₁ : (relaxAStarReopen G h st i).gVal j = st.gVal i + (c : ℝ≥0∞) := by
        simp only [relaxAStarReopen, hw, hlt, ↓reduceIte]
      have hlt_card :
          (costPool.filter (fun x => x < (relaxAStarReopen G h st i).gVal j)).card <
            (costPool.filter (fun x => x < st.gVal j)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.trans_le (relaxAStarReopen_gVal_le G h st i j)⟩
        · intro heq
          have h1 : (relaxAStarReopen G h st i).gVal j ∈
              costPool.filter (fun x => x < st.gVal j) :=
            Finset.mem_filter.mpr ⟨hgj₁ ▸ hmem, hgj₁ ▸ hlt⟩
          rw [← heq] at h1
          exact lt_irrefl _ (Finset.mem_filter.mp h1).2
      refine Finset.sum_lt_sum (fun v _ => ?_) ⟨j, Finset.mem_univ j, hlt_card⟩
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans_le (relaxAStarReopen_gVal_le G h st i v)⟩
    · right
      push Not at himp
      refine ⟨hrem_le, ?_⟩
      let openFin : Finset V := Finset.univ.filter (fun v : V => v ∈ st.openSet)
      have hi_mem : i ∈ openFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_open⟩
      have hsub : Finset.univ.filter (fun v : V => v ∈ (relaxAStarReopen G h st i).openSet) ⊆
          openFin.erase i := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, openFin] at hv ⊢
        rcases hv with ⟨hv_old, hvi⟩ | ⟨c, hw, hlt⟩
        · exact ⟨hvi, hv_old⟩
        · exact absurd hlt (not_lt_of_ge (himp v c hw))
      have h1 : openCard (relaxAStarReopen G h st i) ≤ (openFin.erase i).card :=
        Finset.card_le_card hsub
      have h2 : (openFin.erase i).card = openCard st - 1 := Finset.card_erase_of_mem hi_mem
      have hpos_open : 0 < openCard st := Finset.card_pos.mpr ⟨i, hi_mem⟩
      omega
  -- Lexicographic induction on `(remCost st, openCard st)`.
  have hreach : ∀ a b : ℕ, ∀ st : AStarReopenState V,
      AStarReopenTrace G h t (AStarReopenState.init h s) st →
      remCost st ≤ a → openCard st ≤ b →
      ∃ st' : AStarReopenState V,
        AStarReopenTrace G h t (AStarReopenState.init h s) st' ∧
        t ∈ st'.openSet ∧
        (∀ v ∈ st'.openSet, st'.fVal t ≤ st'.fVal v) := by
    intro a
    induction a with
    | zero =>
      intro b
      induction b with
      | zero =>
        intro st htr _ hb
        obtain ⟨i, hi_open, _, _⟩ := hpick st htr
        have hpos_card : 0 < openCard st :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_open⟩⟩
        omega
      | succ b ihb =>
        intro st htr ha hb
        obtain ⟨i, hi_open, hi_min, hfi_le⟩ := hpick st htr
        by_cases hit : i = t
        · subst hit
          exact ⟨st, htr, hi_open, hi_min⟩
        · obtain ⟨hstep, hdec⟩ := hstep_dec st htr hi_open hit hi_min hfi_le
          rcases hdec with hlt | ⟨hrem₁, hopen₁⟩
          · omega
          · exact ihb (relaxAStarReopen G h st i) (htr.tail hstep) (by omega) (by omega)
    | succ a iha =>
      intro b
      induction b with
      | zero =>
        intro st htr _ hb
        obtain ⟨i, hi_open, _, _⟩ := hpick st htr
        have hpos_card : 0 < openCard st :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_open⟩⟩
        omega
      | succ b ihb =>
        intro st htr ha hb
        obtain ⟨i, hi_open, hi_min, hfi_le⟩ := hpick st htr
        by_cases hit : i = t
        · subst hit
          exact ⟨st, htr, hi_open, hi_min⟩
        · obtain ⟨hstep, hdec⟩ := hstep_dec st htr hi_open hit hi_min hfi_le
          rcases hdec with hlt | ⟨hrem₁, hopen₁⟩
          · exact iha (Fintype.card V) (relaxAStarReopen G h st i) (htr.tail hstep) (by omega)
              (Finset.card_le_univ _)
          · exact ihb (relaxAStarReopen G h st i) (htr.tail hstep) (by omega) (by omega)
  obtain ⟨st, htr, ht_open, ht_min⟩ :=
    hreach (remCost (AStarReopenState.init h s)) (openCard (AStarReopenState.init h s))
      (AStarReopenState.init h s) Relation.ReflTransGen.refl le_rfl le_rfl
  exact ⟨st, htr, ht_open, ht_min, (astarReopen_optimal_at_target hadm htr ht_min hfin).1⟩

/-- **Sharp Optimality Repair B for `k`-step Look-Ahead (`main.tex:290`)**: on any finite
metric-lower-bounded (Euclidean) network with strictly positive road lengths, A* with node
reopening using the `k`-step look-ahead heuristic (`X = ∅`) terminates and finds the exact
shortest path for *every* `k ∈ ℕ`. -/
theorem astarReopen_lookAhead_empty_optimal [Finite V] {E : Type*} [PseudoMetricSpace E]
    {G : WeightedDigraph V} {pos : V → E}
    (hmet : G.IsMetricLowerBound pos)
    (hpos : ∀ u v c, G.weight u v = some c → 0 < c)
    (k : ℕ) {s t : V} (hfin : G.optDist s t ≠ ⊤) :
    ∃ st : AStarReopenState V,
      AStarReopenTrace G (G.lookAhead (WeightedDigraph.euclideanHeuristic pos t) ∅ k t) t
        (AStarReopenState.init
          (G.lookAhead (WeightedDigraph.euclideanHeuristic pos t) ∅ k t) s) st ∧
      t ∈ st.openSet ∧
      (∀ v ∈ st.openSet, st.fVal t ≤ st.fVal v) ∧
      st.gVal t = G.optDist s t :=
  astarReopen_terminates hpos (isAdmissible_lookAhead_empty_euclidean hmet k t) hfin

end AStarReopen

end Papers.arxiv_2208_00312
