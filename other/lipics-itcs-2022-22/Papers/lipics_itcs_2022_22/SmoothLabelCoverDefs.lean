module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay Bhattiprolu, Euiwoong Lee, and Madhur
   Tulsiani, "Separating the NP-Hardness of the Grothendieck Problem from the Little-Grothendieck
   Problem", lipics-itcs-2022-22, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.22. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Computability.PCP.Encoded.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Label Cover Instances and Structural Predicates (Section 2.4)

This module defines the Label Cover instances `mathcal{L} = (G, [R], [L], Sigma)` of Section 2.4 of
Bhattiprolu–Lee–Tulsiani (ITCS 2022) on top of the executable graph type
`Cslib.PCP.Encoded.Graph`, together with their satisfaction fraction `satFrac`, optimal value
`opt`, binary encoding `enc`, and structural properties: regularity, connectedness, `D`-to-1
projections, `J`-smoothness, and weak expansion.

## Main definitions

* `Papers.lipics_itcs_2022_22.SmoothLabelCover`: Label Cover instance with left alphabet `Fin R`
  and right alphabet `Fin L`, where each edge carries a pair of projection maps
  `(π_{e, 1}, π_{e, 2}) : (Fin R → Fin L) × (Fin R → Fin L)`.
* `Papers.lipics_itcs_2022_22.SmoothLabelCover.enc`: framed multi-tape TM encoding.
* `Papers.lipics_itcs_2022_22.SmoothLabelCover.satFrac`,
  `Papers.lipics_itcs_2022_22.SmoothLabelCover.opt`: labeling value and optimum `OPT(L)`.
* `Papers.lipics_itcs_2022_22.SmoothLabelCover.IsRegular`,
  `Papers.lipics_itcs_2022_22.SmoothLabelCover.IsConnected`,
  `Papers.lipics_itcs_2022_22.SmoothLabelCover.IsDToOne`,
  `Papers.lipics_itcs_2022_22.SmoothLabelCover.IsSmooth`,
  `Papers.lipics_itcs_2022_22.SmoothLabelCover.HasWeakExpansion`: structural properties of
  Theorem 2.7.
-/

public section

namespace Papers.lipics_itcs_2022_22

open Finset Cslib.PCP.Encoded Turing.MultiTapeTM
open scoped BigOperators

/-- A Label Cover instance `mathcal{L} = (G, [R], [L], Sigma)` in the sense of Section 2.4,
represented as an executable `Cslib.PCP.Encoded.Graph` whose edges carry endpoint projection pairs
`(π_{e, 1}, π_{e, 2}) : (Fin R → Fin L) × (Fin R → Fin L)`. -/
abbrev SmoothLabelCover (R L : ℕ) : Type :=
  Cslib.PCP.Encoded.Graph ((Fin R → Fin L) × (Fin R → Fin L))

namespace SmoothLabelCover

/-- Multi-tape Turing machine encoding of a `SmoothLabelCover R L` instance. -/
noncomputable abbrev enc (R L : ℕ) : SmoothLabelCover R L ↪ List Bool :=
  Graph.encoding (encPair (encPi (encFinEnum (Fin L))) (encPi (encFinEnum (Fin L))))

/-- A `SmoothLabelCover` instance is well-formed when it has at least one vertex, at least one
edge, and all edge endpoints lie in `Fin g.vertices`. -/
@[expose] def WellFormed {R L : ℕ} (g : SmoothLabelCover R L) : Prop :=
  0 < g.vertices ∧ 0 < g.edges.length ∧ ∀ e ∈ g.edges, e.src < g.vertices ∧ e.dst < g.vertices

/-- Every self-loop carries identical projections on its two endpoints (vacuously true for loopless
graphs and true for 2-step graphs of simple bipartite games). -/
@[expose] def IsSelfLoopTrivial {R L : ℕ} (g : SmoothLabelCover R L) : Prop :=
  ∀ e ∈ g.edges, e.src = e.dst → e.constraint.1 = e.constraint.2

/-- Every vertex has both out-degree `d` and in-degree `d` (with `d > 0`). -/
@[expose] def IsRegular {R L : ℕ} (g : SmoothLabelCover R L) (d : ℕ) : Prop :=
  0 < d ∧ ∀ v : Fin g.vertices,
    g.edges.countP (fun e => decide (e.src = v.val)) = d ∧
    g.edges.countP (fun e => decide (e.dst = v.val)) = d

/-- Undirected adjacency relation on `Fin g.vertices`. -/
@[expose] def Adj {R L : ℕ} (g : SmoothLabelCover R L) (x y : Fin g.vertices) : Prop :=
  ∃ e ∈ g.edges, (e.src = x.val ∧ e.dst = y.val) ∨ (e.src = y.val ∧ e.dst = x.val)

/-- The underlying undirected graph of `g` is connected. -/
@[expose] def IsConnected {R L : ℕ} (g : SmoothLabelCover R L) : Prop :=
  ∀ x y : Fin g.vertices, Relation.ReflTransGen g.Adj x y

/-- Every projection map `π_{e, 1}` and `π_{e, 2}` is `D`-to-1. -/
@[expose] def IsDToOne {R L : ℕ} (g : SmoothLabelCover R L) (D : ℕ) : Prop :=
  ∀ e ∈ g.edges, ∀ i : Fin L,
    #{j : Fin R | e.constraint.1 j = i} ≤ D ∧
    #{j : Fin R | e.constraint.2 j = i} ≤ D

/-- `J`-smoothness: for every vertex `v` and distinct labels `i ≠ j`, at most a `1 / J` fraction
of incident edges at `v` map `i` and `j` to the same right label. -/
@[expose] def IsSmooth {R L : ℕ} (g : SmoothLabelCover R L) (J : ℝ) : Prop :=
  0 < J ∧ ∀ v : Fin g.vertices, ∀ i j : Fin R, i ≠ j →
    (g.edges.countP (fun e =>
        decide (e.src = v.val ∧ e.constraint.1 i = e.constraint.1 j)) : ℝ) ≤
      (g.edges.countP (fun e => decide (e.src = v.val)) : ℝ) / J ∧
    (g.edges.countP (fun e =>
        decide (e.dst = v.val ∧ e.constraint.2 i = e.constraint.2 j)) : ℝ) ≤
      (g.edges.countP (fun e => decide (e.dst = v.val)) : ℝ) / J

/-- Weak expansion: for every subset `V' ⊆ V` of density `δ = |V'| / |V|`, the number of edges
with both endpoints in `V'` is at least `(δ² / 2) |E|`. -/
@[expose] def HasWeakExpansion {R L : ℕ} (g : SmoothLabelCover R L) : Prop :=
  ∀ V' : Finset (Fin g.vertices),
    (((V'.card : ℝ) / g.vertices) ^ 2 / 2) * g.edges.length ≤
      (g.edges.countP (fun e =>
        decide (e.src ∈ V'.image Fin.val ∧ e.dst ∈ V'.image Fin.val)) : ℝ)

/-- Fraction of edges satisfied by a vertex labeling `ℓ : Fin g.vertices → Fin R`. -/
@[expose] noncomputable def satFrac {R L : ℕ} (g : SmoothLabelCover R L)
    (ℓ : Fin g.vertices → Fin R) : ℝ :=
  (g.edges.countP (fun e =>
    if h : e.src < g.vertices ∧ e.dst < g.vertices then
      decide (e.constraint.1 (ℓ ⟨e.src, h.1⟩) = e.constraint.2 (ℓ ⟨e.dst, h.2⟩))
    else false) : ℝ) / g.edges.length

/-- Optimal fraction `OPT(L)` of edges satisfied by any vertex labeling. -/
@[expose] noncomputable def opt {R L : ℕ} (g : SmoothLabelCover R L) : ℝ :=
  ⨆ ℓ : Fin g.vertices → Fin R, g.satFrac ℓ

/-- Bundled structural validity for a Smooth Label Cover instance. -/
@[expose] def IsValid {R L : ℕ} (g : SmoothLabelCover R L) (d D : ℕ) (J : ℝ) : Prop :=
  g.WellFormed ∧ g.IsSelfLoopTrivial ∧ g.IsRegular d ∧ g.IsConnected ∧
    g.IsDToOne D ∧ g.IsSmooth J ∧ g.HasWeakExpansion

/-- Expression for `satFrac g ℓ` in terms of `List.countP` divided by `g.edges.length`. -/
theorem satFrac_eq {R L : ℕ} (g : SmoothLabelCover R L) (ℓ : Fin g.vertices → Fin R) :
    g.satFrac ℓ =
      (g.edges.countP (fun e =>
        if h : e.src < g.vertices ∧ e.dst < g.vertices then
          decide (e.constraint.1 (ℓ ⟨e.src, h.1⟩) = e.constraint.2 (ℓ ⟨e.dst, h.2⟩))
        else false) : ℝ) / g.edges.length :=
  rfl

/-- `satFrac` is always nonnegative. -/
theorem satFrac_nonneg {R L : ℕ} (g : SmoothLabelCover R L) (ℓ : Fin g.vertices → Fin R) :
    0 ≤ g.satFrac ℓ := by
  unfold satFrac; positivity

/-- `satFrac` is always at most `1`. -/
theorem satFrac_le_one {R L : ℕ} (g : SmoothLabelCover R L) (ℓ : Fin g.vertices → Fin R) :
    g.satFrac ℓ ≤ 1 := by
  unfold satFrac
  rcases Nat.eq_zero_or_pos g.edges.length with h0 | hpos
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast hpos)]
    exact_mod_cast List.countP_le_length

/-- Every labeling's satisfaction fraction is at most `opt g`. -/
theorem satFrac_le_opt {R L : ℕ} (g : SmoothLabelCover R L) (ℓ : Fin g.vertices → Fin R) :
    g.satFrac ℓ ≤ g.opt :=
  le_ciSup ((Set.finite_range _).bddAbove) ℓ

/-- `opt g ≤ s` holds when `R > 0` and every labeling satisfies at most an `s` fraction of edges. -/
theorem opt_le_of_forall {R L : ℕ} [NeZero R] (g : SmoothLabelCover R L) {s : ℝ}
    (h : ∀ ℓ : Fin g.vertices → Fin R, g.satFrac ℓ ≤ s) : g.opt ≤ s :=
  ciSup_le h

/-- `opt g` is achieved by some deterministic labeling when `R > 0`. -/
theorem exists_satFrac_eq_opt {R L : ℕ} [NeZero R] (g : SmoothLabelCover R L) :
    ∃ ℓ : Fin g.vertices → Fin R, g.satFrac ℓ = g.opt :=
  exists_eq_ciSup_of_finite

/-- `opt g` is always at most `1` when `R > 0`. -/
theorem opt_le_one {R L : ℕ} [NeZero R] (g : SmoothLabelCover R L) : g.opt ≤ 1 :=
  opt_le_of_forall g fun ℓ => satFrac_le_one g ℓ

/-- `opt g` is nonnegative when `R > 0`. -/
theorem opt_nonneg {R L : ℕ} [NeZero R] (g : SmoothLabelCover R L) : 0 ≤ g.opt := by
  obtain ⟨ℓ, hℓ⟩ := exists_satFrac_eq_opt g
  rw [← hℓ]; exact satFrac_nonneg g ℓ

/-- For a well-formed instance with `R > 0`, `opt g = 1` iff some labeling satisfies every edge. -/
theorem opt_eq_one_iff {R L : ℕ} [NeZero R] {g : SmoothLabelCover R L} (hwf : g.WellFormed) :
    g.opt = 1 ↔ ∃ ℓ : Fin g.vertices → Fin R,
      ∀ e ∈ g.edges, ∀ (hu : e.src < g.vertices) (hv : e.dst < g.vertices),
        e.constraint.1 (ℓ ⟨e.src, hu⟩) = e.constraint.2 (ℓ ⟨e.dst, hv⟩) := by
  have hm_pos : (0 : ℝ) < g.edges.length := by exact_mod_cast hwf.2.1
  constructor
  · intro hopt
    obtain ⟨ℓ, hℓ⟩ := exists_satFrac_eq_opt g
    rw [hopt] at hℓ
    refine ⟨ℓ, fun e he hu hv => ?_⟩
    unfold satFrac at hℓ
    have hcnt : (g.edges.countP (fun e =>
        if h : e.src < g.vertices ∧ e.dst < g.vertices then
          decide (e.constraint.1 (ℓ ⟨e.src, h.1⟩) = e.constraint.2 (ℓ ⟨e.dst, h.2⟩))
        else false) : ℕ) = g.edges.length := by
      have : (g.edges.countP (fun e =>
          if h : e.src < g.vertices ∧ e.dst < g.vertices then
            decide (e.constraint.1 (ℓ ⟨e.src, h.1⟩) = e.constraint.2 (ℓ ⟨e.dst, h.2⟩))
          else false) : ℝ) = g.edges.length := by
        rwa [div_eq_one_iff_eq hm_pos.ne'] at hℓ
      exact_mod_cast this
    have hall := List.countP_eq_length.mp hcnt e he
    simp only [hu, hv, and_self, ↓reduceDIte, decide_eq_true_eq] at hall
    exact hall
  · rintro ⟨ℓ, hℓ⟩
    refine le_antisymm (opt_le_one g) ?_
    refine le_trans ?_ (satFrac_le_opt g ℓ)
    unfold satFrac
    have hcnt : g.edges.countP (fun e =>
        if h : e.src < g.vertices ∧ e.dst < g.vertices then
          decide (e.constraint.1 (ℓ ⟨e.src, h.1⟩) = e.constraint.2 (ℓ ⟨e.dst, h.2⟩))
        else false) = g.edges.length := by
      rw [List.countP_eq_length]
      intro e he
      have ⟨hu, hv⟩ := hwf.2.2 e he
      simp [hu, hv, hℓ e he hu hv]
    rw [hcnt, div_self hm_pos.ne']

/-- Counting via `List.countP` equals cardinality of the filtered `Fin l.length` index set. -/
theorem countP_eq_card_fin {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p = #{i : Fin l.length | p (l.get i) = true} := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.countP_cons, Finset.card_filter]
    have hsum : (∑ i : Fin (as.length + 1), if p ((a :: as).get i) = true then 1 else 0) =
        (if p a = true then 1 else 0) +
          ∑ i : Fin as.length, if p (as.get i) = true then 1 else 0 :=
      Fin.sum_univ_succ (f := fun i : Fin (as.length + 1) =>
        if p ((a :: as).get i) = true then 1 else 0)
    change List.countP p as + (if p a = true then 1 else 0) =
      ∑ i : Fin (as.length + 1), if p ((a :: as).get i) = true then 1 else 0
    rw [hsum, ← Finset.card_filter, ← ih]
    cases p a <;> simp [Nat.add_comm]

/-- Total edge count of a well-formed `d`-regular instance equals `g.vertices * d`. -/
theorem length_edges_of_regular {R L : ℕ} {g : SmoothLabelCover R L} {d : ℕ}
    (hwf : g.WellFormed) (hreg : g.IsRegular d) :
    g.edges.length = g.vertices * d := by
  have hsum : ∑ v : Fin g.vertices, g.edges.countP (fun e => decide (e.src = v.val)) =
      g.edges.length := by
    have h1 : ∀ v : Fin g.vertices,
        g.edges.countP (fun e => decide (e.src = v.val)) =
          #{i : Fin g.edges.length | (g.edges.get i).src = v.val} := fun v => by
      simpa using countP_eq_card_fin g.edges (fun e => decide (e.src = v.val))
    simp_rw [h1, Finset.card_filter]
    rw [Finset.sum_comm]
    have hpt (i : Fin g.edges.length) :
        ∑ v : Fin g.vertices, (if (g.edges.get i).src = v.val then (1 : ℕ) else 0) = 1 := by
      have hi : (g.edges.get i).src < g.vertices := (hwf.2.2 _ (List.get_mem _ _)).1
      rw [Finset.sum_eq_single ⟨(g.edges.get i).src, hi⟩]
      · simp
      · intro v _ hne
        split_ifs with h
        · exact absurd (Fin.ext h.symm) hne
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hpt]
    simp
  have hdeg : ∑ v : Fin g.vertices, g.edges.countP (fun e => decide (e.src = v.val)) =
      g.vertices * d := by
    simp [fun v => (hreg.2 v).1]
  omega

end SmoothLabelCover

end Papers.lipics_itcs_2022_22
