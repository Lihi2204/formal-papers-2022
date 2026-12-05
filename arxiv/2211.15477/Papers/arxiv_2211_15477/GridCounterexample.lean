/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Bożyk, Oscar Defrain, Karolina
   Okrasa, Michał Pilipczuk, "On digraphs without onion star immersions", arXiv:2211.15477 (v1),
   https://arxiv.org/abs/2211.15477v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Network.DirectedImmersion

/-!
# Crossing Counterexample (`fig:counterex`)

Formalization under standard Lean axioms of the `k × k` crossing counterexample digraph
illustrating why large arc-connectivity between two terminals in both directions does not directly
yield opposing pairs of pairwise arc-disjoint walks without first routing through an intermediate
vertex.

## Main declarations

* `Papers.arxiv_2211_15477.GridCounterexampleVertex`,
  `Papers.arxiv_2211_15477.instFintypeGridCounterexampleVertex`.
* `Papers.arxiv_2211_15477.gridCounterexampleHom`,
  `Papers.arxiv_2211_15477.instFintypeGridCounterexampleHom`,
  `Papers.arxiv_2211_15477.instDecidableEqGridCounterexampleHom`,
  `Papers.arxiv_2211_15477.isLoopless_gridCounterexampleHom`.
* `Papers.arxiv_2211_15477.le_maxArcDisjointPaths_gridCounterexample_src_dst`,
  `Papers.arxiv_2211_15477.le_maxArcDisjointPaths_gridCounterexample_dst_src`.
* `Papers.arxiv_2211_15477.not_disjoint_arrows_gridCounterexample`.

## Source correspondence

Corresponds to `intro.tex`, `\label{fig:counterex}` (lines 46–52):
* `Papers.arxiv_2211_15477.GridCounterexampleVertex` and
  `Papers.arxiv_2211_15477.gridCounterexampleHom` construct the `k × k` vertex-split grid with
  terminals `src` and `dst`.
* `Papers.arxiv_2211_15477.le_maxArcDisjointPaths_gridCounterexample_src_dst` and
  `Papers.arxiv_2211_15477.le_maxArcDisjointPaths_gridCounterexample_dst_src` establish `k`
  pairwise arc-disjoint paths in each direction between `src` and `dst`.
* `Papers.arxiv_2211_15477.not_disjoint_arrows_gridCounterexample` proves that no `src`-to-`dst`
  walk is arrow-disjoint from any `dst`-to-`src` walk.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2211_15477

open TauCeti

private lemma isDirectedImmersion_of_injective_mapArc {W₁ W₂ : Type*}
    {H₁ : W₁ → W₁ → Type*} {H₂ : W₂ → W₂ → Type*} (f : W₁ → W₂) (hf : Function.Injective f)
    (mapArc : ∀ ⦃u w : W₁⦄, H₁ u w → H₂ (f u) (f w))
    (hmap : ∀ ⦃u w : W₁⦄, Function.Injective (mapArc (u := u) (w := w))) :
    IsDirectedImmersion H₁ H₂ f := by
  rw [isDirectedImmersion_iff]
  refine ⟨hf, fun {u w} e ↦ (ArrowWalk.nil (f u)).cons (mapArc e), fun _ _ _ ↦ by simp,
    fun {u₁ v₁ u₂ v₂} e₁ e₂ hne a ha₁ ha₂ ↦ ?_⟩
  simp only [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.mem_singleton]
    at ha₁ ha₂
  obtain ⟨hu, hrest⟩ := Sigma.mk.inj_iff.1 (ha₁.symm.trans ha₂); obtain rfl := hf hu
  obtain ⟨hv, he⟩ := Sigma.mk.inj_iff.1 (eq_of_heq hrest); obtain rfl := hf hv
  exact hne (by rw [hmap (eq_of_heq he)])

/-- Vertices of the `k × k` crossing counterexample digraph: terminals `src` and `dst`, together
with a split vertex pair `(top i j, bot i j)` at each grid cell `(i, j)`. -/
inductive GridCounterexampleVertex (k : ℕ) : Type
  | src | dst | top (i j : Fin k) | bot (i j : Fin k)
  deriving DecidableEq

/-- Finiteness of `GridCounterexampleVertex k`. -/
instance instFintypeGridCounterexampleVertex (k : ℕ) : Fintype (GridCounterexampleVertex k) :=
  Fintype.ofEquiv (Bool ⊕ ((Fin k × Fin k) ⊕ (Fin k × Fin k)))
    { toFun := fun w ↦ match w with
        | Sum.inl false => .src | Sum.inl true => .dst
        | Sum.inr (Sum.inl (i, j)) => .top i j | Sum.inr (Sum.inr (i, j)) => .bot i j
      invFun := fun w ↦ match w with
        | .src => Sum.inl false | .dst => Sum.inl true
        | .top i j => Sum.inr (Sum.inl (i, j)) | .bot i j => Sum.inr (Sum.inr (i, j))
      left_inv := fun w ↦ by rcases w with (⟨⟩ | ⟨⟩) | ⟨i, j⟩ | ⟨i, j⟩ <;> rfl
      right_inv := fun w ↦ by cases w <;> rfl }

/-- Arrow family of the `k × k` crossing counterexample: vertical arcs `top i j → bot i j`,
horizontal blue steps from `src` across each row `i` to `dst`, and vertical red steps from `dst`
down each column `j` to `src`. -/
@[expose] def gridCounterexampleHom (k : ℕ) :
    GridCounterexampleVertex k → GridCounterexampleVertex k → Type
  | .top i j, .bot i' j' => PLift (i = i' ∧ j = j')
  | .src, .top _ j => PLift (j.val = 0)
  | .bot i j, .top i' j' =>
      PLift ((i = i' ∧ j'.val = j.val + 1) ∨ (j = j' ∧ i'.val = i.val + 1))
  | .bot _ j, .dst => PLift (j.val + 1 = k)
  | .dst, .top i _ => PLift (i.val = 0)
  | .bot i _, .src => PLift (i.val + 1 = k)
  | _, _ => Empty

/-- Finiteness of the arc types of `gridCounterexampleHom k`. -/
instance instFintypeGridCounterexampleHom (k : ℕ) :
    ∀ u w : GridCounterexampleVertex k, Fintype (gridCounterexampleHom k u w)
  | .top _ _, .bot _ _ | .src, .top _ _ | .bot _ _, .top _ _
  | .bot _ _, .dst | .dst, .top _ _ | .bot _ _, .src => inferInstanceAs (Fintype (PLift _))
  | .src, .src | .src, .dst | .src, .bot _ _ | .dst, .src | .dst, .dst | .dst, .bot _ _
  | .top _ _, .src | .top _ _, .dst | .top _ _, .top _ _
  | .bot _ _, .bot _ _ => inferInstanceAs (Fintype Empty)

/-- Decidable equality on the arc types of `gridCounterexampleHom k`. -/
instance instDecidableEqGridCounterexampleHom (k : ℕ) :
    ∀ u w : GridCounterexampleVertex k, DecidableEq (gridCounterexampleHom k u w)
  | .top _ _, .bot _ _ | .src, .top _ _ | .bot _ _, .top _ _
  | .bot _ _, .dst | .dst, .top _ _ | .bot _ _, .src => fun ⟨_⟩ ⟨_⟩ ↦ isTrue rfl
  | .src, .src | .src, .dst | .src, .bot _ _ | .dst, .src | .dst, .dst | .dst, .bot _ _
  | .top _ _, .src | .top _ _, .dst | .top _ _, .top _ _
  | .bot _ _, .bot _ _ => inferInstanceAs (DecidableEq Empty)

/-- The crossing counterexample digraph is loopless. -/
theorem isLoopless_gridCounterexampleHom (k : ℕ) : IsLoopless (gridCounterexampleHom k) :=
  (isLoopless_iff _).2 fun w ↦ ⟨match w with | .src | .dst | .top _ _ | .bot _ _ => Empty.elim⟩

private def blueEntryArc {k : ℕ} (i : Fin k) (hj : 0 < k) :
    gridCounterexampleHom k .src (.top i ⟨0, hj⟩) := PLift.up rfl
private def blueVertArc {k : ℕ} (i j : Fin k) :
    gridCounterexampleHom k (.top i j) (.bot i j) := PLift.up ⟨rfl, rfl⟩
private def blueRightArc {k : ℕ} (i : Fin k) {j : ℕ} (hj : j + 1 < k) :
    gridCounterexampleHom k (.bot i ⟨j, Nat.lt_of_succ_lt hj⟩) (.top i ⟨j + 1, hj⟩) :=
  PLift.up (Or.inl ⟨rfl, rfl⟩)
private def blueExitArc {k : ℕ} (i : Fin k) :
    gridCounterexampleHom k
      (.bot i ⟨k - 1, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) zero_lt_one⟩) .dst :=
  PLift.up (Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))

private def bluePrefix {k : ℕ} (i : Fin k) :
    ∀ (j : ℕ) (hj : j < k), ArrowWalk (gridCounterexampleHom k) .src (.bot i ⟨j, hj⟩)
  | 0, hj =>
      ((ArrowWalk.nil (Q := gridCounterexampleHom k) GridCounterexampleVertex.src).cons
        (blueEntryArc i hj)).cons (blueVertArc i ⟨0, hj⟩)
  | j + 1, hj =>
      ((bluePrefix i j (Nat.lt_of_succ_lt hj)).cons (blueRightArc i hj)).cons
        (blueVertArc i ⟨j + 1, hj⟩)

private def blueWalk {k : ℕ} (i : Fin k) : ArrowWalk (gridCounterexampleHom k) .src .dst :=
  (bluePrefix i (k - 1) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) zero_lt_one)).cons
    (blueExitArc i)

private def rowOfBlueArc {k : ℕ} : (Σ u w, gridCounterexampleHom k u w) → Option (Fin k)
  | ⟨.src, .top i _, _⟩ | ⟨.top i _, .bot _ _, _⟩
  | ⟨.bot i _, .top _ _, _⟩ | ⟨.bot i _, .dst, _⟩ => some i
  | _ => none

private lemma rowOfBlueArc_bluePrefix {k : ℕ} (i : Fin k) :
    ∀ (j : ℕ) (hj : j < k) (a : Σ u w, gridCounterexampleHom k u w),
      a ∈ (bluePrefix i j hj).arrows → rowOfBlueArc a = some i
  | 0, _, _, ha => by
    dsimp only [bluePrefix] at ha
    rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
      List.mem_append, List.mem_singleton, List.mem_singleton] at ha
    rcases ha with rfl | rfl <;> rfl
  | j + 1, hj, a, ha => by
    dsimp only [bluePrefix] at ha
    rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_cons, List.mem_append, List.mem_append,
      List.mem_singleton, List.mem_singleton] at ha
    rcases ha with (ha | rfl) | rfl
    · exact rowOfBlueArc_bluePrefix i j (Nat.lt_of_succ_lt hj) a ha
    · rfl
    · rfl

/-- The `k × k` crossing counterexample contains `k` pairwise arc-disjoint paths from `src` to
`dst`. -/
theorem le_maxArcDisjointPaths_gridCounterexample_src_dst (k : ℕ) :
    k ≤ maxArcDisjointPaths (gridCounterexampleHom k) .src .dst := by
  have hrow : ∀ (i : Fin k) {a}, a ∈ (blueWalk i).arrows → rowOfBlueArc a = some i := by
    intro i a ha; dsimp only [blueWalk] at ha
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    exact ha.elim (rowOfBlueArc_bluePrefix i _ _ a) fun h ↦ h ▸ rfl
  rw [le_maxArcDisjointPaths_iff (by simp : GridCounterexampleVertex.src (k := k) ≠ .dst),
    hasArcDisjointPaths_iff_exists_arrowWalk]
  exact ⟨blueWalk, fun i₁ i₂ hne _ ha₁ ha₂ ↦
    hne (Option.some.inj ((hrow i₁ ha₁).symm.trans (hrow i₂ ha₂)))⟩

private def gridTranspose {k : ℕ} : GridCounterexampleVertex k → GridCounterexampleVertex k
  | .src => .dst | .dst => .src | .top i j => .top j i | .bot i j => .bot j i

private theorem isDirectedImmersion_gridTranspose (k : ℕ) :
    IsDirectedImmersion (gridCounterexampleHom k) (gridCounterexampleHom k) gridTranspose := by
  have hinv : Function.Involutive (gridTranspose (k := k)) := fun w ↦ by cases w <;> rfl
  let mapArc : ∀ ⦃u w : GridCounterexampleVertex k⦄,
      gridCounterexampleHom k u w → gridCounterexampleHom k (gridTranspose u) (gridTranspose w) :=
    fun {u w} e ↦ match u, w, e with
      | .top _ _, .bot _ _, ⟨⟨h₁, h₂⟩⟩ => ⟨⟨h₂, h₁⟩⟩
      | .bot _ _, .top _ _, ⟨h⟩ => ⟨h.symm⟩
      | .src, .top _ _, ⟨h⟩ | .bot _ _, .dst, ⟨h⟩ | .dst, .top _ _, ⟨h⟩ | .bot _ _, .src, ⟨h⟩ => ⟨h⟩
  refine isDirectedImmersion_of_injective_mapArc gridTranspose hinv.injective mapArc
    fun {u w} e₁ e₂ _ ↦ ?_
  match u, w, e₁, e₂ with
  | .top _ _, .bot _ _, ⟨_⟩, ⟨_⟩ | .src, .top _ _, ⟨_⟩, ⟨_⟩
  | .bot _ _, .top _ _, ⟨_⟩, ⟨_⟩ | .bot _ _, .dst, ⟨_⟩, ⟨_⟩
  | .dst, .top _ _, ⟨_⟩, ⟨_⟩ | .bot _ _, .src, ⟨_⟩, ⟨_⟩ => rfl

/-- The `k × k` crossing counterexample contains `k` pairwise arc-disjoint paths from `dst` to
`src`. -/
theorem le_maxArcDisjointPaths_gridCounterexample_dst_src (k : ℕ) :
    k ≤ maxArcDisjointPaths (gridCounterexampleHom k) .dst .src :=
  (le_maxArcDisjointPaths_gridCounterexample_src_dst k).trans
    ((isDirectedImmersion_gridTranspose k).maxArcDisjointPaths_le
      (by simp : GridCounterexampleVertex.src (k := k) ≠ .dst))

private abbrev gridVertArc {k : ℕ} (i j : Fin k) : Σ u w, gridCounterexampleHom k u w :=
  ⟨.top i j, .bot i j, PLift.up ⟨rfl, rfl⟩⟩

private def GridWalkInv {k : ℕ} {w : GridCounterexampleVertex k}
    (p : ArrowWalk (gridCounterexampleHom k) .src w) : Prop :=
  (∀ i' j' j : Fin k, gridVertArc i' j' ∈ p.arrows → j'.val = j.val + 1 →
    ∃ i : Fin k, i ≤ i' ∧ gridVertArc i j ∈ p.arrows) ∧
  (∀ i j : Fin k, w = .top i j →
    ∀ j₀ : Fin k, j₀ < j → ∃ i₀ : Fin k, i₀ ≤ i ∧ gridVertArc i₀ j₀ ∈ p.arrows) ∧
  (∀ i j : Fin k, w = .bot i j →
    ∀ j₀ : Fin k, j₀ ≤ j → ∃ i₀ : Fin k, i₀ ≤ i ∧ gridVertArc i₀ j₀ ∈ p.arrows) ∧
  (w = .dst → ∀ b : Fin k, ∃ i : Fin k, gridVertArc i b ∈ p.arrows)

private lemma grid_back_of_ne_top {k : ℕ} {u w : GridCounterexampleVertex k}
    (p₀ : ArrowWalk (gridCounterexampleHom k) .src u) (e : gridCounterexampleHom k u w)
    (ih : ∀ i' j' j : Fin k, gridVertArc i' j' ∈ p₀.arrows → j'.val = j.val + 1 →
      ∃ i ≤ i', gridVertArc i j ∈ p₀.arrows)
    (hnt : ∀ i j, u ≠ .top i j) (i₁ j₁ b : Fin k)
    (h : gridVertArc i₁ j₁ ∈ (p₀.cons e).arrows) (hb : j₁.val = b.val + 1) :
    ∃ i₀ ≤ i₁, gridVertArc i₀ b ∈ (p₀.cons e).arrows := by
  simp only [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at h ⊢
  rcases h with h | h
  · obtain ⟨i₀, hi₀, hm⟩ := ih i₁ j₁ b h hb; exact ⟨i₀, hi₀, Or.inl hm⟩
  · exact (hnt i₁ j₁ (Sigma.mk.inj_iff.1 h).1.symm).elim

private lemma grid_step_invariant {k : ℕ} {u w : GridCounterexampleVertex k}
    (p₀ : ArrowWalk (gridCounterexampleHom k) .src u) (e : gridCounterexampleHom k u w)
    (he_av : u ≠ .dst ∧ w ≠ .src) (ih : GridWalkInv p₀) : GridWalkInv (p₀.cons e) := by
  obtain ⟨ih_back, ih_top, ih_bot, -⟩ := ih
  have hcons : ∀ {a}, a ∈ (p₀.cons e).arrows ↔ a ∈ p₀.arrows ∨ a = ⟨u, w, e⟩ := by simp
  have hsub : ∀ {a}, a ∈ p₀.arrows → a ∈ (p₀.cons e).arrows := fun ha ↦ hcons.2 (Or.inl ha)
  match u, w, e with
  | .src, .top i j, ⟨hj0⟩ =>
    refine ⟨grid_back_of_ne_top p₀ _ ih_back fun _ _ h ↦ (by cases h), fun i' j' heq j₀ hj₀ ↦ ?_,
      fun _ _ h ↦ (by cases h), fun h ↦ (by cases h)⟩
    obtain ⟨rfl, rfl⟩ := GridCounterexampleVertex.top.inj heq
    exact absurd hj₀ (by simp [Fin.lt_def, hj0])
  | .top i j, .bot i' j', ⟨⟨hi, hj⟩⟩ =>
    subst hi; subst hj
    refine ⟨fun i₁ j₁ b h hb ↦ ?_, fun _ _ h ↦ (by cases h), fun i₁ j₁ heq j₀ hj₀ ↦ ?_,
      fun h ↦ (by cases h)⟩
    · rcases hcons.1 h with h | h
      · obtain ⟨i₀, hi₀, hm⟩ := ih_back i₁ j₁ b h hb; exact ⟨i₀, hi₀, hsub hm⟩
      · obtain ⟨rfl, rfl⟩ := GridCounterexampleVertex.top.inj (Sigma.mk.inj_iff.1 h).1
        obtain ⟨i₀, hi₀, hm⟩ := ih_top i₁ j₁ rfl b (by rw [Fin.lt_def]; omega)
        exact ⟨i₀, hi₀, hsub hm⟩
    · obtain ⟨rfl, rfl⟩ := GridCounterexampleVertex.bot.inj heq.symm
      rcases lt_or_eq_of_le hj₀ with hlt | rfl
      · obtain ⟨i₀, hi₀, hm⟩ := ih_top i₁ j₁ rfl j₀ hlt; exact ⟨i₀, hi₀, hsub hm⟩
      · exact ⟨i₁, le_rfl, hcons.2 (Or.inr rfl)⟩
  | .bot i j, .top i' j', ⟨hstep⟩ =>
    refine ⟨grid_back_of_ne_top p₀ _ ih_back fun _ _ h ↦ (by cases h), fun i₁ j₁ heq j₀ hj₀ ↦ ?_,
      fun _ _ h ↦ (by cases h), fun h ↦ (by cases h)⟩
    obtain ⟨rfl, rfl⟩ := GridCounterexampleVertex.top.inj heq
    rcases hstep with ⟨rfl, hj'⟩ | ⟨rfl, hi'⟩
    · obtain ⟨i₀, hi₀, hm⟩ :=
        ih_bot i j rfl j₀ (by rw [Fin.le_def]; rw [Fin.lt_def] at hj₀; omega)
      exact ⟨i₀, hi₀, hsub hm⟩
    · obtain ⟨i₀, hi₀, hm⟩ := ih_bot i j rfl j₀ (le_of_lt hj₀)
      exact ⟨i₀, le_trans hi₀ (by rw [Fin.le_def]; omega), hsub hm⟩
  | .bot i j, .dst, ⟨hjk⟩ =>
    refine ⟨grid_back_of_ne_top p₀ _ ih_back fun _ _ h ↦ (by cases h), fun _ _ h ↦ (by cases h),
      fun _ _ h ↦ (by cases h), fun _ b ↦ ?_⟩
    obtain ⟨i₀, -, hm⟩ := ih_bot i j rfl b (by rw [Fin.le_def]; omega); exact ⟨i₀, hsub hm⟩
  | .dst, .top _ _, _ => exact (he_av.1 rfl).elim
  | .bot _ _, .src, _ => exact (he_av.2 rfl).elim

private lemma grid_path_monotone_invariant {k : ℕ} {w : GridCounterexampleVertex k}
    (p : ArrowWalk (gridCounterexampleHom k) .src w)
    (havoid : ∀ a ∈ p.arrows, a.1 ≠ .dst ∧ a.2.1 ≠ .src) : GridWalkInv p := by
  induction p with
  | nil => exact ⟨fun _ _ _ h _ ↦ by simp at h, fun _ _ h ↦ (by cases h),
      fun _ _ h ↦ (by cases h), fun h ↦ (by cases h)⟩
  | @cons u w p₀ e ih =>
    exact grid_step_invariant p₀ e
      (havoid ⟨u, w, e⟩ (by change ⟨u, w, e⟩ ∈ (ArrowWalk.cons p₀ e).arrows; simp))
      (ih fun a ha ↦ havoid a (by change a ∈ (ArrowWalk.cons p₀ e).arrows; simp [ha]))

/-- In `gridCounterexampleHom k`, no walk from `src` to `dst` is arrow-disjoint from any walk from
`dst` to `src`. -/
theorem not_disjoint_arrows_gridCounterexample (k : ℕ)
    (p : ArrowWalk (gridCounterexampleHom k) .src .dst)
    (q : ArrowWalk (gridCounterexampleHom k) .dst .src) : ¬ p.arrows.Disjoint q.arrows := by
  intro hdisj
  obtain ⟨p', hp', hsub⟩ := p.exists_isPath_arrows_subset
  have havoid : ∀ a ∈ p'.arrows, a.1 ≠ .dst ∧ a.2.1 ≠ .src := fun a ha ↦ by
    refine ⟨?_, hp'.snd_ne_source_of_mem_arrows ha⟩
    have hr := ((ArrowWalk.isPath_reverse p').2 hp').snd_ne_source_of_mem_arrows
      (by rw [ArrowWalk.arrows_reverse, List.mem_reverse]; exact List.mem_map_of_mem ha)
    rw [reverseArrow_apply] at hr; exact hr
  obtain ⟨hback, -, -, hcov⟩ := grid_path_monotone_invariant p' havoid
  let U : Set (GridCounterexampleVertex k) :=
    {w | match w with
      | .dst => True | .src => False
      | .top a b => ∀ i : Fin k, gridVertArc i b ∈ p'.arrows → a ≤ i
      | .bot a b => ∀ i : Fin k, gridVertArc i b ∈ p'.arrows → a < i}
  have hreach : ReachableWithout {a | a ∈ p'.arrows} .dst .src :=
    reachableWithout_def.2 ⟨q, fun a ha₁ ha₂ ↦ hdisj (hsub ha₂) ha₁⟩
  refine hreach.mem_of_mem (C := U) trivial fun u w e hu he ↦ ?_
  match u, w, e with
  | .src, .top _ _, _ => exact hu.elim
  | .dst, .top a b, ⟨ha0⟩ => intro i _; rw [Fin.le_def, ha0]; exact Nat.zero_le _
  | .top a b, .bot a' b', ⟨⟨ha, hb⟩⟩ =>
    subst ha; subst hb; exact fun i hi ↦ lt_of_le_of_ne (hu i hi) fun hEq ↦ he (hEq ▸ hi)
  | .bot a b, .top a' b', ⟨hstep⟩ =>
    intro i' hi'
    rcases hstep with ⟨rfl, hb'⟩ | ⟨rfl, ha'⟩
    · obtain ⟨i, hii', hi⟩ := hback i' b' b hi' hb'; exact le_trans (le_of_lt (hu i hi)) hii'
    · have hlt := hu i' hi'; rw [Fin.lt_def] at hlt; rw [Fin.le_def]; omega
  | .bot _ _, .dst, _ => trivial
  | .bot a b, .src, ⟨hak⟩ =>
    obtain ⟨i, hi⟩ := hcov rfl b; have hlt := hu i hi; rw [Fin.lt_def] at hlt; omega

end Papers.arxiv_2211_15477
