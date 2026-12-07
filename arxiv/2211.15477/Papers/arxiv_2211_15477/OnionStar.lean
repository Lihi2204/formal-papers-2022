/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Bożyk, Oscar Defrain, Karolina
   Okrasa, Michał Pilipczuk, "On digraphs without onion star immersions", arXiv:2211.15477 (v2),
   https://arxiv.org/abs/2211.15477v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphImmersion.Clique
public import PaperLib.Combinatorics.Ramsey.BipartiteRamsey
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Papers.arxiv_2211_15477.Defs

import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.Graph.Connectivity.Menger.Edge

/-!
# Directed Onions, Onion Stars, Wollan's Lemma, and Extremal Preliminaries

Formalization under standard Lean axioms of the directed and undirected preliminaries for
directed immersions of onion stars:

1. **Directed onion and rooted onion trails**: trail equivalence, reversal duality, and
   unrooted immersion for `Papers.arxiv_2211_15477.HasOnionImmersionWith`.
2. **The `t`-onion star**: `t = 0` base case, reversal self-duality, antitonicity in `t`,
   assembly from pairwise arc-disjoint onion trails, and rooted onion immersions on every
   center-leaf pair.
3. **Menger's theorem (`thm:menger`)**: cut-size attainment and characterization for
   `maxArcDisjointPaths`.
4. **Richness of the `t`-onion star (`obs:rich-onion`)**: finite multidigraphs on `≤ t` vertices
   with degree bounds `(outdeg ≤ 2 ∧ indeg ≤ 1) ∨ (indeg ≤ 2 ∧ outdeg ≤ 1)` immerse into
   `Papers.arxiv_2211_15477.onionStarHom t`.
5. **Wollan's clique immersion theorem (`lem:Wollan-no-cut`)**: `t + 1` pairwise
   `t^2`-edge-reachable vertices in a finite simple graph yield a `K_t`-immersion.
6. **Thomason's bipartite Ramsey bound (`thm:thomasen`) and Kővári–Sós–Turán (`thm:kst`)**:
   diagonal bipartite Ramsey upper bound, balanced complete bipartite subgraph threshold for
   finite simple graphs, and bipartite density criterion for finite binary relations.
7. **Nontrivial witnesses**: positive and negative witnesses for
   `HasDirectedImmersion (onionStarHom 1)` and `HasOnionImmersionWith`.

## Main declarations

* `Papers.arxiv_2211_15477.hasOnionImmersionWith_iff_exists_isOnionTrails`,
  `Papers.arxiv_2211_15477.hasOnionImmersionWith_reverse_iff`,
  `Papers.arxiv_2211_15477.HasOnionImmersionWith.hasDirectedImmersion`.
* `Papers.arxiv_2211_15477.hasDirectedImmersion_onionStar_zero`,
  `Papers.arxiv_2211_15477.hasDirectedImmersion_onionStar_reverse_iff`,
  `Papers.arxiv_2211_15477.HasDirectedImmersion.onionStar_anti`,
  `Papers.arxiv_2211_15477.hasDirectedImmersion_onionStar_of_onions`,
  `Papers.arxiv_2211_15477.hasOnionImmersionWith_onionStar_outLeaf`,
  `Papers.arxiv_2211_15477.hasOnionImmersionWith_onionStar_inLeaf`.
* `Papers.arxiv_2211_15477.exists_cut_cutSize_eq_maxArcDisjointPaths`,
  `Papers.arxiv_2211_15477.le_maxArcDisjointPaths_iff_forall_cutSize`.
* `Papers.arxiv_2211_15477.hasDirectedImmersion_onionStar_of_degree_le`.
* `Papers.arxiv_2211_15477.hasCliqueImmersion_of_isEdgeReachable_sq`.
* `Papers.arxiv_2211_15477.isBipartiteRamsey_two_pow_mul_pred_add_one`,
  `Papers.arxiv_2211_15477.bipartiteRamsey_le`,
  `Papers.arxiv_2211_15477.exists_kovari_sos_turan`,
  `Papers.arxiv_2211_15477.exists_complete_bipartite_of_rel_card_gt`.
* `Papers.arxiv_2211_15477.exists_hasDirectedImmersion_onionStar_one_and_not`,
  `Papers.arxiv_2211_15477.exists_hasOnionImmersionWith_and_not`.

## Source correspondence

Corresponds to `intro.tex` and `prelim.tex`:
* `prelim.tex`, `\label{thm:menger}` (lines 35–38):
  `Papers.arxiv_2211_15477.exists_cut_cutSize_eq_maxArcDisjointPaths`,
  `Papers.arxiv_2211_15477.le_maxArcDisjointPaths_iff_forall_cutSize`.
* `prelim.tex` (lines 52–67) and `intro.tex`, `\label{fig:onion-star-intro}`:
  `Papers.arxiv_2211_15477.hasOnionImmersionWith_iff_exists_isOnionTrails`,
  `Papers.arxiv_2211_15477.hasOnionImmersionWith_reverse_iff`,
  `Papers.arxiv_2211_15477.HasOnionImmersionWith.hasDirectedImmersion`,
  `Papers.arxiv_2211_15477.hasDirectedImmersion_onionStar_zero`,
  `Papers.arxiv_2211_15477.hasDirectedImmersion_onionStar_reverse_iff`,
  `Papers.arxiv_2211_15477.HasDirectedImmersion.onionStar_anti`,
  `Papers.arxiv_2211_15477.hasDirectedImmersion_onionStar_of_onions`,
  `Papers.arxiv_2211_15477.hasOnionImmersionWith_onionStar_outLeaf`,
  `Papers.arxiv_2211_15477.hasOnionImmersionWith_onionStar_inLeaf`.
* `intro.tex`, `\label{obs:rich-onion}` (lines 21–23):
  `Papers.arxiv_2211_15477.hasDirectedImmersion_onionStar_of_degree_le`.
* `intro.tex`, `\label{lem:Wollan-no-cut}` (lines 29–31):
  `Papers.arxiv_2211_15477.hasCliqueImmersion_of_isEdgeReachable_sq`.
* `prelim.tex`, `\label{thm:thomasen}` (lines 80–82):
  `Papers.arxiv_2211_15477.isBipartiteRamsey_two_pow_mul_pred_add_one`,
  `Papers.arxiv_2211_15477.bipartiteRamsey_le`.
* `prelim.tex`, `\label{thm:kst}` (lines 86–88):
  `Papers.arxiv_2211_15477.exists_kovari_sos_turan`,
  `Papers.arxiv_2211_15477.exists_complete_bipartite_of_rel_card_gt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2211_15477

open TauCeti SimpleGraph PaperLib.SimpleGraph Finset

universe u v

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

/-! ### 1. Directed Onion and Rooted Onion Trails -/

section DirectedOnion

variable {V : Type u} {Q : V → V → Type v} {source sink : V}

private def tripleArrows {α : Type*} (a b c : List α) : Fin 3 → List α
  | 0 => a | 1 => b | 2 => c

private lemma triple_disjoint_of_isOnionTrails {s r : V} {p₀ p₁ : ArrowWalk Q s r}
    {q : ArrowWalk Q r s} (h : IsOnionTrails Q s r p₀ p₁ q) {k₁ k₂ : Fin 3} (hk : k₁ ≠ k₂) :
    (tripleArrows p₀.arrows p₁.arrows q.arrows k₁).Disjoint
      (tripleArrows p₀.arrows p₁.arrows q.arrows k₂) := by
  obtain ⟨-, -, -, -, h₁₂, h₁q, h₂q⟩ := (isOnionTrails_iff _ _ _ _ _ _).1 h
  fin_cases k₁ <;> fin_cases k₂
  all_goals first
    | exact (hk rfl).elim
    | exact h₁₂ | exact h₁₂.symm
    | exact h₁q | exact h₁q.symm
    | exact h₂q | exact h₂q.symm

/-- A rooted onion immersion with given `source` and `sink` is equivalent to the existence of three
pairwise arrow-disjoint onion trails between them. -/
theorem hasOnionImmersionWith_iff_exists_isOnionTrails :
    HasOnionImmersionWith Q source sink ↔
      ∃ (p₁ p₂ : ArrowWalk Q source sink) (q : ArrowWalk Q sink source),
        IsOnionTrails Q source sink p₁ p₂ q := by
  rw [hasOnionImmersionWith_iff, isDirectedImmersion_iff]
  constructor
  · rintro ⟨hinj, P, htrail, hdisj⟩
    have hne : source ≠ sink := fun h ↦ (by decide : (1 : Fin 2) ≠ 0) (hinj (by simpa using h))
    refine ⟨P (u := 1) (v := 0) (0 : Fin 2), P (u := 1) (v := 0) (1 : Fin 2),
      P (u := 0) (v := 1) (), (isOnionTrails_iff _ _ _ _ _ _).2 ⟨hne, htrail _, htrail _,
        htrail _, hdisj (u₁ := 1) (v₁ := 0) (0 : Fin 2) (u₂ := 1) (v₂ := 0) (1 : Fin 2)
          (by decide),
        hdisj (u₁ := 1) (v₁ := 0) (0 : Fin 2) (u₂ := 0) (v₂ := 1) () (by decide),
        hdisj (u₁ := 1) (v₁ := 0) (1 : Fin 2) (u₂ := 0) (v₂ := 1) () (by decide)⟩⟩
  · rintro ⟨p₁, p₂, q, h⟩
    obtain ⟨hne, hp₁, hp₂, hq, -, -, -⟩ := (isOnionTrails_iff _ _ _ _ _ _).1 h
    let P : ∀ ⦃u w : Fin 2⦄, onionHom u w →
        ArrowWalk Q (if u = 0 then sink else source) (if w = 0 then sink else source) :=
      fun {u w} e ↦ match u, w, e with
        | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => p₁ | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => p₂ | ⟨0, _⟩, ⟨1, _⟩, () => q
    let code : (Σ u w, onionHom u w) → Fin 3
      | ⟨⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩⟩ => 0 | ⟨⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩⟩ => 1 | ⟨⟨0, _⟩, ⟨1, _⟩, ()⟩ => 2
    have hcode : Function.Injective code := Function.LeftInverse.injective
      (g := fun | (0 : Fin 3) => ⟨1, 0, (0 : Fin 2)⟩ | 1 => ⟨1, 0, (1 : Fin 2)⟩ | 2 => ⟨0, 1, ()⟩)
      fun ⟨u, w, e⟩ ↦ match u, w, e with
        | ⟨1, _⟩, ⟨0, _⟩, e => by fin_cases e <;> rfl
        | ⟨0, _⟩, ⟨1, _⟩, () => rfl
    have hPa : ∀ {u w} (e : onionHom u w),
        (P e).arrows = tripleArrows p₁.arrows p₂.arrows q.arrows (code ⟨u, w, e⟩) := fun {u w} e ↦
      match u, w, e with
      | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨1, _⟩, () => rfl
    refine ⟨fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [hne, hne.symm], P,
      fun {u w} e ↦ ?_, fun {u₁ v₁ u₂ v₂} e₁ e₂ hneq ↦ ?_⟩
    · match u, w, e with
      | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => exact hp₁
      | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => exact hp₂
      | ⟨0, _⟩, ⟨1, _⟩, () => exact hq
    · rw [hPa e₁, hPa e₂]; exact triple_disjoint_of_isOnionTrails h fun hc ↦ hneq (hcode hc)

/-- Reversing all arrows swaps the source and sink of a rooted onion immersion. -/
@[simp]
theorem hasOnionImmersionWith_reverse_iff :
    HasOnionImmersionWith (ReverseHom Q) source sink ↔ HasOnionImmersionWith Q sink source := by
  simp only [hasOnionImmersionWith_iff_exists_isOnionTrails]
  exact ⟨fun ⟨p₁, p₂, q, h⟩ ↦ ⟨p₁.reverse, p₂.reverse, q.reverse, h.reverse⟩,
    fun ⟨p₁, p₂, q, h⟩ ↦ ⟨p₁.reverse, p₂.reverse, q.reverse, h.reverse⟩⟩

/-- Every rooted onion immersion yields a directed immersion of `onionHom`. -/
theorem HasOnionImmersionWith.hasDirectedImmersion (h : HasOnionImmersionWith Q source sink) :
    HasDirectedImmersion onionHom Q := by
  rw [hasOnionImmersionWith_iff] at h
  exact (hasDirectedImmersion_iff _ _).2 ⟨_, h⟩

end DirectedOnion

/-! ### 2. The `t`-Onion Star -/

section OnionStar

/-- The `0`-onion star (a single isolated center vertex) immerses into any arrow family on a
nonempty vertex type. -/
theorem hasDirectedImmersion_onionStar_zero {V : Type u} [Nonempty V] (Q : V → V → Type v) :
    HasDirectedImmersion (onionStarHom 0) Q := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hcenter : ∀ w : OnionStarVertex 0, w = .center := fun w ↦ by
    cases w with | center => rfl | outLeaf i => exact i.elim0 | inLeaf i => exact i.elim0
  have hempty : ∀ u w : OnionStarVertex 0, IsEmpty (onionStarHom 0 u w) := fun u w ↦ by
    rw [hcenter u, hcenter w]; exact inferInstanceAs (IsEmpty Empty)
  exact (hasDirectedImmersion_iff _ _).2 ⟨fun _ ↦ v₀, (isDirectedImmersion_iff _ _ _).2
    ⟨fun u w _ ↦ (hcenter u).trans (hcenter w).symm, fun {u w} e ↦ (hempty u w).elim e,
      fun {u w} e ↦ (hempty u w).elim e, fun {u₁ v₁} _ _ e ↦ (hempty u₁ v₁).elim e⟩⟩

private def onionStarSwap {t : ℕ} : OnionStarVertex t → OnionStarVertex t
  | .center => .center | .outLeaf i => .inLeaf i | .inLeaf i => .outLeaf i

private theorem hasDirectedImmersion_onionStar_reverse_self (t : ℕ) :
    HasDirectedImmersion (onionStarHom t) (ReverseHom (onionStarHom t)) := by
  have hinv : Function.Involutive (onionStarSwap (t := t)) := fun w ↦ by cases w <;> rfl
  let mapArc : ∀ ⦃u w : OnionStarVertex t⦄,
      onionStarHom t u w → ReverseHom (onionStarHom t) (onionStarSwap u) (onionStarSwap w) :=
    fun {u w} e ↦ match u, w, e with
      | .center, .outLeaf _, a | .inLeaf _, .center, a => a
      | .outLeaf _, .center, () | .center, .inLeaf _, () => ()
  refine (hasDirectedImmersion_iff _ _).2
    ⟨onionStarSwap, isDirectedImmersion_of_injective_mapArc onionStarSwap hinv.injective mapArc
      fun {u w} e₁ e₂ h ↦ ?_⟩
  match u, w, e₁, e₂ with
  | .center, .outLeaf _, _, _ | .inLeaf _, .center, _, _ => exact h
  | .outLeaf _, .center, (), () | .center, .inLeaf _, (), () => rfl

/-- Immersion of the `t`-onion star is invariant under full arrow reversal. -/
@[simp]
theorem hasDirectedImmersion_onionStar_reverse_iff {V : Type u} {Q : V → V → Type v} {t : ℕ} :
    HasDirectedImmersion (onionStarHom t) (ReverseHom Q) ↔
      HasDirectedImmersion (onionStarHom t) Q := by
  have hdir : ∀ {R : V → V → Type v}, HasDirectedImmersion (onionStarHom t) R →
      HasDirectedImmersion (onionStarHom t) (ReverseHom R) := fun h ↦
    (hasDirectedImmersion_onionStar_reverse_self t).trans (hasDirectedImmersion_reverse_iff.2 h)
  exact ⟨hdir, hdir⟩

private def onionStarCastLE {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : OnionStarVertex t₁ → OnionStarVertex t₂
  | .center => .center | .outLeaf i => .outLeaf (Fin.castLE h i)
  | .inLeaf i => .inLeaf (Fin.castLE h i)

private theorem hasDirectedImmersion_onionStar_of_le {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    HasDirectedImmersion (onionStarHom t₁) (onionStarHom t₂) := by
  have hinj : Function.Injective (onionStarCastLE h) := fun u w huw ↦ by
    cases u <;> cases w <;> simp only [onionStarCastLE, reduceCtorEq,
      OnionStarVertex.outLeaf.injEq, OnionStarVertex.inLeaf.injEq] at huw ⊢
    · exact Fin.castLE_injective h huw
    · exact Fin.castLE_injective h huw
  let mapArc : ∀ ⦃u w : OnionStarVertex t₁⦄,
      onionStarHom t₁ u w → onionStarHom t₂ (onionStarCastLE h u) (onionStarCastLE h w) :=
    fun {u w} e ↦ match u, w, e with
      | .center, .outLeaf _, a | .inLeaf _, .center, a => a
      | .outLeaf _, .center, () | .center, .inLeaf _, () => ()
  refine (hasDirectedImmersion_iff _ _).2
    ⟨onionStarCastLE h, isDirectedImmersion_of_injective_mapArc (onionStarCastLE h) hinj mapArc
      fun {u w} e₁ e₂ heq ↦ ?_⟩
  match u, w, e₁, e₂ with
  | .center, .outLeaf _, _, _ | .inLeaf _, .center, _, _ => exact heq
  | .outLeaf _, .center, (), () | .center, .inLeaf _, (), () => rfl

/-- Antitonicity of `t`-onion star immersion in `t`: if `t₁ ≤ t₂` and `Q` contains a `t₂`-onion
star immersion, then `Q` contains a `t₁`-onion star immersion. -/
theorem HasDirectedImmersion.onionStar_anti {V : Type u} {Q : V → V → Type v} {t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) (h : HasDirectedImmersion (onionStarHom t₂) Q) :
    HasDirectedImmersion (onionStarHom t₁) Q :=
  (hasDirectedImmersion_onionStar_of_le hle).trans h

private def onionStarArcCode {t : ℕ} : (Σ u w, onionStarHom t u w) → (Fin t ⊕ Fin t) × Fin 3
  | ⟨.center, .outLeaf i, ⟨0, _⟩⟩ => (Sum.inl i, 0)
  | ⟨.center, .outLeaf i, ⟨1, _⟩⟩ => (Sum.inl i, 1)
  | ⟨.outLeaf i, .center, ()⟩ => (Sum.inl i, 2)
  | ⟨.inLeaf j, .center, ⟨0, _⟩⟩ => (Sum.inr j, 0)
  | ⟨.inLeaf j, .center, ⟨1, _⟩⟩ => (Sum.inr j, 1)
  | ⟨.center, .inLeaf j, ()⟩ => (Sum.inr j, 2)

private lemma onionStarArcCode_injective (t : ℕ) :
    Function.Injective (onionStarArcCode (t := t)) :=
  Function.LeftInverse.injective
    (g := fun
      | (Sum.inl i, (0 : Fin 3)) => ⟨.center, .outLeaf i, (0 : Fin 2)⟩
      | (Sum.inl i, 1) => ⟨.center, .outLeaf i, (1 : Fin 2)⟩
      | (Sum.inl i, 2) => ⟨.outLeaf i, .center, ()⟩
      | (Sum.inr j, 0) => ⟨.inLeaf j, .center, (0 : Fin 2)⟩
      | (Sum.inr j, 1) => ⟨.inLeaf j, .center, (1 : Fin 2)⟩
      | (Sum.inr j, 2) => ⟨.center, .inLeaf j, ()⟩)
    fun ⟨u, w, e⟩ ↦ match u, w, e with
      | .center, .outLeaf _, e | .inLeaf _, .center, e => by fin_cases e <;> rfl
      | .outLeaf _, .center, () | .center, .inLeaf _, () => rfl

/-- Assembly of a `t`-onion star immersion from a center `x`, `t` pairwise distinct out-leaves
`y i`, `t` pairwise distinct in-leaves `z j` disjoint from `y`, and pairwise arc-disjoint onion
trail triples on `(x, y i)` and `(z j, x)`. -/
theorem hasDirectedImmersion_onionStar_of_onions {V : Type u} {Q : V → V → Type v} {t : ℕ}
    (x : V) (y z : Fin t → V) (hy : Function.Injective y) (hz : Function.Injective z)
    (hyz : ∀ i j, y i ≠ z j)
    (out₁ out₂ : ∀ i, ArrowWalk Q x (y i)) (outBack : ∀ i, ArrowWalk Q (y i) x)
    (in₁ in₂ : ∀ j, ArrowWalk Q (z j) x) (inBack : ∀ j, ArrowWalk Q x (z j))
    (hout : ∀ i, IsOnionTrails Q x (y i) (out₁ i) (out₂ i) (outBack i))
    (hin : ∀ j, IsOnionTrails Q (z j) x (in₁ j) (in₂ j) (inBack j))
    (hout_disj : ∀ i₁ i₂, i₁ ≠ i₂ →
      ((out₁ i₁).arrows ++ (out₂ i₁).arrows ++ (outBack i₁).arrows).Disjoint
        ((out₁ i₂).arrows ++ (out₂ i₂).arrows ++ (outBack i₂).arrows))
    (hin_disj : ∀ j₁ j₂, j₁ ≠ j₂ →
      ((in₁ j₁).arrows ++ (in₂ j₁).arrows ++ (inBack j₁).arrows).Disjoint
        ((in₁ j₂).arrows ++ (in₂ j₂).arrows ++ (inBack j₂).arrows))
    (hout_in_disj : ∀ i j,
      ((out₁ i).arrows ++ (out₂ i).arrows ++ (outBack i).arrows).Disjoint
        ((in₁ j).arrows ++ (in₂ j).arrows ++ (inBack j).arrows)) :
    HasDirectedImmersion (onionStarHom t) Q := by
  have hout_ne : ∀ i, x ≠ y i := fun i ↦ ((isOnionTrails_iff _ _ _ _ _ _).1 (hout i)).1
  have hin_ne : ∀ j, z j ≠ x := fun j ↦ ((isOnionTrails_iff _ _ _ _ _ _).1 (hin j)).1
  let f : OnionStarVertex t → V
    | .center => x | .outLeaf i => y i | .inLeaf j => z j
  have hfinj : Function.Injective f := fun u w huw ↦ by
    cases u <;> cases w
    · rfl
    · exact (hout_ne _ huw).elim
    · exact (hin_ne _ huw.symm).elim
    · exact (hout_ne _ huw.symm).elim
    · exact congrArg OnionStarVertex.outLeaf (hy huw)
    · exact (hyz _ _ huw).elim
    · exact (hin_ne _ huw).elim
    · exact (hyz _ _ huw.symm).elim
    · exact congrArg OnionStarVertex.inLeaf (hz huw)
  let P : ∀ ⦃u w : OnionStarVertex t⦄, onionStarHom t u w → ArrowWalk Q (f u) (f w) :=
    fun {u w} e ↦ match u, w, e with
      | .center, .outLeaf i, ⟨0, _⟩ => out₁ i | .center, .outLeaf i, ⟨1, _⟩ => out₂ i
      | .outLeaf i, .center, () => outBack i | .inLeaf j, .center, ⟨0, _⟩ => in₁ j
      | .inLeaf j, .center, ⟨1, _⟩ => in₂ j | .center, .inLeaf j, () => inBack j
  let arrowsOf : (Fin t ⊕ Fin t) × Fin 3 → List (Σ a b, Q a b)
    | (Sum.inl i, k) => tripleArrows (out₁ i).arrows (out₂ i).arrows (outBack i).arrows k
    | (Sum.inr j, k) => tripleArrows (in₁ j).arrows (in₂ j).arrows (inBack j).arrows k
  have hP_arrows : ∀ {u w} (e : onionStarHom t u w),
      (P e).arrows = arrowsOf (onionStarArcCode ⟨u, w, e⟩) := fun {u w} e ↦ by
    match u, w, e with
    | .center, .outLeaf _, ⟨0, _⟩ | .center, .outLeaf _, ⟨1, _⟩ | .outLeaf _, .center, ()
    | .inLeaf _, .center, ⟨0, _⟩ | .inLeaf _, .center, ⟨1, _⟩ | .center, .inLeaf _, () => rfl
  let leafArrows : Fin t ⊕ Fin t → List (Σ a b, Q a b)
    | Sum.inl i => (out₁ i).arrows ++ (out₂ i).arrows ++ (outBack i).arrows
    | Sum.inr j => (in₁ j).arrows ++ (in₂ j).arrows ++ (inBack j).arrows
  have harrow_sub : ∀ s k, arrowsOf (s, k) ⊆ leafArrows s := fun s k ↦ by
    rcases s with i | j <;> fin_cases k
    all_goals first
      | exact List.Subset.trans (List.subset_append_left _ _) (List.subset_append_left _ _)
      | exact List.Subset.trans (List.subset_append_right _ _) (List.subset_append_left _ _)
      | exact List.subset_append_right _ _
  have hleaf_disj : ∀ s₁ s₂, s₁ ≠ s₂ → (leafArrows s₁).Disjoint (leafArrows s₂) := by
    rintro (i₁ | j₁) (i₂ | j₂) hne
    · exact hout_disj i₁ i₂ fun h ↦ hne (congrArg Sum.inl h)
    · exact hout_in_disj i₁ j₂
    · exact (hout_in_disj i₂ j₁).symm
    · exact hin_disj j₁ j₂ fun h ↦ hne (congrArg Sum.inr h)
  refine (hasDirectedImmersion_iff _ _).2 ⟨f, (isDirectedImmersion_iff _ _ _).2
    ⟨hfinj, P, fun {u w} e ↦ ?_, fun {u₁ v₁ u₂ v₂} e₁ e₂ hne ↦ ?_⟩⟩
  · match u, w, e with
    | .center, .outLeaf i, ⟨0, _⟩ => exact ((isOnionTrails_iff _ _ _ _ _ _).1 (hout i)).2.1
    | .center, .outLeaf i, ⟨1, _⟩ => exact ((isOnionTrails_iff _ _ _ _ _ _).1 (hout i)).2.2.1
    | .outLeaf i, .center, () => exact ((isOnionTrails_iff _ _ _ _ _ _).1 (hout i)).2.2.2.1
    | .inLeaf j, .center, ⟨0, _⟩ => exact ((isOnionTrails_iff _ _ _ _ _ _).1 (hin j)).2.1
    | .inLeaf j, .center, ⟨1, _⟩ => exact ((isOnionTrails_iff _ _ _ _ _ _).1 (hin j)).2.2.1
    | .center, .inLeaf j, () => exact ((isOnionTrails_iff _ _ _ _ _ _).1 (hin j)).2.2.2.1
  · rw [hP_arrows e₁, hP_arrows e₂]
    have hcode : onionStarArcCode ⟨u₁, v₁, e₁⟩ ≠ onionStarArcCode ⟨u₂, v₂, e₂⟩ :=
      fun h ↦ hne (onionStarArcCode_injective t h)
    rcases hc₁ : onionStarArcCode ⟨u₁, v₁, e₁⟩ with ⟨s₁, k₁⟩
    rcases hc₂ : onionStarArcCode ⟨u₂, v₂, e₂⟩ with ⟨s₂, k₂⟩
    rw [hc₁, hc₂] at hcode
    by_cases hs : s₁ = s₂
    · subst hs; have hk : k₁ ≠ k₂ := fun h ↦ hcode (h ▸ rfl)
      rcases s₁ with i | j
      · exact triple_disjoint_of_isOnionTrails (hout i) hk
      · exact triple_disjoint_of_isOnionTrails (hin j) hk
    · exact fun _ h₁ h₂ ↦ hleaf_disj s₁ s₂ hs (harrow_sub s₁ k₁ h₁) (harrow_sub s₂ k₂ h₂)

/-- For every `i : Fin t`, the induced subdigraph on `{center, outLeaf i}` in `onionStarHom t`
is a rooted onion with source `center` and sink `outLeaf i`. -/
theorem hasOnionImmersionWith_onionStar_outLeaf (t : ℕ) (i : Fin t) :
    HasOnionImmersionWith (onionStarHom t) .center (.outLeaf i) := by
  let f : Fin 2 → OnionStarVertex t := fun a ↦ if a = 0 then .outLeaf i else .center
  have hf : Function.Injective f := fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [f]
  let mapArc : ∀ ⦃u w : Fin 2⦄, onionHom u w → onionStarHom t (f u) (f w) :=
    fun {u w} e ↦ match u, w, e with
      | ⟨1, _⟩, ⟨0, _⟩, e => e
      | ⟨0, _⟩, ⟨1, _⟩, () => ()
  rw [hasOnionImmersionWith_iff]
  refine isDirectedImmersion_of_injective_mapArc f hf mapArc fun {u w} e₁ e₂ h ↦ ?_
  match u, w, e₁, e₂ with
  | ⟨1, _⟩, ⟨0, _⟩, _, _ => exact h
  | ⟨0, _⟩, ⟨1, _⟩, (), () => rfl

/-- For every `j : Fin t`, the induced subdigraph on `{center, inLeaf j}` in `onionStarHom t`
is a rooted onion with source `inLeaf j` and sink `center`. -/
theorem hasOnionImmersionWith_onionStar_inLeaf (t : ℕ) (j : Fin t) :
    HasOnionImmersionWith (onionStarHom t) (.inLeaf j) .center := by
  let f : Fin 2 → OnionStarVertex t := fun a ↦ if a = 0 then .center else .inLeaf j
  have hf : Function.Injective f := fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [f]
  let mapArc : ∀ ⦃u w : Fin 2⦄, onionHom u w → onionStarHom t (f u) (f w) :=
    fun {u w} e ↦ match u, w, e with
      | ⟨1, _⟩, ⟨0, _⟩, e => e
      | ⟨0, _⟩, ⟨1, _⟩, () => ()
  rw [hasOnionImmersionWith_iff]
  refine isDirectedImmersion_of_injective_mapArc f hf mapArc fun {u w} e₁ e₂ h ↦ ?_
  match u, w, e₁, e₂ with
  | ⟨1, _⟩, ⟨0, _⟩, _, _ => exact h
  | ⟨0, _⟩, ⟨1, _⟩, (), () => rfl

end OnionStar

/-! ### 3. Menger's Theorem (`thm:menger`) -/

section Menger

/-- **Menger's theorem (`thm:menger`, attainment form)**: for distinct vertices `x ≠ y` in a
finite multidigraph, there exists an `x`–`y` cut `A` whose outgoing cut size equals
`maxArcDisjointPaths Q x y`. -/
theorem exists_cut_cutSize_eq_maxArcDisjointPaths {V : Type u} (Q : V → V → Type v) [Finite V]
    [∀ u w, Finite (Q u w)] {x y : V} (hxy : x ≠ y) :
    ∃ A : Finset V, x ∈ A ∧ y ∉ A ∧ cutSize Q A = maxArcDisjointPaths Q x y :=
  TauCeti.exists_cut_cutSize_eq_maxArcDisjointPaths Q hxy

/-- **Menger's theorem (`thm:menger`, cut-size characterization)**: for distinct vertices `x ≠ y` in
a finite multidigraph, `k ≤ maxArcDisjointPaths Q x y` iff every `x`–`y` cut has outgoing size at
least `k`. -/
theorem le_maxArcDisjointPaths_iff_forall_cutSize {V : Type u} {Q : V → V → Type v} [Finite V]
    [∀ u w, Finite (Q u w)] {x y : V} (hxy : x ≠ y) {k : ℕ} :
    k ≤ maxArcDisjointPaths Q x y ↔ ∀ A : Finset V, x ∈ A → y ∉ A → k ≤ cutSize Q A :=
  TauCeti.le_maxArcDisjointPaths_iff_forall_cutSize hxy

end Menger

/-! ### 4. Richness of the `t`-Onion Star (`obs:rich-onion`) -/

section RichOnion

/-- Any finite multidigraph `H` on at most `t` vertices in which every vertex has either outdegree
at most `2` and indegree at most `1`, or indegree at most `2` and outdegree at most `1`, immerses
into the `t`-onion star `onionStarHom t`. -/
theorem hasDirectedImmersion_onionStar_of_degree_le {W : Type*} [Fintype W]
    (H : W → W → Type*) [∀ u w, Fintype (H u w)] {t : ℕ} (hcard : Fintype.card W ≤ t)
    (hdeg : ∀ w : W,
      (Fintype.card (Σ z, H w z) ≤ 2 ∧ Fintype.card (Σ u, H u w) ≤ 1) ∨
      (Fintype.card (Σ u, H u w) ≤ 2 ∧ Fintype.card (Σ z, H w z) ≤ 1)) :
    HasDirectedImmersion H (onionStarHom t) := by
  classical
  obtain ⟨embW⟩ :=
    Function.Embedding.nonempty_of_card_le (α := W) (β := Fin t) (by simpa using hcard)
  let cond (w : W) : Prop := Fintype.card (Σ z, H w z) ≤ 2 ∧ Fintype.card (Σ u, H u w) ≤ 1
  let f : W → OnionStarVertex t := fun w ↦ if cond w then .inLeaf (embW w) else .outLeaf (embW w)
  have hf_ne : ∀ w : W, f w ≠ .center := fun w ↦ by dsimp only [f]; split_ifs <;> simp
  have hf_inj : Function.Injective f := fun w₁ w₂ h ↦ by
    by_cases h₁ : cond w₁ <;> by_cases h₂ : cond w₂
    · simp only [f, h₁, h₂, ↓reduceIte, OnionStarVertex.inLeaf.injEq] at h; exact embW.injective h
    · simp only [f, h₁, h₂, ↓reduceIte, reduceCtorEq] at h
    · simp only [f, h₁, h₂, ↓reduceIte, reduceCtorEq] at h
    · simp only [f, h₁, h₂, ↓reduceIte, OnionStarVertex.outLeaf.injEq] at h; exact embW.injective h
  have hout_emb : ∀ w : W, Nonempty ((Σ z, H w z) ↪ onionStarHom t (f w) .center) := fun w ↦
    Function.Embedding.nonempty_of_card_le <| by
      by_cases hw : cond w
      · rw [show f w = .inLeaf (embW w) by simp only [f, hw, ↓reduceIte]]
        change Fintype.card (Σ z, H w z) ≤ Fintype.card (Fin 2); simpa using hw.1
      · rw [show f w = .outLeaf (embW w) by simp only [f, hw, ↓reduceIte]]
        change Fintype.card (Σ z, H w z) ≤ Fintype.card Unit
        simpa using ((hdeg w).resolve_left hw).2
  have hin_emb : ∀ w : W, Nonempty ((Σ u, H u w) ↪ onionStarHom t .center (f w)) := fun w ↦
    Function.Embedding.nonempty_of_card_le <| by
      by_cases hw : cond w
      · rw [show f w = .inLeaf (embW w) by simp only [f, hw, ↓reduceIte]]
        change Fintype.card (Σ u, H u w) ≤ Fintype.card Unit; simpa using hw.2
      · rw [show f w = .outLeaf (embW w) by simp only [f, hw, ↓reduceIte]]
        change Fintype.card (Σ u, H u w) ≤ Fintype.card (Fin 2)
        simpa using ((hdeg w).resolve_left hw).1
  let outE (w : W) := (hout_emb w).some
  let inE (w : W) := (hin_emb w).some
  let P : ∀ ⦃u w : W⦄, H u w → ArrowWalk (onionStarHom t) (f u) (f w) :=
    fun {u w} e ↦ ((ArrowWalk.nil (f u)).cons (outE u ⟨w, e⟩)).cons (inE w ⟨u, e⟩)
  refine (hasDirectedImmersion_iff _ _).2 ⟨f, (isDirectedImmersion_iff _ _ _).2
    ⟨hf_inj, P, fun {u w} e ↦ ?_, fun {u₁ v₁ u₂ v₂} e₁ e₂ hne a ha₁ ha₂ ↦ ?_⟩⟩
  · simp only [P, ArrowWalk.isTrail_cons, ArrowWalk.isTrail_nil, ArrowWalk.arrows_cons,
      ArrowWalk.arrows_nil, List.nil_append, List.not_mem_nil, not_false_eq_true, and_self,
      List.mem_singleton, true_and]
    exact fun heq ↦ hf_ne u (Sigma.mk.inj_iff.1 heq).1.symm
  · simp only [P, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.mem_append,
      List.mem_singleton] at ha₁ ha₂
    rcases ha₁ with rfl | rfl <;> rcases ha₂ with h | h
    · obtain ⟨hu, hrest⟩ := Sigma.mk.inj_iff.1 h; obtain rfl := hf_inj hu
      obtain ⟨-, he⟩ := Sigma.mk.inj_iff.1 (eq_of_heq hrest)
      obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.1 ((outE u₁).injective (eq_of_heq he)); exact hne rfl
    · exact hf_ne u₁ (Sigma.mk.inj_iff.1 h).1
    · exact hf_ne u₂ (Sigma.mk.inj_iff.1 h).1.symm
    · obtain ⟨-, hv⟩ := Sigma.mk.inj_iff.1 h
      obtain ⟨hv', he⟩ := Sigma.mk.inj_iff.1 (eq_of_heq hv); obtain rfl := hf_inj hv'
      obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.1 ((inE v₁).injective (eq_of_heq he)); exact hne rfl

end RichOnion

/-! ### 5. Wollan's Clique Immersion Theorem (`lem:Wollan-no-cut`) -/

section Wollan

private def wollanAuxGraph {V : Type*} (G : SimpleGraph V) {t : ℕ} (v : Fin t ↪ V) :
    Graph (Option V) (Sym2 V ⊕ (Fin t × Fin (t - 1))) where
  vertexSet := Set.univ
  IsLink e x y := match e, x, y with
    | Sum.inl s, some a, some b => s = s(a, b) ∧ G.Adj a b
    | Sum.inr (i, _), none, some a | Sum.inr (i, _), some a, none => a = v i
    | _, _, _ => False
  isLink_symm := fun e _ ↦ ⟨fun x y h ↦ by
    rcases e with s | ⟨i, r⟩ <;> cases x <;> cases y <;> simp_all [Sym2.eq_swap, adj_comm]⟩
  eq_or_eq_of_isLink_of_isLink := fun e x y a b h₁ h₂ ↦ by
    rcases e with s | ⟨i, r⟩ <;> cases x <;> cases y <;> cases a <;> cases b
    all_goals try exact False.elim h₁
    all_goals try exact False.elim h₂
    · rcases h₁ with ⟨rfl, -⟩; rcases h₂ with ⟨hs, -⟩
      exact (Sym2.eq_iff.1 hs).elim (fun ⟨h, _⟩ ↦ Or.inl (congrArg some h))
        (fun ⟨h, _⟩ ↦ Or.inr (congrArg some h))
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr (congrArg some (h₁.trans h₂.symm))
    · exact Or.inl (congrArg some (h₁.trans h₂.symm))
  left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _

private def liftSimpleWalkToAux {V : Type*} {G : SimpleGraph V} {t : ℕ} {v : Fin t ↪ V}
    {F : Set (Sym2 V ⊕ (Fin t × Fin (t - 1)))} :
    ∀ {a b : V}, (G.deleteEdges (Sum.inl ⁻¹' F)).Walk a b →
      ((wollanAuxGraph G v).deleteEdges F).Walk (some a) (some b)
  | _, _, .nil => .nil
  | a, _, .cons (v := b) hadj p => Graph.Walk.cons (y := some b) (Sum.inl s(a, b))
      (by rw [Graph.deleteEdges_isLink]; exact ⟨⟨rfl, (deleteEdges_adj.1 hadj).1⟩,
        (deleteEdges_adj.1 hadj).2⟩) (liftSimpleWalkToAux p)

private def auxWalkToSimple {V : Type*} {G : SimpleGraph V} {t : ℕ} {v : Fin t ↪ V} :
    ∀ {a b : V} (p : (wollanAuxGraph G v).Walk (some a) (some b)), none ∉ p.support → G.Walk a b
  | _, _, .nil, _ => .nil
  | _, _, .cons (y := none) _ _ p, hnone =>
      (hnone (by
        rw [Graph.Walk.support_cons]; exact List.mem_cons_of_mem _ p.start_mem_support)).elim
  | _, _, .cons (y := some _) (Sum.inl _) h p, hnone =>
      .cons h.2 (auxWalkToSimple p fun hm ↦
        hnone (by rw [Graph.Walk.support_cons]; exact List.mem_cons_of_mem _ hm))
  | _, _, .cons (y := some _) (Sum.inr _) h _, _ => False.elim h

private lemma auxWalkToSimple_edges {V : Type*} {G : SimpleGraph V} {t : ℕ} {v : Fin t ↪ V} :
    ∀ {a b : V} (p : (wollanAuxGraph G v).Walk (some a) (some b)) (hnone : none ∉ p.support)
      {e : Sym2 V}, e ∈ (auxWalkToSimple p hnone).edges → Sum.inl e ∈ p.edges
  | _, _, .nil, _, _, he => by simp [auxWalkToSimple] at he
  | _, _, .cons (y := none) _ _ p, hnone, _, _ =>
      (hnone (by
        rw [Graph.Walk.support_cons]; exact List.mem_cons_of_mem _ p.start_mem_support)).elim
  | _, _, .cons (y := some _) (Sum.inl _) h p, hnone, _, he => by
      simp only [auxWalkToSimple, Walk.edges_cons, List.mem_cons] at he
      simp only [Graph.Walk.edges_cons, List.mem_cons]
      exact he.elim (fun hr ↦ Or.inl (congrArg Sum.inl (hr ▸ h.1.symm)))
        (fun hm ↦ Or.inr (auxWalkToSimple_edges p _ hm))
  | _, _, .cons (y := some _) (Sum.inr _) h _, _, _, _ => False.elim h

private def wollanSlot {t : ℕ} {i j : Fin t} (hij : i ≠ j) : Fin (t - 1) :=
  if h : j.val < i.val then ⟨j.val, by omega⟩ else ⟨j.val - 1, by omega⟩

private lemma wollanSlot_inj {t : ℕ} {i j₁ j₂ : Fin t} (h₁ : i ≠ j₁) (h₂ : i ≠ j₂)
    (heq : wollanSlot h₁ = wollanSlot h₂) : j₁ = j₂ := by
  have hval := congrArg Fin.val heq
  have hne₁ : j₁.val ≠ i.val := fun h ↦ h₁ (Fin.ext h.symm)
  have hne₂ : j₂.val ≠ i.val := fun h ↦ h₂ (Fin.ext h.symm)
  simp only [wollanSlot] at hval
  split_ifs at hval <;> apply Fin.ext <;> dsimp only at hval <;> omega

/-- **Wollan's clique immersion theorem**: if a finite simple graph `G` has a vertex set `X` of
cardinality `t + 1` whose distinct vertices are pairwise `t^2`-edge-reachable, then `G` contains a
`K_t`-immersion. -/
theorem hasCliqueImmersion_of_isEdgeReachable_sq {V : Type*} [Finite V]
    (G : SimpleGraph V) (t : ℕ) {X : Finset V} (hX : X.card = t + 1)
    (hconn : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.IsEdgeReachable (t ^ 2) x y) :
    G.HasCliqueImmersion t := by
  classical
  rcases t with _ | _ | t'
  · exact G.hasCliqueImmersion_zero
  · obtain ⟨x₀, _⟩ := Finset.card_pos.1 (by omega : 0 < X.card)
    have : Nonempty V := ⟨x₀⟩; exact G.hasCliqueImmersion_one
  set t : ℕ := t' + 2
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 (by omega : 0 < X.card)
  have hcard_erase : Fintype.card ↥(X.erase x₀) = t := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hx₀, hX]; omega
  let eX : Fin t ≃ ↥(X.erase x₀) := (Fintype.equivFinOfCardEq hcard_erase).symm
  let v : Fin t ↪ V := ⟨fun i ↦ (eX i).1, Subtype.val_injective.comp eX.injective⟩
  let G' := wollanAuxGraph G v
  have hreach : G'.IsEdgeReachable (t * (t - 1)) none (some x₀) := by
    rw [Graph.isEdgeReachable_def]; intro F hF
    have hex_edge : ∃ p : Fin t × Fin (t - 1), Sum.inr p ∉ F := by
      by_contra hall; push Not at hall
      have hle : ((t * (t - 1) : ℕ) : ℕ∞) ≤ F.encard := calc
        ((t * (t - 1) : ℕ) : ℕ∞) = ENat.card (Fin t × Fin (t - 1)) := by
          simp [ENat.card_eq_coe_fintype_card]
        _ = (Set.range (Sum.inr : Fin t × Fin (t - 1) → Sym2 V ⊕ _)).encard :=
          Sum.inr_injective.encard_range.symm
        _ ≤ F.encard := Set.encard_le_encard fun _ ⟨p, hp⟩ ↦ hp ▸ hall p
      exact not_lt_of_ge hle hF
    obtain ⟨⟨i, r⟩, hir⟩ := hex_edge
    have hstep : (G'.deleteEdges F).Reachable none (some (v i)) :=
      Graph.IsLink.reachable (e := Sum.inr (i, r))
        (by rw [Graph.deleteEdges_isLink]; exact ⟨rfl, hir⟩)
    have hF₀ : (Sum.inl ⁻¹' F : Set (Sym2 V)).encard < (t ^ 2 : ℕ) := by
      have hle1 : (Sum.inl ⁻¹' F : Set (Sym2 V)).encard ≤ F.encard := by
        rw [← Sum.inl_injective.encard_image]
        exact Set.encard_le_encard (Set.image_preimage_subset _ _)
      have hle2 : ((t * (t - 1) : ℕ) : ℕ∞) ≤ ((t ^ 2 : ℕ) : ℕ∞) := by
        exact_mod_cast (by rw [sq]; exact Nat.mul_le_mul_left t (Nat.sub_le t 1))
      exact lt_of_le_of_lt hle1 (lt_of_lt_of_le hF hle2)
    obtain ⟨w⟩ := hconn (v i) (Finset.mem_of_mem_erase (eX i).2) x₀ hx₀
      (Finset.mem_erase.1 (eX i).2).1 hF₀
    exact hstep.trans ((liftSimpleWalkToAux w).reachable (by simp [wollanAuxGraph]))
  have : Finite G'.vertexSet := Subtype.finite
  have : Finite G'.edgeSet := Subtype.finite
  obtain ⟨P, hP_path, hP_disj⟩ :=
    (Graph.isEdgeReachable_iff_exists_paths (G := G') (Set.mem_univ none) (t * (t - 1))).1 hreach
  have hfirst_ex : ∀ m : Fin (t * (t - 1)),
      ∃ (i : Fin t) (r : Fin (t - 1)) (q : G.Walk (v i) x₀),
        Sum.inr (i, r) ∈ (P m).edges ∧ ∀ e ∈ q.edges, Sum.inl e ∈ (P m).edges := fun m ↦ by
    cases hm : P m with
    | @cons _ y _ e he tail =>
      have hnone : none ∉ tail.support := ((Graph.Walk.isPath_cons e he tail).1 (hm ▸ hP_path m)).2
      rcases e with _ | ⟨i, r⟩
      · cases y <;> exact False.elim he
      · cases y with
        | none => exact False.elim he
        | some a =>
          have ha : a = v i := he; subst ha
          refine ⟨i, r, auxWalkToSimple tail hnone, by simp, fun f hf ↦ ?_⟩
          rw [Graph.Walk.edges_cons]
          exact List.mem_cons_of_mem _ (auxWalkToSimple_edges tail hnone hf)
  let firstPair : Fin (t * (t - 1)) → Fin t × Fin (t - 1) :=
    fun m ↦ ((hfirst_ex m).choose, (hfirst_ex m).choose_spec.choose)
  have hfirst_mem : ∀ m, Sum.inr (firstPair m) ∈ (P m).edges :=
    fun m ↦ (hfirst_ex m).choose_spec.choose_spec.choose_spec.1
  have hfirst_bij : Function.Bijective firstPair :=
    (Fintype.bijective_iff_injective_and_card firstPair).2
      ⟨fun m₁ m₂ heq ↦ by_contra fun hne ↦ hP_disj hne (hfirst_mem m₁) (heq ▸ hfirst_mem m₂),
        by simp [Fintype.card_prod]⟩
  let invEquiv : Fin t × Fin (t - 1) ≃ Fin (t * (t - 1)) :=
    (Equiv.ofBijective firstPair hfirst_bij).symm
  have hQ_ex : ∀ i : Fin t, ∀ r : Fin (t - 1),
      ∃ q : G.Walk (v i) x₀, ∀ e ∈ q.edges, Sum.inl e ∈ (P (invEquiv (i, r))).edges := by
    intro i r; let m := invEquiv (i, r)
    have hi : (hfirst_ex m).choose = i :=
      congrArg Prod.fst ((Equiv.ofBijective firstPair hfirst_bij).apply_symm_apply (i, r))
    exact ⟨(hfirst_ex m).choose_spec.choose_spec.choose.copy (congrArg v hi) rfl, fun e he ↦ by
      rw [Walk.edges_copy] at he; exact (hfirst_ex m).choose_spec.choose_spec.choose_spec.2 e he⟩
  let Q (i : Fin t) (r : Fin (t - 1)) : G.Walk (v i) x₀ := (hQ_ex i r).choose
  let R : ∀ ⦃i j : Fin t⦄, (⊤ : SimpleGraph (Fin t)).Adj i j → G.Walk (v i) (v j) :=
    fun {i j} h ↦ ((Q i (wollanSlot h)).append (Q j (wollanSlot h.symm)).reverse).toPath
  have hR_edges : ∀ ⦃i j : Fin t⦄ (h : (⊤ : SimpleGraph (Fin t)).Adj i j) {e : Sym2 V},
      e ∈ (R h).edges → Sum.inl e ∈ (P (invEquiv (i, wollanSlot h))).edges ∨
        Sum.inl e ∈ (P (invEquiv (j, wollanSlot h.symm))).edges := fun {i j} h e he ↦ by
    have he' := Walk.edges_toPath_subset_edges _ he
    rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at he'
    exact he'.imp ((hQ_ex i _).choose_spec e) ((hQ_ex j _).choose_spec e)
  refine ⟨v, IsImmersion.of_unsymmetrized v.injective R (fun _ _ _ ↦ (Walk.toPath _).2) ?_⟩
  intro i₁ j₁ i₂ j₂ h₁ h₂ hne e he₁ he₂
  have hpair_eq : ∀ {a₁ b₁ a₂ b₂ : Fin t} (ha₁ : a₁ ≠ b₁) (ha₂ : a₂ ≠ b₂),
      Sum.inl e ∈ (P (invEquiv (a₁, wollanSlot ha₁))).edges →
      Sum.inl e ∈ (P (invEquiv (a₂, wollanSlot ha₂))).edges → s(a₁, b₁) = s(a₂, b₂) := by
    intro a₁ b₁ a₂ b₂ ha₁ ha₂ hm₁ hm₂
    obtain ⟨rfl, hsl⟩ := Prod.mk.inj (invEquiv.injective
      (by_contra fun hdiff ↦ hP_disj hdiff hm₁ hm₂))
    rw [wollanSlot_inj ha₁ ha₂ hsl]
  rcases hR_edges h₁ he₁ with hm₁ | hm₁ <;> rcases hR_edges h₂ he₂ with hm₂ | hm₂
  · exact hne (hpair_eq h₁ h₂ hm₁ hm₂)
  · exact hne ((hpair_eq h₁ h₂.symm hm₁ hm₂).trans Sym2.eq_swap)
  · exact hne (Sym2.eq_swap.trans (hpair_eq h₁.symm h₂ hm₁ hm₂))
  · exact hne (Sym2.eq_swap.trans ((hpair_eq h₁.symm h₂.symm hm₁ hm₂).trans Sym2.eq_swap))

end Wollan

/-! ### 6. Thomason's Bipartite Ramsey Theorem (`thm:thomasen`) and Kővári–Sós–Turán (`thm:kst`) -/

section ThomasonAndKovariSosTuran

/-- **Thomason's theorem (`thm:thomasen`, predicate form)**: for every `n ≥ 1`, every balanced
bipartite graph on `2 * (2 ^ n * (n - 1) + 1)` vertices contains an `n × n` complete or
anti-complete bipartite subgraph between its two parts. -/
theorem isBipartiteRamsey_two_pow_mul_pred_add_one {n : ℕ} (hn : 1 ≤ n) :
    IsBipartiteRamsey (2 ^ n * (n - 1) + 1) n :=
  PaperLib.SimpleGraph.isBipartiteRamsey_two_pow_mul_pred_add_one hn

/-- **Thomason's theorem (`thm:thomasen`, Ramsey number bound)**: for every `n ≥ 1`, the diagonal
bipartite Ramsey number satisfies `bipartiteRamsey n ≤ 2 ^ n * (n - 1) + 1`. -/
theorem bipartiteRamsey_le {n : ℕ} (hn : 1 ≤ n) :
    bipartiteRamsey n ≤ 2 ^ n * (n - 1) + 1 :=
  PaperLib.SimpleGraph.bipartiteRamsey_le hn

/-- **Kővári–Sós–Turán theorem**: there exists a strictly positive constant function `c : ℕ → ℝ`
such that every `n`-vertex simple graph (`1 ≤ n`) with at least `c k * n ^ (2 - 1 / k)` edges
(`1 ≤ k`) contains `K_{k, k}` as a subgraph. -/
theorem exists_kovari_sos_turan :
    ∃ c : ℕ → ℝ, (∀ k, 0 < c k) ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ},
        1 ≤ k → 1 ≤ Fintype.card V →
        c k * (Fintype.card V : ℝ) ^ (2 - 1 / (k : ℝ)) ≤ (#G.edgeFinset : ℝ) →
        (completeBipartiteGraph (Fin k) (Fin k)).IsContained G := by
  refine ⟨fun k ↦ (k : ℝ) + 1, fun k ↦ by positivity, fun {V} _ G _ k hk hn hedge ↦ ?_⟩
  by_contra hfree
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set n : ℕ := Fintype.card V
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn_real
  have hinv_le : (1 : ℝ) / (k : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hk_real
  have htwo_le : (2 * #G.edgeFinset : ℝ) ≤ (zarankiewicz n n k k : ℝ) := by
    have h1 := card_edgeFinset_le_extremalNumber (H := completeBipartiteGraph (Fin k) (Fin k)) hfree
    have h2 : 2 * extremalNumber n (completeBipartiteGraph (Fin k) (Fin k)) ≤
        zarankiewicz n n k k :=
      two_mul_extremalNumber_le_zarankiewicz_symm (Fintype.card_fin k) (Fintype.card_fin k)
    exact_mod_cast (Nat.mul_le_mul_left 2 h1).trans h2
  have hz := zarankiewicz_le n n k k hk hk
  have hnpow : (n : ℝ) * (n : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) = (n : ℝ) ^ (2 - 1 / (k : ℝ)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hcoeff : ((k : ℝ) - 1) ^ ((1 : ℝ) / (k : ℝ)) ≤ (k : ℝ) :=
    (Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le hk_real hinv_le).trans (Real.rpow_one _).le)
  have hn_le_pow : (n : ℝ) ≤ (n : ℝ) ^ (2 - 1 / (k : ℝ)) := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn_real (by linarith)
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (2 - 1 / (k : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  have hterm1 : ((k : ℝ) - 1) ^ ((1 : ℝ) / (k : ℝ)) * (n : ℝ) *
      (n : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) ≤ (k : ℝ) * (n : ℝ) ^ (2 - 1 / (k : ℝ)) := by
    rw [mul_assoc, hnpow]; exact mul_le_mul_of_nonneg_right hcoeff hpow_pos.le
  have hterm2 : ((k : ℝ) - 1) * (n : ℝ) ≤ ((k : ℝ) - 1) * (n : ℝ) ^ (2 - 1 / (k : ℝ)) :=
    mul_le_mul_of_nonneg_left hn_le_pow (by linarith)
  nlinarith

/-- Bipartite density corollary of the asymmetric Kővári–Sós–Turán bound: if a binary relation
`R : α → β → Prop` holds on strictly more than
`(k - 1)^(1/k) * |A| * |B|^(1 - 1/k) + (k - 1) * |B|` pairs of `A × B` (`1 ≤ k`), then there
exist subsets `A' ⊆ A` and `B' ⊆ B` of size `k` that are complete under `R`. -/
theorem exists_complete_bipartite_of_rel_card_gt {α β : Type*}
    (R : α → β → Prop) [DecidableRel R] (A : Finset α) (B : Finset β) {k : ℕ} (hk : 1 ≤ k)
    (hcard :
      ((k : ℝ) - 1) ^ ((1 : ℝ) / (k : ℝ)) * (A.card : ℝ) *
        (B.card : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) + ((k : ℝ) - 1) * (B.card : ℝ) <
        (#((A ×ˢ B).filter fun p ↦ R p.1 p.2) : ℝ)) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, A'.card = k ∧ B'.card = k ∧ ∀ a ∈ A', ∀ b ∈ B', R a b := by
  classical
  let G : SimpleGraph (↥A ⊕ ↥B) := {
    Adj x y := match x, y with
      | Sum.inl a, Sum.inr b | Sum.inr b, Sum.inl a => R a.1 b.1
      | _, _ => False
    symm := ⟨by rintro (a | b) (a' | b') h <;> exact h⟩
    loopless := ⟨by rintro (a | b) h <;> exact h⟩
  }
  have hG : G ≤ completeBipartiteGraph ↥A ↥B := by
    rintro (a | b) (a' | b') h <;> simp [G, completeBipartiteGraph_adj] at h ⊢
  have hedge_card : #G.edgeFinset = #((A ×ˢ B).filter fun p ↦ R p.1 p.2) := by
    symm
    refine Finset.card_bij
      (fun p hp ↦ s(Sum.inl ⟨p.1, (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1⟩,
        Sum.inr ⟨p.2, (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).2⟩))
      (fun p hp ↦ by simpa [G] using (Finset.mem_filter.1 hp).2)
      (fun _ _ _ _ heq ↦ ?_) (fun e he ↦ ?_)
    · rcases Sym2.eq_iff.1 heq with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
      · exact Prod.ext (congrArg Subtype.val (Sum.inl.inj h₁))
          (congrArg Subtype.val (Sum.inr.inj h₂))
      · exact (Sum.inl_ne_inr h₁).elim
    · rcases e with ⟨x, y⟩; rw [mem_edgeFinset] at he
      rcases x with a | b <;> rcases y with a' | b'
      · exact False.elim he
      · exact ⟨(a.1, b'.1), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨a.2, b'.2⟩, he⟩, rfl⟩
      · exact ⟨(a'.1, b.1), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨a'.2, b.2⟩, he⟩,
          Sym2.eq_swap⟩
      · exact False.elim he
  have hcont : completeBipartiteGraph (Fin k) (Fin k) ⊑ G := by
    by_contra hfree
    have hle := card_edgeFinset_le_of_free_completeBipartiteGraph hk hk hG hfree
    rw [hedge_card, Fintype.card_coe, Fintype.card_coe] at hle; exact not_lt_of_ge hle hcard
  obtain ⟨L, S, hLcard, hScard, hcomp⟩ := completeBipartiteGraph_isContained_iff.1 hcont
  simp only [Fintype.card_fin] at hLcard hScard
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 (by omega : 0 < L.card)
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
  have hextract : ∀ (X Y : Finset (↥A ⊕ ↥B)), X.card = k → Y.card = k → G.IsCompleteBetween X Y →
      (∀ x ∈ X, ∃ a : ↥A, x = Sum.inl a) → (∀ y ∈ Y, ∃ b : ↥B, y = Sum.inr b) →
      ∃ A' ⊆ A, ∃ B' ⊆ B, A'.card = k ∧ B'.card = k ∧ ∀ a ∈ A', ∀ b ∈ B', R a b := by
    intro X Y hXc hYc hXY hX hY
    let A₀ : Finset ↥A := X.preimage Sum.inl fun _ _ _ _ h ↦ Sum.inl_injective h
    let B₀ : Finset ↥B := Y.preimage Sum.inr fun _ _ _ _ h ↦ Sum.inr_injective h
    have hA₀ : A₀.map ⟨Sum.inl, Sum.inl_injective⟩ = X := by
      ext z; simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨a, ha, hz⟩ ↦ hz ▸ Finset.mem_preimage.1 ha,
        fun hz ↦ let ⟨a, ha⟩ := hX z hz; ⟨a, Finset.mem_preimage.2 (ha ▸ hz), ha.symm⟩⟩
    have hB₀ : B₀.map ⟨Sum.inr, Sum.inr_injective⟩ = Y := by
      ext z; simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨b, hb, hz⟩ ↦ hz ▸ Finset.mem_preimage.1 hb,
        fun hz ↦ let ⟨b, hb⟩ := hY z hz; ⟨b, Finset.mem_preimage.2 (hb ▸ hz), hb.symm⟩⟩
    refine ⟨A₀.map ⟨Subtype.val, Subtype.val_injective⟩,
      fun _ ha ↦ let ⟨⟨_, ha'⟩, _, heq⟩ := Finset.mem_map.1 ha; heq ▸ ha',
      B₀.map ⟨Subtype.val, Subtype.val_injective⟩,
      fun _ hb ↦ let ⟨⟨_, hb'⟩, _, heq⟩ := Finset.mem_map.1 hb; heq ▸ hb',
      by rw [Finset.card_map, ← Finset.card_map ⟨Sum.inl, Sum.inl_injective⟩, hA₀, hXc],
      by rw [Finset.card_map, ← Finset.card_map ⟨Sum.inr, Sum.inr_injective⟩, hB₀, hYc],
      fun _ ha _ hb ↦ ?_⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha; obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
    exact hXY (Finset.mem_preimage.1 ha') (Finset.mem_preimage.1 hb')
  have hside_inr : ∀ {a : ↥A} {y : ↥A ⊕ ↥B}, G.Adj (Sum.inl a) y → ∃ b : ↥B, y = Sum.inr b := by
    rintro a (a' | b) h; · exact False.elim h
    exact ⟨b, rfl⟩
  have hside_inl : ∀ {b : ↥B} {x : ↥A ⊕ ↥B}, G.Adj (Sum.inr b) x → ∃ a : ↥A, x = Sum.inl a := by
    rintro b (a | b') h; · exact ⟨a, rfl⟩
    exact False.elim h
  rcases hx₀' : x₀ with a₀ | b₀
  · have hS : ∀ y ∈ S, ∃ b : ↥B, y = Sum.inr b := fun y hy ↦ hside_inr (hx₀' ▸ hcomp hx₀ hy)
    obtain ⟨b₀, hb₀⟩ := hS y₀ hy₀
    exact hextract L S hLcard hScard hcomp
      (fun x hx ↦ hside_inl (hb₀ ▸ (hcomp hx hy₀).symm)) hS
  · have hS : ∀ y ∈ S, ∃ a : ↥A, y = Sum.inl a := fun y hy ↦ hside_inl (hx₀' ▸ hcomp hx₀ hy)
    obtain ⟨a₀, ha₀⟩ := hS y₀ hy₀
    exact hextract S L hScard hLcard (fun _ hy _ hx ↦ (hcomp hx hy).symm) hS
      (fun x hx ↦ hside_inr (ha₀ ▸ (hcomp hx hy₀).symm))

end ThomasonAndKovariSosTuran

/-! ### 7. Nontrivial Positive and Negative Witnesses -/

section Witnesses

private abbrev CycleFin3 (x y : Fin 3) : Type :=
  PLift ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0))

private instance instFintypeCycleFin3 (x y : Fin 3) : Fintype (CycleFin3 x y) :=
  inferInstanceAs (Fintype (PLift _))

/-- Positive and negative witnesses for `HasDirectedImmersion (onionStarHom 1)` on nontrivial
3-vertex finite loopless multidigraphs: `onionStarHom 1` immerses into itself, whereas the directed
3-cycle admits no `1`-onion star immersion. -/
theorem exists_hasDirectedImmersion_onionStar_one_and_not :
    (∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (Q : V → V → Type)
        (_ : ∀ u w, Fintype (Q u w)),
      IsLoopless Q ∧ HasDirectedImmersion (onionStarHom 1) Q) ∧
    (∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (Q : V → V → Type)
        (_ : ∀ u w, Fintype (Q u w)),
      IsLoopless Q ∧ ¬ HasDirectedImmersion (onionStarHom 1) Q) := by
  refine ⟨⟨OnionStarVertex 1, inferInstance, ⟨.center, .outLeaf 0, by simp⟩, onionStarHom 1,
      inferInstance, isLoopless_onionStarHom 1, hasDirectedImmersion_refl _⟩,
    ⟨Fin 3, inferInstance, inferInstance, CycleFin3, inferInstance, ?_, ?_⟩⟩
  · rw [isLoopless_iff]; intro w; refine ⟨fun ⟨h⟩ ↦ ?_⟩; fin_cases w <;> simp at h
  · intro h
    obtain ⟨f, hf⟩ := (hasDirectedImmersion_iff _ _).1 h
    have hdeg := hf.card_out_le (isLoopless_onionStarHom 1) .center
    have hleft : Fintype.card (Σ w, onionStarHom 1 .center w) = 3 := by
      rw [Fintype.card_sigma, Fintype.sum_equiv (onionStarVertexEquiv 1) _
        (fun x ↦ Nat.card (onionStarHom 1 .center ((onionStarVertexEquiv 1).symm x)))
        (fun _ ↦ by rw [Fintype.card_eq_nat_card, Equiv.symm_apply_apply])]
      simp; rfl
    have hright : Fintype.card (Σ y, CycleFin3 (f .center) y) = 1 := by
      generalize f .center = w; fin_cases w <;> decide
    omega

/-- Positive and negative witnesses for `HasOnionImmersionWith` on the nontrivial finite loopless
multidigraph `onionHom`: vertex `1` is the source and `0` is the sink, whereas the reversed root
assignment `(0, 1)` admits no rooted onion immersion. -/
theorem exists_hasOnionImmersionWith_and_not :
    HasOnionImmersionWith onionHom 1 0 ∧ ¬ HasOnionImmersionWith onionHom 0 1 := by
  refine ⟨?_, ?_⟩
  · have hid : (fun i : Fin 2 ↦ if i = 0 then (0 : Fin 2) else 1) = id := by
      funext i; fin_cases i <;> rfl
    rw [hasOnionImmersionWith_iff, hid]; exact isDirectedImmersion_id onionHom
  · intro h
    rw [hasOnionImmersionWith_iff] at h
    have hdeg := h.card_out_le isLoopless_onionHom 1
    have hleft : Fintype.card (Σ w, onionHom 1 w) = 2 := by decide
    have hright : Fintype.card (Σ w, onionHom 0 w) = 1 := by decide
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at hdeg; omega

end Witnesses

end Papers.arxiv_2211_15477
