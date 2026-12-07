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

public import PaperLib.Combinatorics.Network.DirectedImmersion

/-!
# Core Definitions for Digraphs Without Onion Star Immersions
Shared definitions and threshold functions for `arXiv:2211.15477v2`: directed onions, rooted onion
trails, the `t`-onion star, well-crossing pairs, safe/dangerous crossings, and quantitative bounds.
-/

public section

namespace Papers.arxiv_2211_15477

open TauCeti Finset

universe u v

/-! ### 1. Directed Onion and Rooted Onion Trails -/

/-- Directed onion multidigraph on `Fin 2`: sink `0`, source `1`, two parallel arcs `1 → 0`,
one arc `0 → 1`, and no loops. -/
@[expose] def onionHom : Fin 2 → Fin 2 → Type
  | ⟨1, _⟩, ⟨0, _⟩ => Fin 2 | ⟨0, _⟩, ⟨1, _⟩ => Unit | _, _ => Empty

theorem onionHom_zero_zero : onionHom 0 0 = Empty := (rfl)
theorem onionHom_one_one : onionHom 1 1 = Empty := (rfl)
theorem onionHom_zero_one : onionHom 0 1 = Unit := (rfl)
theorem onionHom_one_zero : onionHom 1 0 = Fin 2 := (rfl)

instance instDecidableEqOnionHom : ∀ u w : Fin 2, DecidableEq (onionHom u w)
  | ⟨1, _⟩, ⟨0, _⟩ => inferInstanceAs (DecidableEq (Fin 2))
  | ⟨0, _⟩, ⟨1, _⟩ => inferInstanceAs (DecidableEq Unit)
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => inferInstanceAs (DecidableEq Empty)

instance instFintypeOnionHom : ∀ u w : Fin 2, Fintype (onionHom u w)
  | ⟨1, _⟩, ⟨0, _⟩ => inferInstanceAs (Fintype (Fin 2))
  | ⟨0, _⟩, ⟨1, _⟩ => inferInstanceAs (Fintype Unit)
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => inferInstanceAs (Fintype Empty)

theorem isLoopless_onionHom : IsLoopless onionHom :=
  (isLoopless_iff _).2 fun w ↦ ⟨match w with | ⟨0, _⟩ | ⟨1, _⟩ => Empty.elim⟩

section OnionTrails
variable {V : Type u} (Q : V → V → Type v) (source sink : V)
  (p₁ p₂ : ArrowWalk Q source sink) (q : ArrowWalk Q sink source)
/-- Three pairwise arrow-disjoint directed trails forming a rooted onion immersion. -/
def IsOnionTrails : Prop :=
  source ≠ sink ∧ p₁.IsTrail ∧ p₂.IsTrail ∧ q.IsTrail ∧
    p₁.arrows.Disjoint p₂.arrows ∧ p₁.arrows.Disjoint q.arrows ∧ p₂.arrows.Disjoint q.arrows
theorem isOnionTrails_def : IsOnionTrails Q source sink p₁ p₂ q =
    (source ≠ sink ∧ p₁.IsTrail ∧ p₂.IsTrail ∧ q.IsTrail ∧ p₁.arrows.Disjoint p₂.arrows ∧
      p₁.arrows.Disjoint q.arrows ∧ p₂.arrows.Disjoint q.arrows) := (rfl)
@[grind =] theorem isOnionTrails_iff : IsOnionTrails Q source sink p₁ p₂ q ↔
    source ≠ sink ∧ p₁.IsTrail ∧ p₂.IsTrail ∧ q.IsTrail ∧ p₁.arrows.Disjoint p₂.arrows ∧
      p₁.arrows.Disjoint q.arrows ∧ p₂.arrows.Disjoint q.arrows := Iff.rfl
end OnionTrails
section OnionTrailsRev
variable {V : Type u} {Q : V → V → Type v} {source sink : V}
  {p₁ p₂ : ArrowWalk Q source sink} {q : ArrowWalk Q sink source}
theorem IsOnionTrails.reverse (h : IsOnionTrails Q source sink p₁ p₂ q) :
    IsOnionTrails (ReverseHom Q) sink source p₁.reverse p₂.reverse q.reverse :=
  let ⟨hne, hp₁, hp₂, hq, h₁₂, h₁q, h₂q⟩ := h
  ⟨hne.symm, (ArrowWalk.isTrail_reverse _).2 hp₁, (ArrowWalk.isTrail_reverse _).2 hp₂,
    (ArrowWalk.isTrail_reverse _).2 hq, (ArrowWalk.disjoint_arrows_reverse_iff _ _).2 h₁₂,
    (ArrowWalk.disjoint_arrows_reverse_iff _ _).2 h₁q,
    (ArrowWalk.disjoint_arrows_reverse_iff _ _).2 h₂q⟩
@[simp] theorem isOnionTrails_reverse_iff :
    IsOnionTrails (ReverseHom Q) sink source p₁.reverse p₂.reverse q.reverse ↔
      IsOnionTrails Q source sink p₁ p₂ q :=
  ⟨fun h ↦ by simpa using h.reverse, IsOnionTrails.reverse⟩
end OnionTrailsRev
section HasOnion
variable {V : Type u} (Q : V → V → Type v) (source sink : V)
/-- `Q` contains a rooted onion immersion with source `source` and sink `sink`. -/
def HasOnionImmersionWith : Prop :=
  IsDirectedImmersion onionHom Q (fun i ↦ if i = 0 then sink else source)
theorem hasOnionImmersionWith_def : HasOnionImmersionWith Q source sink =
    IsDirectedImmersion onionHom Q (fun i ↦ if i = 0 then sink else source) := (rfl)
@[grind =] theorem hasOnionImmersionWith_iff : HasOnionImmersionWith Q source sink ↔
    IsDirectedImmersion onionHom Q (fun i ↦ if i = 0 then sink else source) := Iff.rfl
end HasOnion

/-! ### 2. The `t`-Onion Star -/

/-- Vertices of the `t`-onion star: center `x`, `t` out-leaves `y_i`, and `t` in-leaves `z_i`. -/
inductive OnionStarVertex (t : ℕ) : Type
  | center | outLeaf (i : Fin t) | inLeaf (i : Fin t)
  deriving DecidableEq

/-- Canonical equivalence identifying `OnionStarVertex t` with `Unit ⊕ (Fin t ⊕ Fin t)`. -/
@[expose] def onionStarVertexEquiv (t : ℕ) : OnionStarVertex t ≃ Unit ⊕ (Fin t ⊕ Fin t) where
  toFun | .center => .inl () | .outLeaf i => .inr (.inl i) | .inLeaf i => .inr (.inr i)
  invFun | .inl () => .center | .inr (.inl i) => .outLeaf i | .inr (.inr i) => .inLeaf i
  left_inv w := by cases w <;> rfl
  right_inv w := by rcases w with ⟨⟩ | i | i <;> rfl

@[simp] theorem onionStarVertexEquiv_center (t : ℕ) : onionStarVertexEquiv t .center = .inl () :=
  (rfl)
@[simp] theorem onionStarVertexEquiv_outLeaf (t : ℕ) (i : Fin t) :
    onionStarVertexEquiv t (.outLeaf i) = Sum.inr (Sum.inl i) := (rfl)
@[simp] theorem onionStarVertexEquiv_inLeaf (t : ℕ) (i : Fin t) :
    onionStarVertexEquiv t (.inLeaf i) = Sum.inr (Sum.inr i) := (rfl)
@[simp] theorem onionStarVertexEquiv_symm_inl (t : ℕ) :
    (onionStarVertexEquiv t).symm (Sum.inl ()) = .center := (rfl)
@[simp] theorem onionStarVertexEquiv_symm_inr_inl (t : ℕ) (i : Fin t) :
    (onionStarVertexEquiv t).symm (Sum.inr (Sum.inl i)) = .outLeaf i := (rfl)
@[simp] theorem onionStarVertexEquiv_symm_inr_inr (t : ℕ) (i : Fin t) :
    (onionStarVertexEquiv t).symm (Sum.inr (Sum.inr i)) = .inLeaf i := (rfl)

instance instFintypeOnionStarVertex (t : ℕ) : Fintype (OnionStarVertex t) :=
  Fintype.ofEquiv _ (onionStarVertexEquiv t).symm
theorem card_onionStarVertex (t : ℕ) : Fintype.card (OnionStarVertex t) = 2 * t + 1 := by
  rw [Fintype.card_congr (onionStarVertexEquiv t)]
  simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin]; omega
/-- Arrow family of the `t`-onion star. -/
@[expose] def onionStarHom (t : ℕ) : OnionStarVertex t → OnionStarVertex t → Type
  | .center, .outLeaf _ | .inLeaf _, .center => Fin 2
  | .outLeaf _, .center | .center, .inLeaf _ => Unit
  | _, _ => Empty
instance instDecidableEqOnionStarHom (t : ℕ) :
    ∀ u w : OnionStarVertex t, DecidableEq (onionStarHom t u w)
  | .center, .outLeaf _ | .inLeaf _, .center => inferInstanceAs (DecidableEq (Fin 2))
  | .outLeaf _, .center | .center, .inLeaf _ => inferInstanceAs (DecidableEq Unit)
  | .center, .center | .outLeaf _, .outLeaf _ | .outLeaf _, .inLeaf _
  | .inLeaf _, .outLeaf _ | .inLeaf _, .inLeaf _ => inferInstanceAs (DecidableEq Empty)
instance instFintypeOnionStarHom (t : ℕ) :
    ∀ u w : OnionStarVertex t, Fintype (onionStarHom t u w)
  | .center, .outLeaf _ | .inLeaf _, .center => inferInstanceAs (Fintype (Fin 2))
  | .outLeaf _, .center | .center, .inLeaf _ => inferInstanceAs (Fintype Unit)
  | .center, .center | .outLeaf _, .outLeaf _ | .outLeaf _, .inLeaf _
  | .inLeaf _, .outLeaf _ | .inLeaf _, .inLeaf _ => inferInstanceAs (Fintype Empty)
theorem isLoopless_onionStarHom (t : ℕ) : IsLoopless (onionStarHom t) :=
  (isLoopless_iff _).2 fun w ↦ ⟨match w with | .center | .outLeaf _ | .inLeaf _ => Empty.elim⟩
theorem onionStarHom_leaves_empty (t : ℕ) {u w : OnionStarVertex t}
    (hu : u ≠ .center) (hw : w ≠ .center) : IsEmpty (onionStarHom t u w) := by
  cases u <;> cases w <;>
    first | exact (hu rfl).elim | exact (hw rfl).elim | exact inferInstanceAs (IsEmpty Empty)

/-! ### 3. Well-Crossing Pairs and Safe/Dangerous Crossings -/

section WellCrossing
variable {V : Type u} (Q : V → V → Type v) (x : V)
  (P : Finset (Σ t : V, ArrowWalk Q x t)) (R : Finset (Σ s : V, ArrowWalk Q s x))
/-- A well-crossing pair `(P, R)` of pairwise arrow-disjoint simple path families rooted at `x`. -/
def IsWellCrossingPair : Prop :=
  (∀ p ∈ P, p.2.IsPath) ∧ (∀ q ∈ R, q.2.IsPath) ∧
  (Set.Pairwise (P : Set (Σ t : V, ArrowWalk Q x t)) fun p₁ p₂ ↦ p₁.2.arrows.Disjoint p₂.2.arrows) ∧
  (Set.Pairwise (R : Set (Σ s : V, ArrowWalk Q s x)) fun q₁ q₂ ↦ q₁.2.arrows.Disjoint q₂.2.arrows) ∧
  (∀ p ∈ P, ∀ q ∈ R, ¬ p.2.arrows.Disjoint q.2.arrows)
theorem isWellCrossingPair_def : IsWellCrossingPair Q x P R = ((∀ p ∈ P, p.2.IsPath) ∧
    (∀ q ∈ R, q.2.IsPath) ∧ (Set.Pairwise (P : Set (Σ t : V, ArrowWalk Q x t)) fun p₁ p₂ ↦
      p₁.2.arrows.Disjoint p₂.2.arrows) ∧ (Set.Pairwise (R : Set (Σ s : V, ArrowWalk Q s x))
      fun q₁ q₂ ↦ q₁.2.arrows.Disjoint q₂.2.arrows) ∧
    (∀ p ∈ P, ∀ q ∈ R, ¬ p.2.arrows.Disjoint q.2.arrows)) := (rfl)
@[grind =] theorem isWellCrossingPair_iff : IsWellCrossingPair Q x P R ↔ (∀ p ∈ P, p.2.IsPath) ∧
    (∀ q ∈ R, q.2.IsPath) ∧ (Set.Pairwise (P : Set (Σ t : V, ArrowWalk Q x t)) fun p₁ p₂ ↦
      p₁.2.arrows.Disjoint p₂.2.arrows) ∧ (Set.Pairwise (R : Set (Σ s : V, ArrowWalk Q s x))
      fun q₁ q₂ ↦ q₁.2.arrows.Disjoint q₂.2.arrows) ∧
    (∀ p ∈ P, ∀ q ∈ R, ¬ p.2.arrows.Disjoint q.2.arrows) := Iff.rfl
end WellCrossing
theorem IsWellCrossingPair.subset {V : Type u} {Q : V → V → Type v} {x : V}
    {P' P : Finset (Σ t : V, ArrowWalk Q x t)} {R' R : Finset (Σ s : V, ArrowWalk Q s x)}
    (h : IsWellCrossingPair Q x P R) (hP : P' ⊆ P) (hR : R' ⊆ R) : IsWellCrossingPair Q x P' R' :=
  ⟨fun p hp ↦ h.1 p (hP hp), fun q hq ↦ h.2.1 q (hR hq),
    h.2.2.1.mono hP, h.2.2.2.1.mono hR, fun p hp q hq ↦ h.2.2.2.2 p (hP hp) q (hR hq)⟩
section ReversePaths
variable {V : Type u} (Q : V → V → Type v) (x : V)
/-- Reversing walks starting at `x`. -/
def reverseOutPath : (Σ t : V, ArrowWalk Q x t) ≃ (Σ t : V, ArrowWalk (ReverseHom Q) t x) where
  toFun p := ⟨p.1, p.2.reverse⟩; invFun p := ⟨p.1, p.2.reverse⟩
  left_inv p := by rcases p with ⟨_, p⟩; simp
  right_inv p := by rcases p with ⟨_, p⟩; simp
@[simp] theorem reverseOutPath_apply (p : Σ t : V, ArrowWalk Q x t) :
    reverseOutPath Q x p = ⟨p.1, p.2.reverse⟩ := (rfl)
@[simp] theorem reverseOutPath_symm_apply (p : Σ t : V, ArrowWalk (ReverseHom Q) t x) :
    (reverseOutPath Q x).symm p = ⟨p.1, p.2.reverse⟩ := (rfl)
/-- Reversing walks ending at `x`. -/
def reverseInPath : (Σ s : V, ArrowWalk Q s x) ≃ (Σ s : V, ArrowWalk (ReverseHom Q) x s) where
  toFun q := ⟨q.1, q.2.reverse⟩; invFun q := ⟨q.1, q.2.reverse⟩
  left_inv q := by rcases q with ⟨_, q⟩; simp
  right_inv q := by rcases q with ⟨_, q⟩; simp
@[simp] theorem reverseInPath_apply (q : Σ s : V, ArrowWalk Q s x) :
    reverseInPath Q x q = ⟨q.1, q.2.reverse⟩ := (rfl)
@[simp] theorem reverseInPath_symm_apply (q : Σ s : V, ArrowWalk (ReverseHom Q) x s) :
    (reverseInPath Q x).symm q = ⟨q.1, q.2.reverse⟩ := (rfl)
end ReversePaths
section SafeDangerous
variable {V : Type u} {Q : V → V → Type v} {x : V} (R : Finset (Σ s : V, ArrowWalk Q s x))
  {t : V} (p : ArrowWalk Q x t) (q : Σ s : V, ArrowWalk Q s x) (e : Σ u w, Q u w)
/-- An arrow `e` shared by `p` and `q` is `(p, q)`-safe relative to `R`. -/
def IsSafeCrossing : Prop := e ∈ p.arrows ∧ e ∈ q.2.arrows ∧
    ∃ R' ⊆ R, R.card ≤ 3 * R'.card ∧ ∀ r ∈ R', r ≠ q ∧ ∃ a ∈ r.2.arrows, p.ArcLt a e
theorem isSafeCrossing_def : IsSafeCrossing R p q e = (e ∈ p.arrows ∧ e ∈ q.2.arrows ∧
    ∃ R' ⊆ R, R.card ≤ 3 * R'.card ∧ ∀ r ∈ R', r ≠ q ∧ ∃ a ∈ r.2.arrows, p.ArcLt a e) := (rfl)
@[grind =] theorem isSafeCrossing_iff : IsSafeCrossing R p q e ↔ e ∈ p.arrows ∧ e ∈ q.2.arrows ∧
    ∃ R' ⊆ R, R.card ≤ 3 * R'.card ∧ ∀ r ∈ R', r ≠ q ∧ ∃ a ∈ r.2.arrows, p.ArcLt a e := Iff.rfl
/-- An arrow `e` shared by `p` and `q` is `(p, q)`-dangerous relative to `R`. -/
def IsDangerousCrossing : Prop := e ∈ p.arrows ∧ e ∈ q.2.arrows ∧ ¬ IsSafeCrossing R p q e
theorem isDangerousCrossing_def : IsDangerousCrossing R p q e =
    (e ∈ p.arrows ∧ e ∈ q.2.arrows ∧ ¬ IsSafeCrossing R p q e) := (rfl)
@[grind =] theorem isDangerousCrossing_iff : IsDangerousCrossing R p q e ↔
    e ∈ p.arrows ∧ e ∈ q.2.arrows ∧ ¬ IsSafeCrossing R p q e := Iff.rfl
end SafeDangerous

/-! ### 4. Quantitative Threshold Functions -/

/-- Auxiliary threshold `g(n) = max 8 ((16 * n) ^ (2 * n) + 1)`. -/
def singleOutAux (n : ℕ) : ℕ := max 8 ((16 * n) ^ (2 * n) + 1)
/-- One-third threshold `M(n) = max (2 * n) ((6 * g(n)) ^ g(n) + 1)`. -/
def singleOutThird (n : ℕ) : ℕ := max (2 * n) ((6 * singleOutAux n) ^ (singleOutAux n) + 1)
/-- Total family size `f(n) = 3 * M(n)` required for single-onion harvesting. -/
def singleOutBound (n : ℕ) : ℕ := 3 * singleOutThird n
theorem singleOutAux_def (n : ℕ) : singleOutAux n = max 8 ((16 * n) ^ (2 * n) + 1) := (rfl)
theorem singleOutThird_def (n : ℕ) :
    singleOutThird n = max (2 * n) ((6 * singleOutAux n) ^ (singleOutAux n) + 1) := (rfl)
theorem singleOutBound_def (n : ℕ) : singleOutBound n = 3 * singleOutThird n := (rfl)
/-- Onion-harvesting threshold `singleOutBound^[4 * t] 1`. -/
def onionHarvestingBound (t : ℕ) : ℕ := singleOutBound^[4 * t] 1
theorem onionHarvestingBound_def (t : ℕ) :
    onionHarvestingBound t = singleOutBound^[4 * t] 1 := (rfl)
@[simp] theorem onionHarvestingBound_zero : onionHarvestingBound 0 = 1 := (rfl)
/-- Bipartite Ramsey threshold `2 ^ N * (N - 1) + 1` for `N = max k (onionHarvestingBound t)`. -/
def uncrossingBound (t k : ℕ) : ℕ := let N := max k (onionHarvestingBound t); 2 ^ N * (N - 1) + 1
theorem uncrossingBound_def (t k : ℕ) : uncrossingBound t k =
    2 ^ max k (onionHarvestingBound t) * (max k (onionHarvestingBound t) - 1) + 1 := (rfl)
/-- Connectivity threshold `2 * t * (uncrossingBound t)^[4 * t ^ 2] 2`. -/
def noCutBound (t : ℕ) : ℕ := 2 * t * (uncrossingBound t)^[4 * t ^ 2] 2
theorem noCutBound_def (t : ℕ) : noCutBound t = 2 * t * (uncrossingBound t)^[4 * t ^ 2] 2 := (rfl)
@[simp] theorem noCutBound_zero : noCutBound 0 = 0 := by simp [noCutBound_def]

end Papers.arxiv_2211_15477
