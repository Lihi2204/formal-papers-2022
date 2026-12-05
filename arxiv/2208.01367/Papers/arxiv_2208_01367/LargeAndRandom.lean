module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Gutiérrez, Hugo Parlier, Paul Turner,
   "Quadratis Puzzles", arXiv:2208.01367, https://arxiv.org/abs/2208.01367. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01367.Defs
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.OrderClosed

/-!
# Quadratis Puzzles: The Hole-in-One Board and Random Pastings

Formalization of the Figure 8(b) `5 × 5` puzzle missing its center square and the asymptotic
connectivity theorem for random square pastings from `QuadratisPuzzlesFinalVersion.tex`
(`arXiv:2208.01367`).

## Main declarations

- `Papers.arxiv_2208_01367.holeInOneSquares`, `Papers.arxiv_2208_01367.holeInOneOrigami`,
  `Papers.arxiv_2208_01367.holeInOneScheme`, `Papers.arxiv_2208_01367.holeInOneHomeConfig`:
  the 24-square $5 \times 5$ board missing `(2, 2)` from Figure 8(b), proved connected with 18
  vertices, genus 4, and exact configuration count `3246670537110000` (strictly below
  `3000 * 10 ^ 18`).
- `Papers.arxiv_2208_01367.prob_connected_origami_tendsto_one`: the probability that a random
  pasting of $n$ squares is connected converges to $1$ as $n \to \infty$.

## Source correspondence

`QuadratisPuzzlesFinalVersion.tex` (`arXiv:2208.01367`):
- Section *Relationships to moduli theory* (L192–L193): `prob_connected_origami_tendsto_one`.
- Section *Exploring large puzzles* (L243–L267, Fig. 8(b)): `holeInOneSquares`,
  `holeInOneOrigami`, `holeInOneScheme`, `holeInOneHomeConfig`, `card_holeInOneConfig`,
  `card_holeInOneConfig_lt_paper_claim`.

## Formalization notes

In Section *Exploring large puzzles* (L243), the source states that the Figure 8(b) puzzle
(`holeInOneSquares`, `(4, 4, 4, 4, 4, 4)` color scheme) has `"over 3000 billion billion points"`,
whereas `card_holeInOneConfig` and `card_holeInOneConfig_lt_paper_claim` establish the exact
multinomial count `3246670537110000 < 3000 * 10 ^ 18`. See `Papers/arxiv_2208_01367/README.md`
under `## Formalization Notes`.
-/

public section

namespace Papers.arxiv_2208_01367

open scoped Nat

section OrbitHelpers

private lemma vertex_card_of_orbit_map {Sq : Type*} [Finite Sq]
    (O : Dynamics.Origami Sq) {k : ℕ} (f : Sq → Fin k)
    (hinv : ∀ s : Sq, f (O.cornerPerm s) = f s)
    (hsurj : Function.Surjective f)
    (hinj : ∀ s t : Sq, f s = f t → O.cornerPerm.SameCycle s t) :
    Nat.card O.Vertices = k := by
  have := Fintype.ofFinite Sq
  have hzpow : ∀ (n : ℤ) (s : Sq), f ((O.cornerPerm ^ n) s) = f s := by
    intro n s
    induction n using Int.induction_on generalizing s with
    | zero => simp
    | succ m ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hinv, ih]
    | pred m ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      have h' : f (O.cornerPerm⁻¹ s) = f (O.cornerPerm (O.cornerPerm⁻¹ s)) :=
        (hinv (O.cornerPerm⁻¹ s)).symm
      change f (O.cornerPerm⁻¹ s) = f (O.cornerPerm (O.cornerPerm.symm s)) at h'
      rw [O.cornerPerm.apply_symm_apply] at h'
      exact (ih (O.cornerPerm⁻¹ s)).trans h'
  have hwell : ∀ s₁ s₂ : Sq, O.cornerPerm.SameCycle s₁ s₂ → f s₁ = f s₂ := by
    rintro s₁ s₂ ⟨n, rfl⟩
    exact (hzpow n s₁).symm
  let g : O.Vertices → Fin k := Quotient.lift f fun s₁ s₂ h ↦ hwell s₁ s₂ h
  have hg_bij : Function.Bijective g := by
    refine ⟨fun v₁ v₂ hv ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨s₁, rfl⟩ := O.vertexMk_surjective v₁
      obtain ⟨s₂, rfl⟩ := O.vertexMk_surjective v₂
      exact (O.vertexMk_eq_iff s₁ s₂).mpr (hinj s₁ s₂ hv)
    · obtain ⟨s, rfl⟩ := hsurj i
      exact ⟨O.vertexMk s, rfl⟩
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_bijective hg_bij).trans (Fintype.card_fin k)

private lemma sameCycle_of_canon {Sq : Type*} (σ : Equiv.Perm Sq) {k : ℕ}
    (f : Sq → Fin k) (r : Fin k → Sq) (pos : Sq → ℕ)
    (hreach : ∀ s : Sq, σ^[pos s] (r (f s)) = s) :
    ∀ s t : Sq, f s = f t → σ.SameCycle s t := by
  have hiter : ∀ (n : ℕ) (x : Sq), (σ ^ n) x = σ^[n] x := by
    intro n x
    induction n generalizing x with
    | zero => rfl
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']
  intro s t h
  have h1 : σ.SameCycle (r (f s)) s := ⟨(pos s : ℤ), by rw [zpow_natCast, hiter, hreach s]⟩
  have h2 : σ.SameCycle (r (f t)) t := ⟨(pos t : ℤ), by rw [zpow_natCast, hiter, hreach t]⟩
  rw [← h] at h2
  exact h1.symm.trans h2

end OrbitHelpers

section HoleInOneBoard

/-- The 24-square `5 × 5` grid missing its center square `(2, 2)` from Figure 8(b). -/
def holeInOneSquares : Finset (ℤ × ℤ) :=
  ((Finset.Ico (0 : ℤ) 5) ×ˢ (Finset.Ico (0 : ℤ) 5)).erase (2, 2)

private lemma mem_holeInOneSquares_iff {p : ℤ × ℤ} :
    p ∈ holeInOneSquares ↔ 0 ≤ p.1 ∧ p.1 < 5 ∧ 0 ≤ p.2 ∧ p.2 < 5 ∧ p ≠ (2, 2) := by
  simp only [holeInOneSquares, Finset.mem_erase, Finset.mem_product, Finset.mem_Ico]
  tauto

/-- `holeInOneSquares` has cardinality 24. -/
theorem card_holeInOneSquares : holeInOneSquares.card = 24 := by decide

/-- Standard pasting of `holeInOneSquares`. -/
def holeInOneOrigami : Dynamics.Origami holeInOneSquares :=
  standardPasting holeInOneSquares

private lemma holeInOneOrigami_def :
    holeInOneOrigami = standardPasting holeInOneSquares := by rfl

/-- The Figure 8(b) board is connected. -/
theorem holeInOneOrigami_isConnected : holeInOneOrigami.IsConnected := by
  rw [holeInOneOrigami_def, standardPasting_def]
  let R : Dynamics.PolysquareRegion :=
    { squares := holeInOneSquares, horizWalls := ∅, vertWalls := ∅ }
  have hc0 : (0, 0) ∈ R.squares := by decide
  refine Dynamics.PolysquareRegion.IsConnected.isConnected_toOrigami
    (Dynamics.PolysquareRegion.isConnected_of_star hc0 fun c hc ↦ ?_)
  obtain ⟨hx0, hx5, hy0, hy5, hne⟩ := mem_holeInOneSquares_iff.mp hc
  have hcol0 : ∀ k : ℕ, (k : ℤ) < 5 → Relation.ReflTransGen R.CanStep (0, 0) (0, k) := by
    intro k hk
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ m ih =>
      refine Relation.ReflTransGen.tail (ih (by omega))
        (Or.inr (Or.inr (Or.inl ⟨⟨?_, ?_, ?_⟩, rfl⟩)))
      · exact mem_holeInOneSquares_iff.mpr ⟨le_rfl, by omega, by omega, by omega, by simp⟩
      · exact mem_holeInOneSquares_iff.mpr ⟨le_rfl, by omega, by omega, by omega, by simp⟩
      · exact Finset.notMem_empty _
  have hrow : ∀ (y : ℤ) (k : ℕ), 0 ≤ y → y < 5 → y ≠ 2 → (k : ℤ) < 5 →
      Relation.ReflTransGen R.CanStep (0, y) (k, y) := by
    intro y k hy1 hy2 hy3 hk
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ m ih =>
      refine Relation.ReflTransGen.tail (ih (by omega)) (Or.inl ⟨⟨?_, ?_, ?_⟩, rfl⟩)
      · exact mem_holeInOneSquares_iff.mpr
          ⟨by omega, by omega, hy1, hy2, fun h ↦ hy3 (congrArg Prod.snd h)⟩
      · exact mem_holeInOneSquares_iff.mpr
          ⟨by omega, by omega, hy1, hy2, fun h ↦ hy3 (congrArg Prod.snd h)⟩
      · exact Finset.notMem_empty _
  rcases c with ⟨cx, cy⟩
  dsimp only at hx0 hx5 hy0 hy5 hne
  by_cases hy2 : cy = 2
  · subst hy2
    have hxne : cx ≠ 2 := fun hx ↦ hne (Prod.ext hx rfl)
    rcases (by omega : cx = 0 ∨ cx = 1 ∨ cx = 3 ∨ cx = 4) with rfl | rfl | rfl | rfl
    · exact hcol0 2 (by omega)
    · exact (hcol0 2 (by omega)).tail
        (Or.inl ⟨⟨by decide, by decide, Finset.notMem_empty _⟩, rfl⟩)
    · have h31 : Relation.ReflTransGen R.CanStep (0, 0) (3, 1) := by
        have := (hcol0 1 (by omega)).trans (hrow 1 3 (by omega) (by omega) (by omega) (by omega))
        simpa using this
      exact h31.tail
        (Or.inr (Or.inr (Or.inl ⟨⟨by decide, by decide, Finset.notMem_empty _⟩, rfl⟩)))
    · have h41 : Relation.ReflTransGen R.CanStep (0, 0) (4, 1) := by
        have := (hcol0 1 (by omega)).trans (hrow 1 4 (by omega) (by omega) (by omega) (by omega))
        simpa using this
      exact h41.tail
        (Or.inr (Or.inr (Or.inl ⟨⟨by decide, by decide, Finset.notMem_empty _⟩, rfl⟩)))
  · have h1 := hcol0 cy.toNat (by omega)
    have h2 := hrow cy cx.toNat hy0 hy5 hy2 (by omega)
    rw [Int.toNat_of_nonneg hy0] at h1
    rw [Int.toNat_of_nonneg hx0] at h2
    exact h1.trans h2

private def holeNextA (p : ℤ × ℤ) : ℤ × ℤ :=
  if p.2 = 2 then
    if p.1 = 1 then (0, 2) else if p.1 = 4 then (3, 2) else (p.1 + 1, 2)
  else if p.1 = 4 then (0, p.2) else (p.1 + 1, p.2)

private def holePrevA (p : ℤ × ℤ) : ℤ × ℤ :=
  if p.2 = 2 then
    if p.1 = 0 then (1, 2) else if p.1 = 3 then (4, 2) else (p.1 - 1, 2)
  else if p.1 = 0 then (4, p.2) else (p.1 - 1, p.2)

private def holeNextB (p : ℤ × ℤ) : ℤ × ℤ :=
  if p.1 = 2 then
    if p.2 = 1 then (2, 0) else if p.2 = 4 then (2, 3) else (2, p.2 + 1)
  else if p.2 = 4 then (p.1, 0) else (p.1, p.2 + 1)

private def holePrevB (p : ℤ × ℤ) : ℤ × ℤ :=
  if p.1 = 2 then
    if p.2 = 0 then (2, 1) else if p.2 = 3 then (2, 4) else (2, p.2 - 1)
  else if p.2 = 0 then (p.1, 4) else (p.1, p.2 - 1)

private def holeCornerFun (p : ℤ × ℤ) : ℤ × ℤ :=
  match p with
  | (1, 1) => (4, 1) | (4, 1) => (2, 1) | (2, 1) => (2, 4)
  | (2, 4) => (4, 2) | (4, 2) => (1, 2) | (1, 2) => (1, 4) | (1, 4) => (1, 1)
  | q => q

private lemma hole_σa_step (s : holeInOneSquares) : (holeInOneOrigami.σa s).1 = holeNextA s.1 := by
  obtain ⟨⟨x, y⟩, hs⟩ := s
  obtain ⟨hx0, hx5, hy0, hy5, hne⟩ := mem_holeInOneSquares_iff.mp hs
  rw [holeInOneOrigami_def]
  by_cases hm : (x + 1, y) ∈ holeInOneSquares
  · have hstep := standardPasting_σa_of_right_mem ⟨(x, y), hs⟩ hm
    obtain ⟨_, _, _, _, hne'⟩ := mem_holeInOneSquares_iff.mp hm
    simp only [holeNextA] at hstep ⊢
    rw [hstep]
    split_ifs <;> simp_all
  · rcases eq_or_ne (x + 1, y) (2, 2) with heq | hne2
    · obtain rfl : x = 1 := by have := congrArg Prod.fst heq; omega
      obtain rfl : y = 2 := by have := congrArg Prod.snd heq; omega
      change ((standardPasting holeInOneSquares).σa ⟨(1, 2), by decide⟩).1 = holeNextA (1, 2)
      have h := standardPasting_σa_of_right_notMem (S := holeInOneSquares)
        ⟨(1, 2), by decide⟩ 0 (by decide)
        (by dsimp only; omega) (by decide) fun z hz1 hz2 ↦ by
          dsimp only at hz2
          rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> decide
      simpa [holeNextA] using h
    · have hx4 : x = 4 := by
        have hbad : ¬ (0 ≤ x + 1 ∧ x + 1 < 5 ∧ 0 ≤ y ∧ y < 5 ∧ (x + 1, y) ≠ (2, 2)) :=
          fun hmem ↦ hm (mem_holeInOneSquares_iff.mpr hmem)
        by_contra hne4
        exact hbad ⟨by omega, by omega, hy0, hy5, hne2⟩
      subst hx4
      by_cases hy2 : y = 2
      · subst hy2
        change ((standardPasting holeInOneSquares).σa ⟨(4, 2), by decide⟩).1 = holeNextA (4, 2)
        have h := standardPasting_σa_of_right_notMem (S := holeInOneSquares)
          ⟨(4, 2), by decide⟩ 3 (by decide)
          (by dsimp only; omega) (by decide) fun z hz1 hz2 ↦ by
            dsimp only at hz2
            rcases (by omega : z = 3 ∨ z = 4) with rfl | rfl <;> decide
        simpa [holeNextA] using h
      · have h := standardPasting_σa_of_right_notMem ⟨(4, y), hs⟩ 0 hm (by dsimp only; omega)
          (by rw [mem_holeInOneSquares_iff]; dsimp only; omega) fun z hz1 hz2 ↦ by
            dsimp only at hz2
            exact mem_holeInOneSquares_iff.mpr
              ⟨hz1, by omega, hy0, hy5, fun h ↦ hy2 (congrArg Prod.snd h)⟩
        simpa [holeNextA, hy2] using h

private lemma hole_σb_step (s : holeInOneSquares) : (holeInOneOrigami.σb s).1 = holeNextB s.1 := by
  obtain ⟨⟨x, y⟩, hs⟩ := s
  obtain ⟨hx0, hx5, hy0, hy5, hne⟩ := mem_holeInOneSquares_iff.mp hs
  rw [holeInOneOrigami_def]
  by_cases hm : (x, y + 1) ∈ holeInOneSquares
  · have hstep := standardPasting_σb_of_up_mem ⟨(x, y), hs⟩ hm
    obtain ⟨_, _, _, _, hne'⟩ := mem_holeInOneSquares_iff.mp hm
    simp only [holeNextB] at hstep ⊢
    rw [hstep]
    split_ifs <;> simp_all
  · rcases eq_or_ne (x, y + 1) (2, 2) with heq | hne2
    · obtain rfl : x = 2 := by have := congrArg Prod.fst heq; omega
      obtain rfl : y = 1 := by have := congrArg Prod.snd heq; omega
      change ((standardPasting holeInOneSquares).σb ⟨(2, 1), by decide⟩).1 = holeNextB (2, 1)
      have h := standardPasting_σb_of_up_notMem (S := holeInOneSquares)
        ⟨(2, 1), by decide⟩ 0 (by decide)
        (by dsimp only; omega) (by decide) fun z hz1 hz2 ↦ by
          dsimp only at hz2
          rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> decide
      simpa [holeNextB] using h
    · have hy4 : y = 4 := by
        have hbad : ¬ (0 ≤ x ∧ x < 5 ∧ 0 ≤ y + 1 ∧ y + 1 < 5 ∧ (x, y + 1) ≠ (2, 2)) :=
          fun hmem ↦ hm (mem_holeInOneSquares_iff.mpr hmem)
        by_contra hne4
        exact hbad ⟨hx0, hx5, by omega, by omega, hne2⟩
      subst hy4
      by_cases hx2 : x = 2
      · subst hx2
        change ((standardPasting holeInOneSquares).σb ⟨(2, 4), by decide⟩).1 = holeNextB (2, 4)
        have h := standardPasting_σb_of_up_notMem (S := holeInOneSquares)
          ⟨(2, 4), by decide⟩ 3 (by decide)
          (by dsimp only; omega) (by decide) fun z hz1 hz2 ↦ by
            dsimp only at hz2
            rcases (by omega : z = 3 ∨ z = 4) with rfl | rfl <;> decide
        simpa [holeNextB] using h
      · have h := standardPasting_σb_of_up_notMem ⟨(x, 4), hs⟩ 0 hm (by dsimp only; omega)
          (by rw [mem_holeInOneSquares_iff]; dsimp only; omega) fun z hz1 hz2 ↦ by
            dsimp only at hz2
            exact mem_holeInOneSquares_iff.mpr
              ⟨hx0, hx5, hz1, by omega, fun h ↦ hx2 (congrArg Prod.fst h)⟩
        simpa [holeNextB, hx2] using h

private lemma holePrevA_mem {p : ℤ × ℤ} (hp : p ∈ holeInOneSquares) :
    holePrevA p ∈ holeInOneSquares :=
  (by decide : ∀ q ∈ holeInOneSquares, holePrevA q ∈ holeInOneSquares) p hp

private lemma holePrevB_mem {p : ℤ × ℤ} (hp : p ∈ holeInOneSquares) :
    holePrevB p ∈ holeInOneSquares :=
  (by decide : ∀ q ∈ holeInOneSquares, holePrevB q ∈ holeInOneSquares) p hp

private lemma holeNextA_prevA {p : ℤ × ℤ} (hp : p ∈ holeInOneSquares) :
    holeNextA (holePrevA p) = p :=
  (by decide : ∀ q ∈ holeInOneSquares, holeNextA (holePrevA q) = q) p hp

private lemma holeNextB_prevB {p : ℤ × ℤ} (hp : p ∈ holeInOneSquares) :
    holeNextB (holePrevB p) = p :=
  (by decide : ∀ q ∈ holeInOneSquares, holeNextB (holePrevB q) = q) p hp

private lemma hole_σa_inv_step (s : holeInOneSquares) :
    (holeInOneOrigami.σa⁻¹ s).1 = holePrevA s.1 := by
  let t : holeInOneSquares := ⟨holePrevA s.1, holePrevA_mem s.2⟩
  have ht : holeInOneOrigami.σa t = s := Subtype.ext ((hole_σa_step t).trans (holeNextA_prevA s.2))
  have h : holeInOneOrigami.σa⁻¹ s = t := Equiv.Perm.inv_eq_iff_eq.mpr ht.symm
  exact congrArg Subtype.val h

private lemma hole_σb_inv_step (s : holeInOneSquares) :
    (holeInOneOrigami.σb⁻¹ s).1 = holePrevB s.1 := by
  let t : holeInOneSquares := ⟨holePrevB s.1, holePrevB_mem s.2⟩
  have ht : holeInOneOrigami.σb t = s := Subtype.ext ((hole_σb_step t).trans (holeNextB_prevB s.2))
  have h : holeInOneOrigami.σb⁻¹ s = t := Equiv.Perm.inv_eq_iff_eq.mpr ht.symm
  exact congrArg Subtype.val h

private lemma hole_cornerPerm_val (s : holeInOneSquares) :
    (holeInOneOrigami.cornerPerm s).1 = holeCornerFun s.1 := by
  rw [Dynamics.Origami.cornerPerm_apply, hole_σa_inv_step, hole_σb_inv_step, hole_σa_step,
    hole_σb_step]
  exact (by decide : ∀ q ∈ holeInOneSquares,
    holePrevA (holePrevB (holeNextA (holeNextB q))) = holeCornerFun q) s.1 s.2

private def holeOrbitIdPt (p : ℤ × ℤ) : Fin 18 :=
  match p with
  | (0, 0) => 0 | (0, 1) => 1 | (0, 2) => 2 | (0, 3) => 3 | (0, 4) => 4
  | (1, 0) => 5
  | (1, 1) | (4, 1) | (2, 1) | (2, 4) | (4, 2) | (1, 2) | (1, 4) => 6
  | (1, 3) => 7 | (2, 0) => 8 | (2, 3) => 9 | (3, 0) => 10 | (3, 1) => 11
  | (3, 2) => 12 | (3, 3) => 13 | (3, 4) => 14 | (4, 0) => 15 | (4, 3) => 16
  | (4, 4) => 17 | _ => 0

private def holeOrbitId (s : holeInOneSquares) : Fin 18 :=
  holeOrbitIdPt s.1

private def holeOrbitRep (i : Fin 18) : holeInOneSquares :=
  match i.1 with
  | 0 => ⟨(0, 0), by decide⟩ | 1 => ⟨(0, 1), by decide⟩ | 2 => ⟨(0, 2), by decide⟩
  | 3 => ⟨(0, 3), by decide⟩ | 4 => ⟨(0, 4), by decide⟩ | 5 => ⟨(1, 0), by decide⟩
  | 6 => ⟨(1, 1), by decide⟩ | 7 => ⟨(1, 3), by decide⟩ | 8 => ⟨(2, 0), by decide⟩
  | 9 => ⟨(2, 3), by decide⟩ | 10 => ⟨(3, 0), by decide⟩ | 11 => ⟨(3, 1), by decide⟩
  | 12 => ⟨(3, 2), by decide⟩ | 13 => ⟨(3, 3), by decide⟩ | 14 => ⟨(3, 4), by decide⟩
  | 15 => ⟨(4, 0), by decide⟩ | 16 => ⟨(4, 3), by decide⟩ | _ => ⟨(4, 4), by decide⟩

private def holeOrbitPos (s : holeInOneSquares) : ℕ :=
  match s.1 with
  | (1, 1) => 0 | (4, 1) => 1 | (2, 1) => 2 | (2, 4) => 3 | (4, 2) => 4
  | (1, 2) => 5 | (1, 4) => 6 | _ => 0

/-- The Figure 8(b) board has 18 vertices. -/
theorem card_vertices_holeInOneOrigami : Fintype.card holeInOneOrigami.Vertices = 18 := by
  rw [← Nat.card_eq_fintype_card]
  have hiter_val : ∀ (n : ℕ) (s : holeInOneSquares),
      (holeInOneOrigami.cornerPerm^[n] s).1 = holeCornerFun^[n] s.1 := by
    intro n s
    induction n generalizing s with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hole_cornerPerm_val]
  refine vertex_card_of_orbit_map holeInOneOrigami holeOrbitId ?_ ?_
    (sameCycle_of_canon holeInOneOrigami.cornerPerm holeOrbitId holeOrbitRep holeOrbitPos ?_)
  · intro s
    simp only [holeOrbitId, hole_cornerPerm_val]
    exact (by decide : ∀ q ∈ holeInOneSquares,
      holeOrbitIdPt (holeCornerFun q) = holeOrbitIdPt q) s.1 s.2
  · intro i
    exact ⟨holeOrbitRep i, by fin_cases i <;> rfl⟩
  · intro s
    apply Subtype.ext
    rw [hiter_val]
    rcases s with ⟨p, hp⟩
    fin_cases hp <;> rfl

/-- The Figure 8(b) board is a genus 4 surface. -/
theorem genus_holeInOneOrigami : holeInOneOrigami.genus = 4 := by
  have : Nonempty holeInOneSquares := ⟨⟨(0, 0), by decide⟩⟩
  rw [Dynamics.Origami.genus_of_nonempty, Fintype.card_coe, card_holeInOneSquares,
    card_vertices_holeInOneOrigami]

/-- Color scheme for the Figure 8(b) puzzle: 6 colors with 4 squares each. -/
def holeInOneScheme : Fin 6 → ℕ := fun _ ↦ 4

@[simp]
theorem holeInOneScheme_apply (c : Fin 6) : holeInOneScheme c = 4 := by rfl

/-- Concrete coloring from Figure 8(b). -/
def holeInOneHomeConfig : Config holeInOneSquares (Fin 6) holeInOneScheme where
  color s := match s.1 with
    | (0, 4) | (1, 4) | (0, 2) | (2, 1) => 0
    | (2, 4) | (0, 3) | (1, 3) | (2, 0) => 1
    | (3, 4) | (4, 4) | (0, 0) | (1, 0) => 2
    | (2, 3) | (1, 2) | (3, 2) | (0, 1) => 3
    | (3, 3) | (1, 1) | (4, 1) | (3, 0) => 4
    | _ => 5
  card_fiber c := by
    fin_cases c <;> decide

/-- Exact configuration count `24! / (4!)^6 = 3246670537110000` for Figure 8(b). -/
theorem card_holeInOneConfig :
    Fintype.card (Config holeInOneSquares (Fin 6) holeInOneScheme) = 3246670537110000 := by
  have hsum : ∑ c : Fin 6, holeInOneScheme c = Fintype.card holeInOneSquares := by
    rw [Fintype.card_coe, card_holeInOneSquares]; decide
  have hmul := card_config_mul_prod_factorial holeInOneSquares (Fin 6) holeInOneScheme hsum
  rw [Fintype.card_coe, card_holeInOneSquares] at hmul
  have hprod : ∏ c : Fin 6, (holeInOneScheme c)! = (24 : ℕ) ^ 6 := by decide
  rw [hprod] at hmul
  have h24 : (24 : ℕ)! = 3246670537110000 * (24 : ℕ) ^ 6 := by norm_num [Nat.factorial]
  rw [h24] at hmul
  exact Nat.mul_right_cancel (by positivity) hmul

/-- Counterexample bound showing the Figure 8(b) configuration count is strictly smaller than
`3000 * 10 ^ 18` ("3000 billion billion" in short scale). -/
theorem card_holeInOneConfig_lt_paper_claim :
    Fintype.card (Config holeInOneSquares (Fin 6) holeInOneScheme) < 3000 * 10 ^ 18 := by
  rw [card_holeInOneConfig]
  norm_num

end HoleInOneBoard

section RandomPasting

private lemma card_invariant_perms {n k : ℕ} (A : Finset (Fin n)) (hAk : A.card = k) :
    Fintype.card { σ : Equiv.Perm (Fin n) // ∀ x ∈ A, σ x ∈ A } = k ! * (n - k)! := by
  classical
  let e : { σ : Equiv.Perm (Fin n) // ∀ x ∈ A, σ x ∈ A } ≃
      (Equiv.Perm { x : Fin n // x ∈ A } × Equiv.Perm { x : Fin n // x ∉ A }) :=
    { toFun := fun ⟨σ, hσ⟩ ↦
        have hiff : ∀ x : Fin n, σ x ∈ A ↔ x ∈ A := by
          have heq : A.map σ.toEmbedding = A := Finset.eq_of_subset_of_card_le
            (fun y hy ↦ by
              rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
              exact hσ x hx) (by simp)
          intro x
          constructor
          · intro hx
            rw [← heq] at hx
            rcases Finset.mem_map.mp hx with ⟨y, hy, hyx⟩
            rwa [← σ.injective hyx]
          · exact hσ x
        (σ.subtypePerm hiff, σ.subtypePerm fun x ↦ not_congr (hiff x))
      invFun := fun ⟨σ₁, σ₂⟩ ↦
        ⟨{ toFun := fun x ↦ if hx : x ∈ A then (σ₁ ⟨x, hx⟩).1 else (σ₂ ⟨x, hx⟩).1
           invFun := fun x ↦ if hx : x ∈ A then (σ₁.symm ⟨x, hx⟩).1 else (σ₂.symm ⟨x, hx⟩).1
           left_inv := fun x ↦ by
             by_cases hx : x ∈ A
             · have h1 : (σ₁ ⟨x, hx⟩).1 ∈ A := (σ₁ ⟨x, hx⟩).2
               simp only [hx, h1, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
             · have h2 : (σ₂ ⟨x, hx⟩).1 ∉ A := (σ₂ ⟨x, hx⟩).2
               simp only [hx, h2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
           right_inv := fun x ↦ by
             by_cases hx : x ∈ A
             · have h1 : (σ₁.symm ⟨x, hx⟩).1 ∈ A := (σ₁.symm ⟨x, hx⟩).2
               simp only [hx, h1, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
             · have h2 : (σ₂.symm ⟨x, hx⟩).1 ∉ A := (σ₂.symm ⟨x, hx⟩).2
               simp only [hx, h2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] },
          fun x hx ↦ by simp [hx]⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ by
        ext x
        simp
      right_inv := fun ⟨σ₁, σ₂⟩ ↦ by
        ext x
        · simp [x.2]
        · simp [x.2] }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_coe, hAk]
  have hcompl : Fintype.card { x : Fin n // x ∉ A } = n - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hAk]
  rw [hcompl]

private lemma factorial_mul_factorial_le_two_mul {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n / 2) :
    k ! * (n - k)! ≤ 2 * (n - 2)! := by
  induction k, hk2 using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hprev := ih (by omega)
    have hm : n - k = (n - (k + 1)) + 1 := by omega
    have hstep : k + 1 ≤ n - (k + 1) + 1 := by omega
    calc
      (k + 1)! * (n - (k + 1))! = (k + 1) * k ! * (n - (k + 1))! := by
        rw [Nat.factorial_succ, mul_assoc]
      _ = k ! * ((k + 1) * (n - (k + 1))!) := by ring
      _ ≤ k ! * ((n - (k + 1) + 1) * (n - (k + 1))!) := by gcongr
      _ = k ! * (n - k)! := by rw [← Nat.factorial_succ, ← hm]
      _ ≤ 2 * (n - 2)! := hprev

private lemma not_isConnected_exists_invariant {n : ℕ} (hn : 1 ≤ n)
    (O : Dynamics.Origami (Fin n)) (hdisc : ¬ O.IsConnected) :
    ∃ A : Finset (Fin n), 1 ≤ A.card ∧ A.card ≤ n / 2 ∧
      (∀ x ∈ A, O.σa x ∈ A) ∧ (∀ x ∈ A, O.σb x ∈ A) := by
  classical
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Dynamics.Origami.isConnected_iff, not_and] at hdisc
  have hnt : ¬ MulAction.IsPretransitive O.monodromySubgroup (Fin n) := hdisc hne
  rw [MulAction.isPretransitive_iff] at hnt
  push Not at hnt
  obtain ⟨s₁, s₂, hs12⟩ := hnt
  let S : Finset (Fin n) := Finset.univ.filter fun s ↦ ∃ g ∈ O.monodromySubgroup, g s₁ = s
  have hs₁ : s₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, Subgroup.one_mem _, rfl⟩
  have hs₂ : s₂ ∉ S := by
    rw [Finset.mem_filter]
    rintro ⟨_, g, hg, rfl⟩
    exact hs12 ⟨g, hg⟩ rfl
  have hSa : ∀ x ∈ S, O.σa x ∈ S := fun x hx ↦ by
    rcases Finset.mem_filter.mp hx with ⟨_, g, hg, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, O.σa * g,
      Subgroup.mul_mem _ O.σa_mem_monodromySubgroup hg, rfl⟩
  have hSb : ∀ x ∈ S, O.σb x ∈ S := fun x hx ↦ by
    rcases Finset.mem_filter.mp hx with ⟨_, g, hg, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, O.σb * g,
      Subgroup.mul_mem _ O.σb_mem_monodromySubgroup hg, rfl⟩
  have hS_inv : ∀ (σ : Equiv.Perm (Fin n)), (∀ x ∈ S, σ x ∈ S) → ∀ x ∈ Sᶜ, σ x ∈ Sᶜ := by
    intro σ hσ x hx
    rw [Finset.mem_compl] at hx ⊢
    intro hmem
    have heq : S.map σ.toEmbedding = S := Finset.eq_of_subset_of_card_le
      (fun y hy ↦ by rcases Finset.mem_map.mp hy with ⟨z, hz, rfl⟩; exact hσ z hz) (by simp)
    rw [← heq] at hmem
    rcases Finset.mem_map.mp hmem with ⟨y, hy, hyx⟩
    exact hx (by rwa [← σ.injective hyx])
  by_cases hle : S.card ≤ n / 2
  · exact ⟨S, Finset.card_pos.mpr ⟨s₁, hs₁⟩, hle, hSa, hSb⟩
  · refine ⟨Sᶜ, Finset.card_pos.mpr ⟨s₂, Finset.mem_compl.mpr hs₂⟩, ?_,
      hS_inv O.σa hSa, hS_inv O.σb hSb⟩
    have hsum : S.card + Sᶜ.card = n := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    omega

/-- The probability that a uniformly random pair `(σa, σb)` of pastings of `n` squares defines a
connected board converges to `1` as `n → ∞`. -/
theorem prob_connected_origami_tendsto_one :
    Filter.Tendsto (fun n : ℕ ↦
      (Nat.card { p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
          (Dynamics.Origami.mk p.1 p.2).IsConnected } : ℝ) /
        ((Fintype.card (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) : ℕ) : ℝ))
      Filter.atTop (nhds 1) := by
  have hbound : ∀ n : ℕ, 2 ≤ n →
      1 - 2 / (n : ℝ) ≤
        (Nat.card { p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
            (Dynamics.Origami.mk p.1 p.2).IsConnected } : ℝ) /
          ((Fintype.card (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) : ℕ) : ℝ) ∧
        (Nat.card { p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
            (Dynamics.Origami.mk p.1 p.2).IsConnected } : ℝ) /
          ((Fintype.card (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) : ℕ) : ℝ) ≤ 1 := by
    intro n hn
    classical
    let conn := Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
      (Dynamics.Origami.mk p.1 p.2).IsConnected
    let disconn := Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
      ¬ (Dynamics.Origami.mk p.1 p.2).IsConnected
    have hnatcard : Nat.card { p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
        (Dynamics.Origami.mk p.1 p.2).IsConnected } = conn.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have htot_eq : Fintype.card (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) = (n !) ^ 2 := by
      rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, sq]
    have hsum_cd : conn.card + disconn.card = (n !) ^ 2 := by
      have hcd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n))))
        (fun p ↦ (Dynamics.Origami.mk p.1 p.2).IsConnected)
      rw [Finset.card_univ, htot_eq] at hcd
      exact hcd
    let invPairs (A : Finset (Fin n)) :
        Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
      Finset.univ.filter fun p ↦ (∀ x ∈ A, p.1 x ∈ A) ∧ (∀ x ∈ A, p.2 x ∈ A)
    have hinv_card : ∀ (k : ℕ) (A : Finset (Fin n)), A.card = k →
        (invPairs A).card = (k ! * (n - k)!) ^ 2 := by
      intro k A hAk
      have hsub : Fintype.card { p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
          (∀ x ∈ A, p.1 x ∈ A) ∧ (∀ x ∈ A, p.2 x ∈ A) } = (invPairs A).card := by
        rw [Fintype.card_subtype]
      rw [← hsub]
      let eprod : { p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
          (∀ x ∈ A, p.1 x ∈ A) ∧ (∀ x ∈ A, p.2 x ∈ A) } ≃
          ({ σ : Equiv.Perm (Fin n) // ∀ x ∈ A, σ x ∈ A } ×
            { σ : Equiv.Perm (Fin n) // ∀ x ∈ A, σ x ∈ A }) :=
        { toFun := fun ⟨p, hp⟩ ↦ (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
          invFun := fun ⟨σ₁, σ₂⟩ ↦ ⟨(σ₁.1, σ₂.1), ⟨σ₁.2, σ₂.2⟩⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
      rw [Fintype.card_congr eprod, Fintype.card_prod, card_invariant_perms A hAk, sq]
    have hcover : disconn ⊆ (Finset.Icc 1 (n / 2)).biUnion fun k ↦
        (Finset.univ.powersetCard k).biUnion fun A ↦ invPairs A := by
      intro p hp
      have hdisc : ¬ (Dynamics.Origami.mk p.1 p.2).IsConnected := (Finset.mem_filter.mp hp).2
      obtain ⟨A, hA1, hA2, hAa, hAb⟩ :=
        not_isConnected_exists_invariant (by omega) (Dynamics.Origami.mk p.1 p.2) hdisc
      refine Finset.mem_biUnion.mpr ⟨A.card, Finset.mem_Icc.mpr ⟨hA1, hA2⟩, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, rfl⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAa, hAb⟩
    have hdisc_le : disconn.card ≤
        ∑ k ∈ Finset.Icc 1 (n / 2), (n.choose k) * (k ! * (n - k)!) ^ 2 := by
      refine le_trans (Finset.card_le_card hcover) (le_trans Finset.card_biUnion_le ?_)
      refine Finset.sum_le_sum fun k _ ↦ le_trans Finset.card_biUnion_le ?_
      have hconst : ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (invPairs A).card =
          ∑ _ ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (k ! * (n - k)!) ^ 2 :=
        Finset.sum_congr rfl fun A hA ↦ hinv_card k A (Finset.mem_powersetCard.mp hA).2
      rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    have hsum_simp : ∑ k ∈ Finset.Icc 1 (n / 2), (n.choose k) * (k ! * (n - k)!) ^ 2 =
        ∑ k ∈ Finset.Icc 1 (n / 2), n ! * (k ! * (n - k)!) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := by have := (Finset.mem_Icc.mp hk).2; omega
      calc
        n.choose k * (k ! * (n - k)!) ^ 2
            = (n.choose k * k ! * (n - k)!) * (k ! * (n - k)!) := by ring
        _ = n ! * (k ! * (n - k)!) := by rw [Nat.choose_mul_factorial_mul_factorial hkn]
    rw [hsum_simp] at hdisc_le
    have hsplit : Finset.Icc 1 (n / 2) = insert 1 (Finset.Icc 2 (n / 2)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)] at hdisc_le
    have hk1 : n * (n ! * (1! * (n - 1)!)) = (n !) ^ 2 := by
      rw [Nat.factorial_one, one_mul, ← mul_assoc, mul_comm n (n !), mul_assoc,
        Nat.mul_factorial_pred (by omega), sq]
    have hk2 : ∑ k ∈ Finset.Icc 2 (n / 2), n ! * (k ! * (n - k)!) ≤
        (n / 2 - 1) * (n ! * (2 * (n - 2)!)) := by
      have hle_term : ∑ k ∈ Finset.Icc 2 (n / 2), n ! * (k ! * (n - k)!) ≤
          ∑ _ ∈ Finset.Icc 2 (n / 2), n ! * (2 * (n - 2)!) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkm := Finset.mem_Icc.mp hk
        exact Nat.mul_le_mul_left _ (factorial_mul_factorial_le_two_mul hkm.1 hkm.2)
      have hcard : (Finset.Icc 2 (n / 2)).card = n / 2 - 1 := by
        rw [Nat.card_Icc]; omega
      refine hle_term.trans_eq ?_
      rw [Finset.sum_const, smul_eq_mul, hcard]
    have hk2_mul : n * ((n / 2 - 1) * (n ! * (2 * (n - 2)!))) ≤ (n !) ^ 2 := by
      have h1 : 2 * (n / 2 - 1) ≤ n - 1 := by omega
      have hfac1 : (n - 1) * (n - 2)! = (n - 1)! := by
        simpa [Nat.sub_sub] using Nat.mul_factorial_pred (by omega : n - 1 ≠ 0)
      calc
        n * ((n / 2 - 1) * (n ! * (2 * (n - 2)!)))
            = (2 * (n / 2 - 1)) * (n * (n - 2)! * n !) := by ring
        _ ≤ (n - 1) * (n * (n - 2)! * n !) := by gcongr
        _ = (n * ((n - 1) * (n - 2)!)) * n ! := by ring
        _ = (n * (n - 1)!) * n ! := by rw [hfac1]
        _ = (n !) ^ 2 := by rw [Nat.mul_factorial_pred (by omega : n ≠ 0), sq]
    have hmul_le : n * disconn.card ≤ 2 * (n !) ^ 2 := by
      calc
        n * disconn.card ≤ n * (n ! * (1! * (n - 1)!) +
            ∑ k ∈ Finset.Icc 2 (n / 2), n ! * (k ! * (n - k)!)) := Nat.mul_le_mul_left n hdisc_le
        _ ≤ n * (n ! * (1! * (n - 1)!) + (n / 2 - 1) * (n ! * (2 * (n - 2)!))) := by gcongr
        _ = n * (n ! * (1! * (n - 1)!)) + n * ((n / 2 - 1) * (n ! * (2 * (n - 2)!))) := by ring
        _ ≤ (n !) ^ 2 + (n !) ^ 2 := add_le_add hk1.le hk2_mul
        _ = 2 * (n !) ^ 2 := by ring
    have htot_pos : (0 : ℝ) < ((n !) ^ 2 : ℝ) := by
      exact_mod_cast pow_pos (Nat.factorial_pos n) 2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hmul_le_r : (n : ℝ) * (disconn.card : ℝ) ≤ 2 * ((n !) ^ 2 : ℝ) := by exact_mod_cast hmul_le
    have hdisc_div : (disconn.card : ℝ) / ((n !) ^ 2 : ℝ) ≤ 2 / (n : ℝ) := by
      rw [div_le_div_iff₀ htot_pos hn_pos]
      linarith
    have hconn_div : (conn.card : ℝ) / ((n !) ^ 2 : ℝ) =
        1 - (disconn.card : ℝ) / ((n !) ^ 2 : ℝ) := by
      have hcd_r : (conn.card : ℝ) + (disconn.card : ℝ) = ((n !) ^ 2 : ℝ) := by
        exact_mod_cast hsum_cd
      field_simp [htot_pos.ne']
      linarith
    rw [hnatcard, htot_eq, Nat.cast_pow, hconn_div]
    constructor
    · linarith
    · have hnonneg : (0 : ℝ) ≤ (disconn.card : ℝ) / ((n !) ^ 2 : ℝ) := by positivity
      linarith
  have hlow : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 2 / (n : ℝ)) Filter.atTop (nhds 1) := by
    have h2 : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
      have h1 := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (2 : ℝ))).mul h1
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ (hbound n hn).1⟩
  · refine Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ (hbound n hn).2⟩

end RandomPasting

end Papers.arxiv_2208_01367
