module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teeradej Kittipassorn, Thanaporn Sumalroj,
   "Multithreshold multipartite graphs with small parts", arXiv:2212.00745,
   https://arxiv.org/abs/2212.00745, DOI: https://doi.org/10.1016/j.disc.2024.113979. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Multithreshold

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multithreshold Multipartite Foundations and Pairwise Color Exclusivity

Foundational definitions and triangle-color exclusivity lemmas for Kittipassorn and Sumalroj,
*Multithreshold multipartite graphs with small parts* (`arXiv:2212.00745`,
`main.tex`), proved under standard Lean axioms:

1. **Complement dichotomy**: `Papers.arxiv_2212_00745.complement_dichotomy` and
   `Papers.arxiv_2212_00745.complement_dichotomy_completeEquipartite`.
2. **Threshold pair colors and triangle color multisets**:
   `Papers.arxiv_2212_00745.pairThresholdColor` and
   `Papers.arxiv_2212_00745.triColorMultiset` assigning `0`-based color indices to edges of
   `nK_t := (completeEquipartiteGraph n t)ᶜ` and nonedges of
   `K_{n×t} := completeEquipartiteGraph n t`.
3. **Triangle color distinctness and double-color exclusivity**:
   - No two distinct triangles in `nK_3` (nor parts in `K_{n×3}`) share the same color multiset.
   - Colors `ijj` and `iℓℓ` cannot appear on two distinct triangles in `nK_3` (nor parts in
     `K_{n×3}`) simultaneously, proved via the three interval-exclusion claims on `D = a₂ - a₁`.

## Main declarations

* `Papers.arxiv_2212_00745.complement_dichotomy`,
  `Papers.arxiv_2212_00745.complement_dichotomy_completeEquipartite`
* `Papers.arxiv_2212_00745.pairThresholdColor`,
  `Papers.arxiv_2212_00745.pairThresholdColor_mono`,
  `Papers.arxiv_2212_00745.triColorMultiset`
* `Papers.arxiv_2212_00745.noTwoSameColor_compl_of_inj`,
  `Papers.arxiv_2212_00745.noTwoSameColor_completeEquipartite_of_inj`,
  `Papers.arxiv_2212_00745.noTwoSameColor_compl`,
  `Papers.arxiv_2212_00745.noTwoSameColor_completeEquipartite`
* `Papers.arxiv_2212_00745.keyLowerBound_claim_ab_compl`,
  `Papers.arxiv_2212_00745.keyLowerBound_claim_bc_compl`,
  `Papers.arxiv_2212_00745.keyLowerBound_claim_ci_compl`,
  `Papers.arxiv_2212_00745.keyLowerBound_compl_of_inj`,
  `Papers.arxiv_2212_00745.keyLowerBound_completeEquipartite_of_inj`,
  `Papers.arxiv_2212_00745.keyLowerBound_compl`,
  `Papers.arxiv_2212_00745.keyLowerBound_completeEquipartite`

## Source correspondence

* `main.tex` (`arXiv:2212.00745`):
  - Proposition `\label{complement}` (L108–125) —
    `Papers.arxiv_2212_00745.complement_dichotomy`,
    `Papers.arxiv_2212_00745.complement_dichotomy_completeEquipartite` (via
    `SimpleGraph.thresholdNumber_compl_eq_or_pair` in
    `PaperLib.Combinatorics.SimpleGraph.Multithreshold`).
  - Edge and nonedge color definitions (L241–246, L723–725) —
    `Papers.arxiv_2212_00745.pairThresholdColor`,
    `Papers.arxiv_2212_00745.triColorMultiset`.
  - Lemma `\label{NoTwoSameColor}` `(i)` & `(ii)` (L275–297) —
    `Papers.arxiv_2212_00745.noTwoSameColor_compl`,
    `Papers.arxiv_2212_00745.noTwoSameColor_completeEquipartite`,
    `Papers.arxiv_2212_00745.noTwoSameColor_compl_of_inj`,
    `Papers.arxiv_2212_00745.noTwoSameColor_completeEquipartite_of_inj`.
  - Lemma `\label{KeyLowerBound}` `(i)` & `(ii)` and Claims 1–3 (L301–368) —
    `Papers.arxiv_2212_00745.keyLowerBound_claim_ab_compl`,
    `Papers.arxiv_2212_00745.keyLowerBound_claim_bc_compl`,
    `Papers.arxiv_2212_00745.keyLowerBound_claim_ci_compl`,
    `Papers.arxiv_2212_00745.keyLowerBound_compl`,
    `Papers.arxiv_2212_00745.keyLowerBound_completeEquipartite`,
    `Papers.arxiv_2212_00745.keyLowerBound_compl_of_inj`,
    `Papers.arxiv_2212_00745.keyLowerBound_completeEquipartite_of_inj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_00745

open SimpleGraph

section ComplementDichotomy

/-- Jamison--Sprague complement dichotomy: for every finite simple graph `G`, either
`Gᶜ.thresholdNumber = G.thresholdNumber` or
`({G.thresholdNumber, Gᶜ.thresholdNumber} : Finset ℕ) = {2 * k, 2 * k + 1}` for some `k : ℕ`. -/
theorem complement_dichotomy {V : Type*} [Finite V] (G : SimpleGraph V) :
    Gᶜ.thresholdNumber = G.thresholdNumber ∨
      ∃ k : ℕ, ({G.thresholdNumber, Gᶜ.thresholdNumber} : Finset ℕ) = {2 * k, 2 * k + 1} :=
  G.thresholdNumber_compl_eq_or_pair

/-- Complement dichotomy specialized to complete equipartite graphs `K_{n×t}` and their
complements `nK_t = (completeEquipartiteGraph n t)ᶜ`. -/
theorem complement_dichotomy_completeEquipartite (n t : ℕ) :
    ((completeEquipartiteGraph n t)ᶜ).thresholdNumber =
        (completeEquipartiteGraph n t).thresholdNumber ∨
      ∃ k : ℕ,
        ({(completeEquipartiteGraph n t).thresholdNumber,
            ((completeEquipartiteGraph n t)ᶜ).thresholdNumber} : Finset ℕ) =
          {2 * k, 2 * k + 1} :=
  (completeEquipartiteGraph n t).thresholdNumber_compl_eq_or_pair

end ComplementDichotomy

section ColorsAndMultisets

/-- The `0`-based threshold color assigned to a vertex pair `(u, v)` under thresholds
`θ : Fin k → ℝ` and ranks `r : V → ℝ`, defined as `thresholdCount θ (r u + r v) / 2`.
In a representation of `nK_t`, edge counts are odd (`2 * c + 1`), and in a representation of
`K_{n×t}`, nonedge counts are even (`2 * c`), matching color index `c` in both cases. -/
noncomputable def pairThresholdColor {V : Type*} {k : ℕ} (θ : Fin k → ℝ) (r : V → ℝ)
    (u v : V) : ℕ :=
  thresholdCount θ (r u + r v) / 2

theorem pairThresholdColor_def {V : Type*} {k : ℕ} (θ : Fin k → ℝ) (r : V → ℝ)
    (u v : V) : pairThresholdColor θ r u v = thresholdCount θ (r u + r v) / 2 := by rfl

theorem pairThresholdColor_comm {V : Type*} {k : ℕ} (θ : Fin k → ℝ) (r : V → ℝ)
    (u v : V) : pairThresholdColor θ r u v = pairThresholdColor θ r v u := by
  simp [pairThresholdColor, add_comm]

theorem pairThresholdColor_comp {V W : Type*} {k : ℕ} (θ : Fin k → ℝ) (r : W → ℝ)
    (f : V → W) (u v : V) :
    pairThresholdColor θ (r ∘ f) u v = pairThresholdColor θ r (f u) (f v) := by rfl

/-- Monotonicity of `pairThresholdColor` with respect to vertex rank sums. -/
theorem pairThresholdColor_mono {V : Type*} {k : ℕ} {θ : Fin k → ℝ} {r : V → ℝ}
    {u₁ v₁ u₂ v₂ : V} (h : r u₁ + r v₁ ≤ r u₂ + r v₂) :
    pairThresholdColor θ r u₁ v₁ ≤ pairThresholdColor θ r u₂ v₂ :=
  Nat.div_le_div_right (thresholdCount_mono θ h)

/-- The multiset of three pair colors determined by a vertex triple `v : Fin 3 → V`. -/
noncomputable def triColorMultiset {V : Type*} {k : ℕ} (θ : Fin k → ℝ) (r : V → ℝ)
    (v : Fin 3 → V) : Multiset ℕ :=
  {pairThresholdColor θ r (v 0) (v 1), pairThresholdColor θ r (v 0) (v 2),
    pairThresholdColor θ r (v 1) (v 2)}

theorem triColorMultiset_def {V : Type*} {k : ℕ} (θ : Fin k → ℝ) (r : V → ℝ)
    (v : Fin 3 → V) :
    triColorMultiset θ r v =
      {pairThresholdColor θ r (v 0) (v 1), pairThresholdColor θ r (v 0) (v 2),
        pairThresholdColor θ r (v 1) (v 2)} := by rfl

@[simp]
theorem card_triColorMultiset {V : Type*} {k : ℕ} (θ : Fin k → ℝ) (r : V → ℝ)
    (v : Fin 3 → V) : (triColorMultiset θ r v).card = 3 := by
  simp [triColorMultiset]

theorem pairThresholdColor_mem_triColorMultiset {V : Type*} {k : ℕ} (θ : Fin k → ℝ)
    (r : V → ℝ) (v : Fin 3 → V) {a b : Fin 3} (hab : a ≠ b) :
    pairThresholdColor θ r (v a) (v b) ∈ triColorMultiset θ r v := by
  rw [triColorMultiset_def]
  have h10 := pairThresholdColor_comm θ r (v 1) (v 0)
  have h20 := pairThresholdColor_comm θ r (v 2) (v 0)
  have h21 := pairThresholdColor_comm θ r (v 2) (v 1)
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · simp
  · simp
  · simp [h10]
  · exact absurd rfl hab
  · simp
  · simp [h20]
  · simp [h21]
  · exact absurd rfl hab

theorem thresholdCount_eq_pair_compl {n t k : ℕ} {r : Fin n × Fin t → ℝ} {θ : Fin k → ℝ}
    (hrep : ((completeEquipartiteGraph n t)ᶜ).IsKThresholdRep k r θ) (p : Fin n)
    {a b : Fin t} (hab : a ≠ b) :
    thresholdCount θ (r (p, a) + r (p, b)) = 2 * pairThresholdColor θ r (p, a) (p, b) + 1 := by
  have hadj : ((completeEquipartiteGraph n t)ᶜ).Adj (p, a) (p, b) := by
    simp [compl_adj, hab]
  have hod : Odd (thresholdCount θ (r (p, a) + r (p, b))) := (hrep.adj_iff hadj.ne).mp hadj
  rcases hod with ⟨c, hc⟩
  have hdiv : pairThresholdColor θ r (p, a) (p, b) = c := by
    rw [pairThresholdColor_def, hc]
    omega
  omega

theorem pairThresholdColor_lt_of_compl {n t k : ℕ} {r : Fin n × Fin t → ℝ} {θ : Fin k → ℝ}
    (hrep : ((completeEquipartiteGraph n t)ᶜ).IsKThresholdRep k r θ) {p : Fin n}
    {a b : Fin t} (hab : a ≠ b) :
    pairThresholdColor θ r (p, a) (p, b) < (k + 1) / 2 := by
  have h1 := thresholdCount_eq_pair_compl hrep p hab
  have h2 := thresholdCount_le θ (r (p, a) + r (p, b))
  omega

theorem thresholdCount_eq_pair_completeEquipartite {n t k : ℕ} {r : Fin n × Fin t → ℝ}
    {θ : Fin k → ℝ} (hrep : (completeEquipartiteGraph n t).IsKThresholdRep k r θ) (p : Fin n)
    {a b : Fin t} (hab : a ≠ b) :
    thresholdCount θ (r (p, a) + r (p, b)) = 2 * pairThresholdColor θ r (p, a) (p, b) := by
  have hnadj : ¬ (completeEquipartiteGraph n t).Adj (p, a) (p, b) := by simp
  have hne : (p, a) ≠ (p, b) := fun h ↦ hab (congrArg Prod.snd h)
  have hev : Even (thresholdCount θ (r (p, a) + r (p, b))) :=
    Nat.not_odd_iff_even.mp (mt (hrep.adj_iff hne).mpr hnadj)
  rcases hev with ⟨c, hc⟩
  have hdiv : pairThresholdColor θ r (p, a) (p, b) = c := by
    rw [pairThresholdColor_def, hc]
    omega
  omega

theorem pairThresholdColor_lt_of_completeEquipartite {n t k : ℕ} {r : Fin n × Fin t → ℝ}
    {θ : Fin k → ℝ} (hrep : (completeEquipartiteGraph n t).IsKThresholdRep k r θ) {p : Fin n}
    {a b : Fin t} (hab : a ≠ b) :
    pairThresholdColor θ r (p, a) (p, b) < (k + 2) / 2 := by
  have h1 := thresholdCount_eq_pair_completeEquipartite hrep p hab
  have h2 := thresholdCount_le θ (r (p, a) + r (p, b))
  omega

end ColorsAndMultisets

section PuleoAndKeyLowerBounds

private lemma between_ne_pairColor_compl {n t k : ℕ} {r : Fin n × Fin t → ℝ} {θ : Fin k → ℝ}
    (hrep : ((completeEquipartiteGraph n t)ᶜ).IsKThresholdRep k r θ)
    {u₁ v₁ u₂ v₂ u v : Fin n × Fin t} (h1 : u₁.1 = v₁.1) (h1' : u₁.2 ≠ v₁.2)
    (h2 : u₂.1 = v₂.1) (h2' : u₂.2 ≠ v₂.2) (huv : u.1 ≠ v.1)
    (hlo : r u₁ + r v₁ ≤ r u + r v) (hhi : r u + r v ≤ r u₂ + r v₂) :
    pairThresholdColor θ r u₁ v₁ ≠ pairThresholdColor θ r u₂ v₂ := by
  intro hcol
  rcases u₁ with ⟨p₁, a₁⟩; rcases v₁ with ⟨q₁, b₁⟩
  rcases u₂ with ⟨p₂, a₂⟩; rcases v₂ with ⟨q₂, b₂⟩
  change p₁ = q₁ at h1; change p₂ = q₂ at h2; subst h1 h2
  dsimp only at h1' h2' hcol
  have hc1 := thresholdCount_eq_pair_compl hrep p₁ h1'
  have hc2 := thresholdCount_eq_pair_compl hrep p₂ h2'
  have hce : thresholdCount θ (r (p₁, a₁) + r (p₁, b₁)) =
      thresholdCount θ (r (p₂, a₂) + r (p₂, b₂)) := by omega
  have hmid := thresholdCount_eq_of_le_of_le_of_eq θ hlo hhi hce
  have hne : u ≠ v := fun h ↦ huv (congrArg Prod.fst h)
  have hadj : ((completeEquipartiteGraph n t)ᶜ).Adj u v :=
    (hrep.adj_iff hne).mpr ⟨pairThresholdColor θ r (p₁, a₁) (p₁, b₁), by omega⟩
  simp [compl_adj, huv] at hadj

private lemma between_ne_pairColor_completeEquipartite {n t k : ℕ}
    {r : Fin n × Fin t → ℝ} {θ : Fin k → ℝ}
    (hrep : (completeEquipartiteGraph n t).IsKThresholdRep k r θ)
    {u₁ v₁ u₂ v₂ u v : Fin n × Fin t} (h1 : u₁.1 = v₁.1) (h1' : u₁.2 ≠ v₁.2)
    (h2 : u₂.1 = v₂.1) (h2' : u₂.2 ≠ v₂.2) (huv : u.1 ≠ v.1)
    (hlo : r u₁ + r v₁ ≤ r u + r v) (hhi : r u + r v ≤ r u₂ + r v₂) :
    pairThresholdColor θ r u₁ v₁ ≠ pairThresholdColor θ r u₂ v₂ := by
  intro hcol
  rcases u₁ with ⟨p₁, a₁⟩; rcases v₁ with ⟨q₁, b₁⟩
  rcases u₂ with ⟨p₂, a₂⟩; rcases v₂ with ⟨q₂, b₂⟩
  change p₁ = q₁ at h1; change p₂ = q₂ at h2; subst h1 h2
  dsimp only at h1' h2' hcol
  have hc1 := thresholdCount_eq_pair_completeEquipartite hrep p₁ h1'
  have hc2 := thresholdCount_eq_pair_completeEquipartite hrep p₂ h2'
  have hce : thresholdCount θ (r (p₁, a₁) + r (p₁, b₁)) =
      thresholdCount θ (r (p₂, a₂) + r (p₂, b₂)) := by omega
  have hmid := thresholdCount_eq_of_le_of_le_of_eq θ hlo hhi hce
  have hne : u ≠ v := fun h ↦ huv (congrArg Prod.fst h)
  have hev : Even (thresholdCount θ (r u + r v)) :=
    ⟨pairThresholdColor θ r (p₁, a₁) (p₁, b₁), by omega⟩
  have hnadj : ¬ (completeEquipartiteGraph n t).Adj u v :=
    mt (hrep.adj_iff hne).mp (Nat.not_odd_iff_even.mpr hev)
  simp [huv] at hnadj

private lemma multiset_pair_eq {α : Type*} {x y u v : α}
    (h : ({x, y} : Multiset α) = {u, v}) : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  classical
  have hx : x ∈ ({u, v} : Multiset α) := h ▸ by simp
  rcases (by simpa using hx : x = u ∨ x = v) with rfl | rfl
  · exact Or.inl ⟨rfl, by simpa using congrArg (Multiset.erase · x) h⟩
  · have h' : ({x, y} : Multiset α) = {x, u} := h.trans (Multiset.pair_comm u x)
    exact Or.inr ⟨rfl, by simpa using congrArg (Multiset.erase · x) h'⟩

private lemma multiset_three_eq {α : Type*} {x y z u v w : α}
    (h : ({x, y, z} : Multiset α) = {u, v, w}) :
    (x = u ∧ ((y = v ∧ z = w) ∨ (y = w ∧ z = v))) ∨
    (x = v ∧ ((y = u ∧ z = w) ∨ (y = w ∧ z = u))) ∨
    (x = w ∧ ((y = u ∧ z = v) ∨ (y = v ∧ z = u))) := by
  classical
  have hx : x ∈ ({u, v, w} : Multiset α) := h ▸ by simp
  rcases (by simpa using hx : x = u ∨ x = v ∨ x = w) with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, multiset_pair_eq (by simpa using congrArg (Multiset.erase · x) h)⟩
  · have h' : ({x, y, z} : Multiset α) = {x, u, w} := h.trans (Multiset.cons_swap u x {w})
    exact Or.inr <| Or.inl ⟨rfl, multiset_pair_eq (by simpa using congrArg (Multiset.erase · x) h')⟩
  · have h' : ({x, y, z} : Multiset α) = {x, u, v} := by
      calc ({x, y, z} : Multiset α) = {u, v, x} := h
        _ = u ::ₘ ({x, v} : Multiset α) := congrArg (u ::ₘ ·) (Multiset.pair_comm v x)
        _ = {x, u, v} := Multiset.cons_swap u x {v}
    exact Or.inr <| Or.inr ⟨rfl, multiset_pair_eq (by simpa using congrArg (Multiset.erase · x) h')⟩

private lemma exists_perm_of_triColorMultiset_eq {V : Type*} {k : ℕ} (θ : Fin k → ℝ)
    (r : V → ℝ) {u v : Fin 3 → V}
    (h : triColorMultiset θ r u = triColorMultiset θ r v) :
    ∃ σ : Equiv.Perm (Fin 3),
      pairThresholdColor θ r (u 0) (u 1) = pairThresholdColor θ r (v (σ 0)) (v (σ 1)) ∧
      pairThresholdColor θ r (u 0) (u 2) = pairThresholdColor θ r (v (σ 0)) (v (σ 2)) ∧
      pairThresholdColor θ r (u 1) (u 2) = pairThresholdColor θ r (v (σ 1)) (v (σ 2)) := by
  rw [triColorMultiset_def, triColorMultiset_def] at h
  rcases multiset_three_eq h with
    ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
  · exact ⟨1, h1, h2, h3⟩
  · refine ⟨Equiv.swap 0 1, ?_, ?_, ?_⟩ <;>
      simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, pairThresholdColor_comm]
  · refine ⟨Equiv.swap 1 2, ?_, ?_, ?_⟩ <;>
      simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, pairThresholdColor_comm]
  · refine ⟨Equiv.swap 1 2 * Equiv.swap 0 1, ?_, ?_, ?_⟩ <;>
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, pairThresholdColor_comm]
  · refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, ?_, ?_, ?_⟩ <;>
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, pairThresholdColor_comm]
  · refine ⟨Equiv.swap 0 2, ?_, ?_, ?_⟩ <;>
      simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, pairThresholdColor_comm]

private lemma exists_perm_double_of_triColorMultiset_eq {V : Type*} {k : ℕ} (θ : Fin k → ℝ)
    (r : V → ℝ) {u : Fin 3 → V} {i j : ℕ} (h : triColorMultiset θ r u = {i, j, j}) :
    ∃ σ : Equiv.Perm (Fin 3),
      pairThresholdColor θ r (u (σ 0)) (u (σ 2)) = i ∧
      pairThresholdColor θ r (u (σ 0)) (u (σ 1)) = j ∧
      pairThresholdColor θ r (u (σ 1)) (u (σ 2)) = j := by
  rw [triColorMultiset_def] at h
  rcases multiset_three_eq h with
    ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
  · refine ⟨Equiv.swap 1 2, ?_, ?_, ?_⟩ <;>
      simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, pairThresholdColor_comm]
  · refine ⟨Equiv.swap 1 2, ?_, ?_, ?_⟩ <;>
      simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, pairThresholdColor_comm]
  · exact ⟨1, h2, h1, h3⟩
  · refine ⟨Equiv.swap 0 1, ?_, ?_, ?_⟩ <;>
      simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, pairThresholdColor_comm]
  · exact ⟨1, h2, h1, h3⟩
  · refine ⟨Equiv.swap 0 1, ?_, ?_, ?_⟩ <;>
      simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, pairThresholdColor_comm]

private lemma two_le_of_three_real (r s : Fin 3 → ℝ) :
    (∃ i j : Fin 3, i ≠ j ∧ r i ≤ s i ∧ r j ≤ s j) ∨
      (∃ i j : Fin 3, i ≠ j ∧ s i ≤ r i ∧ s j ≤ r j) := by
  by_cases h0 : r 0 ≤ s 0 <;> by_cases h1 : r 1 ≤ s 1 <;> by_cases h2 : r 2 ≤ s 2
  · exact Or.inl ⟨0, 1, by decide, h0, h1⟩
  · exact Or.inl ⟨0, 1, by decide, h0, h1⟩
  · exact Or.inl ⟨0, 2, by decide, h0, h2⟩
  · exact Or.inr ⟨1, 2, by decide, le_of_not_ge h1, le_of_not_ge h2⟩
  · exact Or.inl ⟨1, 2, by decide, h1, h2⟩
  · exact Or.inr ⟨0, 2, by decide, le_of_not_ge h0, le_of_not_ge h2⟩
  · exact Or.inr ⟨0, 1, by decide, le_of_not_ge h0, le_of_not_ge h1⟩
  · exact Or.inr ⟨0, 1, by decide, le_of_not_ge h0, le_of_not_ge h1⟩

private lemma noTwoSameColor_core {n t k : ℕ} {r : Fin n × Fin t → ℝ} {θ : Fin k → ℝ}
    (hbtw : ∀ ⦃u₁ v₁ u₂ v₂ u v : Fin n × Fin t⦄,
      u₁.1 = v₁.1 → u₁.2 ≠ v₁.2 → u₂.1 = v₂.1 → u₂.2 ≠ v₂.2 → u.1 ≠ v.1 →
      r u₁ + r v₁ ≤ r u + r v → r u + r v ≤ r u₂ + r v₂ →
      pairThresholdColor θ r u₁ v₁ ≠ pairThresholdColor θ r u₂ v₂)
    {p q : Fin n} (hpq : p ≠ q) (f g : Fin 3 ↪ Fin t) :
    triColorMultiset θ r (fun i ↦ (p, f i)) ≠ triColorMultiset θ r (fun i ↦ (q, g i)) := by
  intro heq
  obtain ⟨σ, h01, h02, h12⟩ := exists_perm_of_triColorMultiset_eq θ r heq
  let g' : Fin 3 ↪ Fin t := σ.toEmbedding.trans g
  have hcol : ∀ {a b : Fin 3}, a ≠ b →
      pairThresholdColor θ r (p, f a) (p, f b) =
        pairThresholdColor θ r (q, g' a) (q, g' b) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact h01
    · exact h02
    · rw [pairThresholdColor_comm, pairThresholdColor_comm _ _ (q, _)]; exact h01
    · exact absurd rfl hab
    · exact h12
    · rw [pairThresholdColor_comm, pairThresholdColor_comm _ _ (q, _)]; exact h02
    · rw [pairThresholdColor_comm, pairThresholdColor_comm _ _ (q, _)]; exact h12
    · exact absurd rfl hab
  rcases two_le_of_three_real (fun i ↦ r (p, f i)) (fun i ↦ r (q, g' i)) with
    ⟨i, j, hij, hi, hj⟩ | ⟨i, j, hij, hi, hj⟩
  · exact hbtw (u₁ := (p, f i)) (v₁ := (p, f j)) (u₂ := (q, g' i)) (v₂ := (q, g' j))
      (u := (p, f i)) (v := (q, g' j)) rfl (f.injective.ne hij) rfl (g'.injective.ne hij) hpq
      (by linarith) (by linarith) (hcol hij)
  · exact hbtw (u₁ := (q, g' i)) (v₁ := (q, g' j)) (u₂ := (p, f i)) (v₂ := (p, f j))
      (u := (q, g' i)) (v := (p, f j)) rfl (g'.injective.ne hij) rfl (f.injective.ne hij)
      hpq.symm (by linarith) (by linarith) (hcol hij).symm

/-- In any `k`-threshold representation of `nK_t = (completeEquipartiteGraph n t)ᶜ`, no two
triangles in distinct components `p ≠ q` have the same edge-color multiset. -/
theorem noTwoSameColor_compl_of_inj {n t k : ℕ} {r : Fin n × Fin t → ℝ} {θ : Fin k → ℝ}
    (hrep : ((completeEquipartiteGraph n t)ᶜ).IsKThresholdRep k r θ)
    {p q : Fin n} (hpq : p ≠ q) (f g : Fin 3 ↪ Fin t) :
    triColorMultiset θ r (fun i ↦ (p, f i)) ≠ triColorMultiset θ r (fun i ↦ (q, g i)) :=
  noTwoSameColor_core (fun _ _ _ _ _ _ h1 h1' h2 h2' huv ↦
    between_ne_pairColor_compl hrep h1 h1' h2 h2' huv) hpq f g

/-- In any `k`-threshold representation of `K_{n×t} = completeEquipartiteGraph n t`, no two
vertex triples in distinct parts `p ≠ q` have the same nonedge-color multiset. -/
theorem noTwoSameColor_completeEquipartite_of_inj {n t k : ℕ} {r : Fin n × Fin t → ℝ}
    {θ : Fin k → ℝ} (hrep : (completeEquipartiteGraph n t).IsKThresholdRep k r θ)
    {p q : Fin n} (hpq : p ≠ q) (f g : Fin 3 ↪ Fin t) :
    triColorMultiset θ r (fun i ↦ (p, f i)) ≠ triColorMultiset θ r (fun i ↦ (q, g i)) :=
  noTwoSameColor_core (fun _ _ _ _ _ _ h1 h1' h2 h2' huv ↦
    between_ne_pairColor_completeEquipartite hrep h1 h1' h2 h2' huv) hpq f g

/-- Puleo's lemma for `nK_3`: in any `k`-threshold representation of
`(completeEquipartiteGraph n 3)ᶜ`, no two distinct triangles have the same multiset of edge
colors. -/
theorem noTwoSameColor_compl {n k : ℕ} {r : Fin n × Fin 3 → ℝ} {θ : Fin k → ℝ}
    (hrep : ((completeEquipartiteGraph n 3)ᶜ).IsKThresholdRep k r θ)
    {p q : Fin n} (hpq : p ≠ q) :
    triColorMultiset θ r (fun i ↦ (p, i)) ≠ triColorMultiset θ r (fun i ↦ (q, i)) :=
  noTwoSameColor_compl_of_inj hrep hpq (Function.Embedding.refl _) (Function.Embedding.refl _)

/-- Puleo's lemma for `K_{n×3}`: in any `k`-threshold representation of
`completeEquipartiteGraph n 3`, no two distinct parts have the same multiset of nonedge colors. -/
theorem noTwoSameColor_completeEquipartite {n k : ℕ} {r : Fin n × Fin 3 → ℝ} {θ : Fin k → ℝ}
    (hrep : (completeEquipartiteGraph n 3).IsKThresholdRep k r θ)
    {p q : Fin n} (hpq : p ≠ q) :
    triColorMultiset θ r (fun i ↦ (p, i)) ≠ triColorMultiset θ r (fun i ↦ (q, i)) :=
  noTwoSameColor_completeEquipartite_of_inj hrep hpq (Function.Embedding.refl _)
    (Function.Embedding.refl _)

/-- First interval-exclusion claim in the double-color impossibility proof on `nK_t`: for
distinct components `p ≠ q` with equal repeated color on `(p, x₁)-(p, x₂)` and `(p, x₂)-(p, x₃)`,
the gap `D = (r (q, y₁) + r (q, y₃)) - (r (p, x₁) + r (p, x₃))` avoids `[A, B]`. -/
theorem keyLowerBound_claim_ab_compl {n t k : ℕ} {r : Fin n × Fin t → ℝ} {θ : Fin k → ℝ}
    (hrep : ((completeEquipartiteGraph n t)ᶜ).IsKThresholdRep k r θ)
    {p q : Fin n} (hpq : p ≠ q) {x₁ x₂ x₃ y₁ y₂ y₃ : Fin t}
    (hx12 : x₁ ≠ x₂) (hx23 : x₂ ≠ x₃)
    (hcj : pairThresholdColor θ r (p, x₁) (p, x₂) = pairThresholdColor θ r (p, x₂) (p, x₃)) :
    (r (q, y₁) + r (q, y₃)) - (r (p, x₁) + r (p, x₃)) ∉
      Set.Icc
        ((r (p, x₁) + r (p, x₂)) - (r (p, x₂) + r (p, x₃)) +
          (r (q, y₁) + r (q, y₂)) - (r (q, y₂) + r (q, y₃)))
        (-(r (p, x₁) + r (p, x₂)) + (r (p, x₂) + r (p, x₃)) +
          (r (q, y₁) + r (q, y₂)) - (r (q, y₂) + r (q, y₃))) := by
  rintro ⟨hlo, hhi⟩
  exact between_ne_pairColor_compl hrep (u₁ := (p, x₁)) (v₁ := (p, x₂))
    (u₂ := (p, x₂)) (v₂ := (p, x₃)) (u := (p, x₂)) (v := (q, y₃))
    rfl hx12 rfl hx23 hpq (by linarith) (by linarith) hcj

/-- Second interval-exclusion claim in the double-color impossibility proof on `nK_t`: for
distinct components `p ≠ q` with equal repeated color on `(q, y₁)-(q, y₂)` and `(q, y₂)-(q, y₃)`,
the gap `D = (r (q, y₁) + r (q, y₃)) - (r (p, x₁) + r (p, x₃))` avoids `[B, C]`. -/
theorem keyLowerBound_claim_bc_compl {n t k : ℕ} {r : Fin n × Fin t → ℝ} {θ : Fin k → ℝ}
    (hrep : ((completeEquipartiteGraph n t)ᶜ).IsKThresholdRep k r θ)
    {p q : Fin n} (hpq : p ≠ q) {x₁ x₂ x₃ y₁ y₂ y₃ : Fin t}
    (hy12 : y₁ ≠ y₂) (hy23 : y₂ ≠ y₃)
    (hcl : pairThresholdColor θ r (q, y₁) (q, y₂) = pairThresholdColor θ r (q, y₂) (q, y₃)) :
    (r (q, y₁) + r (q, y₃)) - (r (p, x₁) + r (p, x₃)) ∉
      Set.Icc
        (-(r (p, x₁) + r (p, x₂)) + (r (p, x₂) + r (p, x₃)) +
          (r (q, y₁) + r (q, y₂)) - (r (q, y₂) + r (q, y₃)))
        (-(r (p, x₁) + r (p, x₂)) + (r (p, x₂) + r (p, x₃)) -
          (r (q, y₁) + r (q, y₂)) + (r (q, y₂) + r (q, y₃))) := by
  rintro ⟨hlo, hhi⟩
  exact between_ne_pairColor_compl hrep (u₁ := (q, y₁)) (v₁ := (q, y₂))
    (u₂ := (q, y₂)) (v₂ := (q, y₃)) (u := (p, x₃)) (v := (q, y₂))
    rfl hy12 rfl hy23 hpq (by linarith) (by linarith) hcl

/-- Third interval-exclusion claim in the double-color impossibility proof on `nK_t`: for
distinct components `p ≠ q` with equal shared color on `(p, x₁)-(p, x₃)` and `(q, y₁)-(q, y₃)`
and ordered sums `b₁ ≤ b₂`, `c₁ ≤ c₂`, `a₁ ≤ a₂`, the gap `D = a₂ - a₁` avoids `[C, ∞)`. -/
theorem keyLowerBound_claim_ci_compl {n t k : ℕ} {r : Fin n × Fin t → ℝ} {θ : Fin k → ℝ}
    (hrep : ((completeEquipartiteGraph n t)ᶜ).IsKThresholdRep k r θ)
    {p q : Fin n} (hpq : p ≠ q) {x₁ x₂ x₃ y₁ y₂ y₃ : Fin t}
    (hx13 : x₁ ≠ x₃) (hy13 : y₁ ≠ y₃)
    (hci : pairThresholdColor θ r (p, x₁) (p, x₃) = pairThresholdColor θ r (q, y₁) (q, y₃))
    (hb : r (p, x₁) + r (p, x₂) ≤ r (p, x₂) + r (p, x₃))
    (hc : r (q, y₁) + r (q, y₂) ≤ r (q, y₂) + r (q, y₃))
    (ha : r (p, x₁) + r (p, x₃) ≤ r (q, y₁) + r (q, y₃)) :
    (r (q, y₁) + r (q, y₃)) - (r (p, x₁) + r (p, x₃)) ∉
      Set.Ici
        (-(r (p, x₁) + r (p, x₂)) + (r (p, x₂) + r (p, x₃)) -
          (r (q, y₁) + r (q, y₂)) + (r (q, y₂) + r (q, y₃))) := by
  intro hge
  rw [Set.mem_Ici] at hge
  exact between_ne_pairColor_compl hrep (u₁ := (p, x₁)) (v₁ := (p, x₃))
    (u₂ := (q, y₁)) (v₂ := (q, y₃)) (u := (p, x₃)) (v := (q, y₃))
    rfl hx13 rfl hy13 hpq (by linarith) (by linarith) hci

private lemma keyLowerBound_step {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (hb : x₁ + x₂ ≤ x₂ + x₃) (hc : y₁ + y₂ ≤ y₂ + y₃) (ha : x₁ + x₃ ≤ y₁ + y₃)
    (h1 : ¬ (x₁ + x₂ ≤ x₂ + y₃ ∧ x₂ + y₃ ≤ x₂ + x₃))
    (h2 : ¬ (y₁ + y₂ ≤ x₃ + y₂ ∧ x₃ + y₂ ≤ y₂ + y₃))
    (h3 : ¬ (x₁ + x₃ ≤ x₃ + y₃ ∧ x₃ + y₃ ≤ y₁ + y₃)) : False := by
  let a₁ := x₁ + x₃
  let a₂ := y₁ + y₃
  let b₁ := x₁ + x₂
  let b₂ := x₂ + x₃
  let c₁ := y₁ + y₂
  let c₂ := y₂ + y₃
  let D := a₂ - a₁
  let A := b₁ - b₂ + c₁ - c₂
  let B := -b₁ + b₂ + c₁ - c₂
  let C := -b₁ + b₂ - c₁ + c₂
  have hc1 : ¬ (A ≤ D ∧ D ≤ B) := fun h ↦ h1 ⟨by linarith, by linarith⟩
  have hc2 : ¬ (B ≤ D ∧ D ≤ C) := fun h ↦ h2 ⟨by linarith, by linarith⟩
  have hc3 : ¬ (-D ≤ C ∧ C ≤ D) := fun h ↦ h3 ⟨by linarith, by linarith⟩
  have hD : 0 ≤ D := sub_nonneg.mpr ha
  have hA : A ≤ 0 := by dsimp [A, b₁, b₂, c₁, c₂]; linarith
  rcases le_total D B with hDB | hBD
  · exact hc1 ⟨hA.trans hD, hDB⟩
  · rcases le_total D C with hDC | hCD
    · exact hc2 ⟨hBD, hDC⟩
    · exact hc3 ⟨by dsimp [C, b₁, b₂, c₁, c₂]; linarith, hCD⟩

private lemma keyLowerBound_ordered {n t k : ℕ} {r : Fin n × Fin t → ℝ} {θ : Fin k → ℝ}
    (hbtw : ∀ ⦃u₁ v₁ u₂ v₂ u v : Fin n × Fin t⦄,
      u₁.1 = v₁.1 → u₁.2 ≠ v₁.2 → u₂.1 = v₂.1 → u₂.2 ≠ v₂.2 → u.1 ≠ v.1 →
      r u₁ + r v₁ ≤ r u + r v → r u + r v ≤ r u₂ + r v₂ →
      pairThresholdColor θ r u₁ v₁ ≠ pairThresholdColor θ r u₂ v₂)
    {p q : Fin n} (hpq : p ≠ q) {x₁ x₂ x₃ y₁ y₂ y₃ : Fin t}
    (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx23 : x₂ ≠ x₃)
    (hy12 : y₁ ≠ y₂) (hy13 : y₁ ≠ y₃) (hy23 : y₂ ≠ y₃)
    (hci : pairThresholdColor θ r (p, x₁) (p, x₃) = pairThresholdColor θ r (q, y₁) (q, y₃))
    (hcj : pairThresholdColor θ r (p, x₁) (p, x₂) = pairThresholdColor θ r (p, x₂) (p, x₃))
    (hcl : pairThresholdColor θ r (q, y₁) (q, y₂) = pairThresholdColor θ r (q, y₂) (q, y₃))
    (hb : r (p, x₁) + r (p, x₂) ≤ r (p, x₂) + r (p, x₃))
    (hc : r (q, y₁) + r (q, y₂) ≤ r (q, y₂) + r (q, y₃))
    (ha : r (p, x₁) + r (p, x₃) ≤ r (q, y₁) + r (q, y₃)) : False := by
  refine keyLowerBound_step hb hc ha ?_ ?_ ?_
  · rintro ⟨hlo, hhi⟩
    exact hbtw (u₁ := (p, x₁)) (v₁ := (p, x₂)) (u₂ := (p, x₂)) (v₂ := (p, x₃))
      (u := (p, x₂)) (v := (q, y₃)) rfl hx12 rfl hx23 hpq hlo hhi hcj
  · rintro ⟨hlo, hhi⟩
    exact hbtw (u₁ := (q, y₁)) (v₁ := (q, y₂)) (u₂ := (q, y₂)) (v₂ := (q, y₃))
      (u := (p, x₃)) (v := (q, y₂)) rfl hy12 rfl hy23 hpq hlo hhi hcl
  · rintro ⟨hlo, hhi⟩
    exact hbtw (u₁ := (p, x₁)) (v₁ := (p, x₃)) (u₂ := (q, y₁)) (v₂ := (q, y₃))
      (u := (p, x₃)) (v := (q, y₃)) rfl hx13 rfl hy13 hpq hlo hhi hci

private lemma keyLowerBound_core {n t k : ℕ} {r : Fin n × Fin t → ℝ} {θ : Fin k → ℝ}
    (hbtw : ∀ ⦃u₁ v₁ u₂ v₂ u v : Fin n × Fin t⦄,
      u₁.1 = v₁.1 → u₁.2 ≠ v₁.2 → u₂.1 = v₂.1 → u₂.2 ≠ v₂.2 → u.1 ≠ v.1 →
      r u₁ + r v₁ ≤ r u + r v → r u + r v ≤ r u₂ + r v₂ →
      pairThresholdColor θ r u₁ v₁ ≠ pairThresholdColor θ r u₂ v₂)
    {p q : Fin n} (hpq : p ≠ q) (f g : Fin 3 ↪ Fin t) {i j l : ℕ}
    (hp : triColorMultiset θ r (fun a ↦ (p, f a)) = {i, j, j})
    (hq : triColorMultiset θ r (fun a ↦ (q, g a)) = {i, l, l}) : False := by
  obtain ⟨σ, hp13, hp12, hp23⟩ := exists_perm_double_of_triColorMultiset_eq θ r hp
  obtain ⟨τ, hq13, hq12, hq23⟩ := exists_perm_double_of_triColorMultiset_eq θ r hq
  let f' : Fin 3 ↪ Fin t := σ.toEmbedding.trans f
  let g' : Fin 3 ↪ Fin t := τ.toEmbedding.trans g
  have orient : ∀ (p0 : Fin n) (u : Fin 3 ↪ Fin t) {c0 c1 : ℕ},
      pairThresholdColor θ r (p0, u 0) (p0, u 2) = c0 →
      pairThresholdColor θ r (p0, u 0) (p0, u 1) = c1 →
      pairThresholdColor θ r (p0, u 1) (p0, u 2) = c1 →
      ∃ x₁ x₂ x₃ : Fin t, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
        pairThresholdColor θ r (p0, x₁) (p0, x₃) = c0 ∧
        pairThresholdColor θ r (p0, x₁) (p0, x₂) = c1 ∧
        pairThresholdColor θ r (p0, x₂) (p0, x₃) = c1 ∧
        r (p0, x₁) + r (p0, x₂) ≤ r (p0, x₂) + r (p0, x₃) := by
    intro p0 u c0 c1 h13 h12 h23
    rcases le_total (r (p0, u 0)) (r (p0, u 2)) with hle | hle
    · refine ⟨u 0, u 1, u 2, u.injective.ne (by decide), u.injective.ne (by decide),
        u.injective.ne (by decide), h13, h12, h23, by linarith⟩
    · refine ⟨u 2, u 1, u 0, u.injective.ne (by decide), u.injective.ne (by decide),
        u.injective.ne (by decide), ?_, ?_, ?_, by linarith⟩ <;>
        simp [pairThresholdColor_comm, h13, h12, h23]
  obtain ⟨x₁, x₂, x₃, hx12, hx13, hx23, hxi, hxj1, hxj2, hxb⟩ :=
    orient p f' hp13 hp12 hp23
  obtain ⟨y₁, y₂, y₃, hy12, hy13, hy23, hyi, hyl1, hyl2, hyc⟩ :=
    orient q g' hq13 hq12 hq23
  rcases le_total (r (p, x₁) + r (p, x₃)) (r (q, y₁) + r (q, y₃)) with hle | hle
  · exact keyLowerBound_ordered hbtw hpq hx12 hx13 hx23 hy12 hy13 hy23
      (hxi.trans hyi.symm) (hxj1.trans hxj2.symm) (hyl1.trans hyl2.symm) hxb hyc hle
  · exact keyLowerBound_ordered hbtw hpq.symm hy12 hy13 hy23 hx12 hx13 hx23
      (hyi.trans hxi.symm) (hyl1.trans hyl2.symm) (hxj1.trans hxj2.symm) hyc hxb hle

/-- In any `k`-threshold representation of `nK_t = (completeEquipartiteGraph n t)ᶜ`, color
multisets `{i, j, j}` and `{i, l, l}` cannot appear simultaneously on triangles in distinct
components `p ≠ q`. -/
theorem keyLowerBound_compl_of_inj {n t k : ℕ} {r : Fin n × Fin t → ℝ} {θ : Fin k → ℝ}
    (hrep : ((completeEquipartiteGraph n t)ᶜ).IsKThresholdRep k r θ)
    {p q : Fin n} (hpq : p ≠ q) (f g : Fin 3 ↪ Fin t) {i j l : ℕ}
    (hp : triColorMultiset θ r (fun a ↦ (p, f a)) = {i, j, j})
    (hq : triColorMultiset θ r (fun a ↦ (q, g a)) = {i, l, l}) : False :=
  keyLowerBound_core (fun _ _ _ _ _ _ h1 h1' h2 h2' huv ↦
    between_ne_pairColor_compl hrep h1 h1' h2 h2' huv) hpq f g hp hq

/-- In any `k`-threshold representation of `K_{n×t} = completeEquipartiteGraph n t`, color
multisets `{i, j, j}` and `{i, l, l}` cannot appear simultaneously on triples in distinct parts
`p ≠ q`. -/
theorem keyLowerBound_completeEquipartite_of_inj {n t k : ℕ} {r : Fin n × Fin t → ℝ}
    {θ : Fin k → ℝ} (hrep : (completeEquipartiteGraph n t).IsKThresholdRep k r θ)
    {p q : Fin n} (hpq : p ≠ q) (f g : Fin 3 ↪ Fin t) {i j l : ℕ}
    (hp : triColorMultiset θ r (fun a ↦ (p, f a)) = {i, j, j})
    (hq : triColorMultiset θ r (fun a ↦ (q, g a)) = {i, l, l}) : False :=
  keyLowerBound_core (fun _ _ _ _ _ _ h1 h1' h2 h2' huv ↦
    between_ne_pairColor_completeEquipartite hrep h1 h1' h2 h2' huv) hpq f g hp hq

/-- In any `k`-threshold representation of `nK_3 = (completeEquipartiteGraph n 3)ᶜ`, edge-color
multisets `{i, j, j}` and `{i, l, l}` cannot appear simultaneously on two distinct triangles. -/
theorem keyLowerBound_compl {n k : ℕ} {r : Fin n × Fin 3 → ℝ} {θ : Fin k → ℝ}
    (hrep : ((completeEquipartiteGraph n 3)ᶜ).IsKThresholdRep k r θ)
    {p q : Fin n} (hpq : p ≠ q) {i j l : ℕ}
    (hp : triColorMultiset θ r (fun a ↦ (p, a)) = {i, j, j})
    (hq : triColorMultiset θ r (fun a ↦ (q, a)) = {i, l, l}) : False :=
  keyLowerBound_compl_of_inj hrep hpq (Function.Embedding.refl _) (Function.Embedding.refl _) hp hq

/-- In any `k`-threshold representation of `K_{n×3} = completeEquipartiteGraph n 3`, nonedge-color
multisets `{i, j, j}` and `{i, l, l}` cannot appear simultaneously on two distinct parts. -/
theorem keyLowerBound_completeEquipartite {n k : ℕ} {r : Fin n × Fin 3 → ℝ} {θ : Fin k → ℝ}
    (hrep : (completeEquipartiteGraph n 3).IsKThresholdRep k r θ)
    {p q : Fin n} (hpq : p ≠ q) {i j l : ℕ}
    (hp : triColorMultiset θ r (fun a ↦ (p, a)) = {i, j, j})
    (hq : triColorMultiset θ r (fun a ↦ (q, a)) = {i, l, l}) : False :=
  keyLowerBound_completeEquipartite_of_inj hrep hpq (Function.Embedding.refl _)
    (Function.Embedding.refl _) hp hq

end PuleoAndKeyLowerBounds

end Papers.arxiv_2212_00745
