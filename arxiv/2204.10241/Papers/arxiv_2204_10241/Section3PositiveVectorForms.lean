module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, Mariya Naumova, "On
   Nash-Solvability of Finite Two-Person Tight Vector Game Forms", arXiv:2204.10241 (v1),
   https://arxiv.org/abs/2204.10241. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10241.Section1TightGameForms
public import Mathlib.Order.WithBot

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3: Nash-Solvability of Tight $v^+$-Forms

This module formalizes Section 3 (Subsections 3.1, 3.2, and 3.3) of Vladimir Gurvich and Mariya
Naumova, *On Nash-Solvability of Finite Two-Person Tight Vector Game Forms*
(`arXiv:2204.10241v1`), under standard Lean axioms:

- **Subsection 3.1 (Main concepts)**: vector game forms of type $v^+$ (`IsVPlusForm`) taking values
  in `WithTop (Fin m → ℝ)` (where `⊤` represents `w^c = (+∞, ..., +∞)` and `(w : Fin m → ℝ)`
  represents a finite non-negative non-zero vector), weak rectangularity
  (`IsWeaklyRectangularVPlus`, requiring every finite vector `↑w` to fill a box
  `FillsBox g (↑w)`), strictly positive local cost vectors (`IsPosCostVec`), induced effective
  costs (`vPlusCost`), minimizer Nash equilibria (`IsVPlusNashEquilibrium`) and Nash-solvability
  (`IsNashSolvableVPlus`), degeneracy notions (`IsDegenerateSituation`, `IsDegenerateRow`,
  `IsDegenerateCol`, `IsDegenerateVPlus`), possibly best response (PBR) strategies (`IsBobPBR`,
  `IsAlicePBR`) and unique-vector PBRs (`IsStrictBobPBR`, `IsStrictAlicePBR`) with the cost-vector
  perturbation lemma (`IsBobPBR.exists_unique_bestResponse_costVec`,
  `IsAlicePBR.exists_unique_bestResponse_costVec`), and tightness of $v^+$-forms (`IsTightVPlus`,
  `IsStrictTightVPlus`).
- **Subsection 3.2 (Main theorem — Theorem 2)**: degenerate strategy deletion
  (`deleteDegenerateCols`, `deleteDegenerateRows`), invariance of $v^+$-form properties,
  tightness, and Nash-solvability under degenerate strategy deletion, the existence of
  non-degenerate Nash equilibria when at least one player has no degenerate strategy
  (`IsTightVPlus.exists_nondegenerate_isVPlusNashEquilibrium`), and the equivalence of tightness and
  Nash-solvability for weakly rectangular $v^+$-forms (`IsTightVPlus.isNashSolvableVPlus` and
  `isStrictTightVPlus_iff_isNashSolvableVPlus`).
- **Subsection 3.3 (Asumability conditions — Proposition 1)**: necessary sum-dominance and
  sum-equality conditions for partial response strategies to extend to PBRs
  (`not_isBobPBR_of_sum_lt`, `not_isStrictBobPBR_of_sum_eq`, and symmetric conditions for Alice).

## Main declarations

- `Papers.«arxiv-2204.10241».IsVPlusForm`, `Papers.«arxiv-2204.10241».IsWeaklyRectangularVPlus`,
  `Papers.«arxiv-2204.10241».IsPosCostVec`, `Papers.«arxiv-2204.10241».vPlusCost`,
  `Papers.«arxiv-2204.10241».IsVPlusNashEquilibrium`,
  `Papers.«arxiv-2204.10241».IsNashSolvableVPlus`
- `Papers.«arxiv-2204.10241».IsDegenerateSituation`, `Papers.«arxiv-2204.10241».IsDegenerateRow`,
  `Papers.«arxiv-2204.10241».IsDegenerateCol`, `Papers.«arxiv-2204.10241».IsDegenerateVPlus`
- `Papers.«arxiv-2204.10241».IsBobPBR`, `Papers.«arxiv-2204.10241».IsAlicePBR`,
  `Papers.«arxiv-2204.10241».IsBobPBR.exists_unique_bestResponse_costVec`,
  `Papers.«arxiv-2204.10241».IsAlicePBR.exists_unique_bestResponse_costVec`,
  `Papers.«arxiv-2204.10241».IsTightVPlus`
- `Papers.«arxiv-2204.10241».IsTightVPlus.isNashSolvableVPlus`,
  `Papers.«arxiv-2204.10241».IsTightVPlus.exists_nondegenerate_isVPlusNashEquilibrium`,
  `Papers.«arxiv-2204.10241».isStrictTightVPlus_iff_isNashSolvableVPlus`
- `Papers.«arxiv-2204.10241».not_isBobPBR_of_sum_lt`,
  `Papers.«arxiv-2204.10241».not_isStrictBobPBR_of_sum_eq`
-/

@[expose] public section

namespace Papers.arxiv_2204_10241

open Finset Function

/-! ### Subsection 3.1: $v^+$-Forms, Weak Rectangularity, Effective Costs, Degeneracy, and PBRs -/

section VPlusConcepts

variable {X Y : Type*} {m : ℕ}

/-- A mapping `g : X → Y → WithTop (Fin m → ℝ)` is a **$v^+$-form** if every finite outcome
`g x y = ↑w` is coordinatewise non-negative (`∀ i, 0 ≤ w i`) and non-zero (`∃ i, 0 < w i`), while
`⊤` represents the special infinite vector `w^c = (+∞, ..., +∞)` (Section 3.1, lines 972–982). -/
def IsVPlusForm (g : X → Y → WithTop (Fin m → ℝ)) : Prop :=
  ∀ (x : X) (y : Y) (w : Fin m → ℝ),
    g x y = ↑w → (∀ i : Fin m, 0 ≤ w i) ∧ ∃ i : Fin m, 0 < w i

theorem isVPlusForm_def (g : X → Y → WithTop (Fin m → ℝ)) :
    IsVPlusForm g = ∀ (x : X) (y : Y) (w : Fin m → ℝ),
      g x y = ↑w → (∀ i : Fin m, 0 ≤ w i) ∧ ∃ i : Fin m, 0 < w i := rfl

@[simp, grind =]
theorem isVPlusForm_iff {g : X → Y → WithTop (Fin m → ℝ)} :
    IsVPlusForm g ↔ ∀ (x : X) (y : Y) (w : Fin m → ℝ),
      g x y = ↑w → (∀ i : Fin m, 0 ≤ w i) ∧ ∃ i : Fin m, 0 < w i := Iff.rfl

/-- A $v^+$-form `g : X → Y → WithTop (Fin m → ℝ)` is **weakly rectangular** if every finite
vector `w : Fin m → ℝ` fills a box `g⁻¹(↑w) = X' ×ˢ Y'` in `X × Y` (Section 3.1, lines 986–995). -/
def IsWeaklyRectangularVPlus (g : X → Y → WithTop (Fin m → ℝ)) : Prop :=
  ∀ w : Fin m → ℝ, FillsBox g (↑w)

theorem isWeaklyRectangularVPlus_def (g : X → Y → WithTop (Fin m → ℝ)) :
    IsWeaklyRectangularVPlus g = ∀ w : Fin m → ℝ, FillsBox g (↑w) := rfl

@[simp, grind =]
theorem isWeaklyRectangularVPlus_iff {g : X → Y → WithTop (Fin m → ℝ)} :
    IsWeaklyRectangularVPlus g ↔ ∀ w : Fin m → ℝ, FillsBox g (↑w) := Iff.rfl

/-- Corner-closure of weak rectangularity: `g x₁ y₁ = ↑w` and `g x₂ y₂ = ↑w` imply
`g x₁ y₂ = ↑w` (Section 3.1, lines 988–992). -/
theorem IsWeaklyRectangularVPlus.eq_of_eq_coe {g : X → Y → WithTop (Fin m → ℝ)}
    (hwr : IsWeaklyRectangularVPlus g) {x₁ x₂ : X} {y₁ y₂ : Y} {w : Fin m → ℝ}
    (h₁ : g x₁ y₁ = ↑w) (h₂ : g x₂ y₂ = ↑w) : g x₁ y₂ = ↑w :=
  fillsBox_iff_corner.mp (hwr w) x₁ x₂ y₁ y₂ h₁ h₂

/-- A local cost vector `u : Fin m → ℝ` is **strictly positive** if `u i > 0` for all `i`
(Section 3.1, lines 1000–1006). -/
def IsPosCostVec (u : Fin m → ℝ) : Prop := ∀ i : Fin m, 0 < u i

theorem isPosCostVec_def (u : Fin m → ℝ) : IsPosCostVec u = ∀ i : Fin m, 0 < u i := rfl

@[simp, grind =]
theorem isPosCostVec_iff {u : Fin m → ℝ} : IsPosCostVec u ↔ ∀ i : Fin m, 0 < u i := Iff.rfl

/-- Effective scalar cost induced by a local cost vector `u : Fin m → ℝ`, mapping `↑w` to
`↑(∑ i, u i * w i)` and `⊤ = w^c` to `⊤ = +∞` (Section 3.1, lines 1011–1031). -/
def vPlusCost (u : Fin m → ℝ) : WithTop (Fin m → ℝ) → WithTop ℝ :=
  WithTop.map (fun w ↦ ∑ i : Fin m, u i * w i)

theorem vPlusCost_def (u : Fin m → ℝ) :
    vPlusCost u = WithTop.map (fun w ↦ ∑ i : Fin m, u i * w i) := rfl

@[simp, grind =] theorem vPlusCost_top (u : Fin m → ℝ) : vPlusCost u ⊤ = ⊤ := rfl

@[simp, grind =] theorem vPlusCost_coe (u w : Fin m → ℝ) :
    vPlusCost u ↑w = ↑(∑ i : Fin m, u i * w i) := rfl

/-- For `IsPosCostVec u` and a non-negative non-zero vector `w`, `∑ i, u i * w i > 0`
(Section 3.1, line 1019). -/
theorem vPlusCost_pos {u w : Fin m → ℝ} (hu : IsPosCostVec u)
    (hw_nonneg : ∀ i : Fin m, 0 ≤ w i) (hw_pos : ∃ i : Fin m, 0 < w i) :
    0 < ∑ i : Fin m, u i * w i := by
  obtain ⟨i₀, hi₀⟩ := hw_pos
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hu i).le (hw_nonneg i))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hu i₀) hi₀⟩

/-- A situation `(x, y) ∈ X × Y` is a minimizer **Nash equilibrium** of `(g, uA, uB)` if
`vPlusCost uA (g x y) ≤ vPlusCost uA (g x' y)` for all `x' ∈ X` and
`vPlusCost uB (g x y) ≤ vPlusCost uB (g x y')` for all `y' ∈ Y` (Section 3.1, lines 1008–1031). -/
def IsVPlusNashEquilibrium (g : X → Y → WithTop (Fin m → ℝ)) (uA uB : Fin m → ℝ)
    (x : X) (y : Y) : Prop :=
  (∀ x' : X, vPlusCost uA (g x y) ≤ vPlusCost uA (g x' y)) ∧
    ∀ y' : Y, vPlusCost uB (g x y) ≤ vPlusCost uB (g x y')

theorem isVPlusNashEquilibrium_def (g : X → Y → WithTop (Fin m → ℝ)) (uA uB : Fin m → ℝ)
    (x : X) (y : Y) :
    IsVPlusNashEquilibrium g uA uB x y =
      ((∀ x' : X, vPlusCost uA (g x y) ≤ vPlusCost uA (g x' y)) ∧
        ∀ y' : Y, vPlusCost uB (g x y) ≤ vPlusCost uB (g x y')) := rfl

@[simp, grind =]
theorem isVPlusNashEquilibrium_iff {g : X → Y → WithTop (Fin m → ℝ)} {uA uB : Fin m → ℝ}
    {x : X} {y : Y} :
    IsVPlusNashEquilibrium g uA uB x y ↔
      (∀ x' : X, vPlusCost uA (g x y) ≤ vPlusCost uA (g x' y)) ∧
        ∀ y' : Y, vPlusCost uB (g x y) ≤ vPlusCost uB (g x y') := Iff.rfl

/-- A $v^+$-form `g` is **Nash-solvable** (NS) if `(g, uA, uB)` has a pure Nash equilibrium for
every pair of strictly positive cost vectors `uA, uB` (Section 3.1, lines 1000–1031; line 1099). -/
def IsNashSolvableVPlus (g : X → Y → WithTop (Fin m → ℝ)) : Prop :=
  ∀ uA uB : Fin m → ℝ, IsPosCostVec uA → IsPosCostVec uB →
    ∃ (x : X) (y : Y), IsVPlusNashEquilibrium g uA uB x y

theorem isNashSolvableVPlus_def (g : X → Y → WithTop (Fin m → ℝ)) :
    IsNashSolvableVPlus g = ∀ uA uB : Fin m → ℝ, IsPosCostVec uA → IsPosCostVec uB →
      ∃ (x : X) (y : Y), IsVPlusNashEquilibrium g uA uB x y := rfl

@[simp, grind =]
theorem isNashSolvableVPlus_iff {g : X → Y → WithTop (Fin m → ℝ)} :
    IsNashSolvableVPlus g ↔ ∀ uA uB : Fin m → ℝ, IsPosCostVec uA → IsPosCostVec uB →
      ∃ (x : X) (y : Y), IsVPlusNashEquilibrium g uA uB x y := Iff.rfl

/-- A situation `(x, y)` is **degenerate** if `g x y = ⊤` (Section 3.1, lines 1039–1040). -/
def IsDegenerateSituation (g : X → Y → WithTop (Fin m → ℝ)) (x : X) (y : Y) : Prop := g x y = ⊤

theorem isDegenerateSituation_def (g : X → Y → WithTop (Fin m → ℝ)) (x : X) (y : Y) :
    IsDegenerateSituation g x y = (g x y = ⊤) := rfl

@[simp, grind =] theorem isDegenerateSituation_iff {g : X → Y → WithTop (Fin m → ℝ)}
    {x : X} {y : Y} : IsDegenerateSituation g x y ↔ g x y = ⊤ := Iff.rfl

/-- Strategy `x ∈ X` of Alice is **degenerate** if `g x y = ⊤` for all `y ∈ Y` (lines 1041–1043). -/
def IsDegenerateRow (g : X → Y → WithTop (Fin m → ℝ)) (x : X) : Prop := ∀ y : Y, g x y = ⊤

theorem isDegenerateRow_def (g : X → Y → WithTop (Fin m → ℝ)) (x : X) :
    IsDegenerateRow g x = ∀ y : Y, g x y = ⊤ := rfl

@[simp, grind =] theorem isDegenerateRow_iff {g : X → Y → WithTop (Fin m → ℝ)} {x : X} :
    IsDegenerateRow g x ↔ ∀ y : Y, g x y = ⊤ := Iff.rfl

/-- Strategy `y ∈ Y` of Bob is **degenerate** if `g x y = ⊤` for all `x ∈ X` (lines 1041–1043). -/
def IsDegenerateCol (g : X → Y → WithTop (Fin m → ℝ)) (y : Y) : Prop := ∀ x : X, g x y = ⊤

theorem isDegenerateCol_def (g : X → Y → WithTop (Fin m → ℝ)) (y : Y) :
    IsDegenerateCol g y = ∀ x : X, g x y = ⊤ := rfl

@[simp, grind =] theorem isDegenerateCol_iff {g : X → Y → WithTop (Fin m → ℝ)} {y : Y} :
    IsDegenerateCol g y ↔ ∀ x : X, g x y = ⊤ := Iff.rfl

/-- A $v^+$-form `g` is **degenerate** if `g x y = ⊤` for all `x, y` (lines 1046–1048). -/
def IsDegenerateVPlus (g : X → Y → WithTop (Fin m → ℝ)) : Prop := ∀ (x : X) (y : Y), g x y = ⊤

theorem isDegenerateVPlus_def (g : X → Y → WithTop (Fin m → ℝ)) :
    IsDegenerateVPlus g = ∀ (x : X) (y : Y), g x y = ⊤ := rfl

@[simp, grind =] theorem isDegenerateVPlus_iff {g : X → Y → WithTop (Fin m → ℝ)} :
    IsDegenerateVPlus g ↔ ∀ (x : X) (y : Y), g x y = ⊤ := Iff.rfl

/-- A degenerate situation `(x, y)` is a Nash equilibrium of `(g, uA, uB)` if and only if both
`x` and `y` are degenerate strategies (Section 3.1, lines 1053–1055). -/
theorem isVPlusNashEquilibrium_of_isDegenerateSituation_iff
    {g : X → Y → WithTop (Fin m → ℝ)} {uA uB : Fin m → ℝ} {x : X} {y : Y}
    (hdeg : IsDegenerateSituation g x y) :
    IsVPlusNashEquilibrium g uA uB x y ↔ IsDegenerateRow g x ∧ IsDegenerateCol g y := by
  rw [isDegenerateSituation_iff] at hdeg
  simp only [isVPlusNashEquilibrium_iff, isDegenerateRow_iff, isDegenerateCol_iff, hdeg,
    vPlusCost_top, top_le_iff, vPlusCost_def, WithTop.map_eq_top_iff]
  exact and_comm

/-- Every situation of a degenerate $v^+$-form is a degenerate Nash equilibrium
(Section 3.1, lines 1057–1058). -/
theorem IsDegenerateVPlus.isVPlusNashEquilibrium {g : X → Y → WithTop (Fin m → ℝ)}
    (hdeg : IsDegenerateVPlus g) (uA uB : Fin m → ℝ) (x : X) (y : Y) :
    IsVPlusNashEquilibrium g uA uB x y :=
  (isVPlusNashEquilibrium_of_isDegenerateSituation_iff (hdeg x y)).mpr
    ⟨fun y' ↦ hdeg x y', fun x' ↦ hdeg x' y⟩

/-- Bob's response strategy `φ : X → Y` is a **possibly best response (PBR)** if there exists a
strictly positive cost vector `uB` for which `φ x` is a best response to every `x ∈ X`
(Section 3.1, lines 1063–1067). -/
def IsBobPBR (g : X → Y → WithTop (Fin m → ℝ)) (φ : X → Y) : Prop :=
  ∃ uB : Fin m → ℝ, IsPosCostVec uB ∧
    ∀ (x : X) (y' : Y), vPlusCost uB (g x (φ x)) ≤ vPlusCost uB (g x y')

theorem isBobPBR_def (g : X → Y → WithTop (Fin m → ℝ)) (φ : X → Y) :
    IsBobPBR g φ = ∃ uB : Fin m → ℝ, IsPosCostVec uB ∧
      ∀ (x : X) (y' : Y), vPlusCost uB (g x (φ x)) ≤ vPlusCost uB (g x y') := rfl

@[simp, grind =] theorem isBobPBR_iff {g : X → Y → WithTop (Fin m → ℝ)} {φ : X → Y} :
    IsBobPBR g φ ↔ ∃ uB : Fin m → ℝ, IsPosCostVec uB ∧
      ∀ (x : X) (y' : Y), vPlusCost uB (g x (φ x)) ≤ vPlusCost uB (g x y') := Iff.rfl

/-- Alice's response strategy `ψ : Y → X` is a **possibly best response (PBR)** if there exists a
strictly positive cost vector `uA` for which `ψ y` is a best response to every `y ∈ Y`
(Section 3.1, lines 1081–1082). -/
def IsAlicePBR (g : X → Y → WithTop (Fin m → ℝ)) (ψ : Y → X) : Prop :=
  ∃ uA : Fin m → ℝ, IsPosCostVec uA ∧
    ∀ (y : Y) (x' : X), vPlusCost uA (g (ψ y) y) ≤ vPlusCost uA (g x' y)

theorem isAlicePBR_def (g : X → Y → WithTop (Fin m → ℝ)) (ψ : Y → X) :
    IsAlicePBR g ψ = ∃ uA : Fin m → ℝ, IsPosCostVec uA ∧
      ∀ (y : Y) (x' : X), vPlusCost uA (g (ψ y) y) ≤ vPlusCost uA (g x' y) := rfl

@[simp, grind =] theorem isAlicePBR_iff {g : X → Y → WithTop (Fin m → ℝ)} {ψ : Y → X} :
    IsAlicePBR g ψ ↔ ∃ uA : Fin m → ℝ, IsPosCostVec uA ∧
      ∀ (y : Y) (x' : X), vPlusCost uA (g (ψ y) y) ≤ vPlusCost uA (g x' y) := Iff.rfl

/-- Bob's response strategy `φ : X → Y` is a **unique-vector PBR** if some strictly positive `uB`
makes `g x (φ x)` the unique minimum-cost outcome in `g(x)` for all `x ∈ X`
(Section 3.1, lines 1069–1078; Section 3.3, lines 1254–1269). -/
def IsStrictBobPBR (g : X → Y → WithTop (Fin m → ℝ)) (φ : X → Y) : Prop :=
  ∃ uB : Fin m → ℝ, IsPosCostVec uB ∧
    ∀ (x : X) (y' : Y), g x y' ≠ g x (φ x) → vPlusCost uB (g x (φ x)) < vPlusCost uB (g x y')

theorem isStrictBobPBR_def (g : X → Y → WithTop (Fin m → ℝ)) (φ : X → Y) :
    IsStrictBobPBR g φ = ∃ uB : Fin m → ℝ, IsPosCostVec uB ∧
      ∀ (x : X) (y' : Y), g x y' ≠ g x (φ x) →
        vPlusCost uB (g x (φ x)) < vPlusCost uB (g x y') := rfl

@[simp, grind =] theorem isStrictBobPBR_iff {g : X → Y → WithTop (Fin m → ℝ)} {φ : X → Y} :
    IsStrictBobPBR g φ ↔ ∃ uB : Fin m → ℝ, IsPosCostVec uB ∧
      ∀ (x : X) (y' : Y), g x y' ≠ g x (φ x) →
        vPlusCost uB (g x (φ x)) < vPlusCost uB (g x y') := Iff.rfl

/-- Every unique-vector PBR of Bob is a PBR. -/
theorem IsStrictBobPBR.isBobPBR {g : X → Y → WithTop (Fin m → ℝ)} {φ : X → Y}
    (h : IsStrictBobPBR g φ) : IsBobPBR g φ := by
  obtain ⟨uB, huB, hs⟩ := h
  refine ⟨uB, huB, fun x y' ↦ ?_⟩
  by_cases heq : g x y' = g x (φ x)
  · rw [heq]
  · exact (hs x y' heq).le

/-- Alice's response strategy `ψ : Y → X` is a **unique-vector PBR** if some strictly positive `uA`
makes `g (ψ y) y` the unique minimum-cost outcome in `g(y)` for all `y ∈ Y` (lines 1069–1083). -/
def IsStrictAlicePBR (g : X → Y → WithTop (Fin m → ℝ)) (ψ : Y → X) : Prop :=
  ∃ uA : Fin m → ℝ, IsPosCostVec uA ∧
    ∀ (y : Y) (x' : X), g x' y ≠ g (ψ y) y → vPlusCost uA (g (ψ y) y) < vPlusCost uA (g x' y)

theorem isStrictAlicePBR_def (g : X → Y → WithTop (Fin m → ℝ)) (ψ : Y → X) :
    IsStrictAlicePBR g ψ = ∃ uA : Fin m → ℝ, IsPosCostVec uA ∧
      ∀ (y : Y) (x' : X), g x' y ≠ g (ψ y) y →
        vPlusCost uA (g (ψ y) y) < vPlusCost uA (g x' y) := rfl

@[simp, grind =] theorem isStrictAlicePBR_iff {g : X → Y → WithTop (Fin m → ℝ)} {ψ : Y → X} :
    IsStrictAlicePBR g ψ ↔ ∃ uA : Fin m → ℝ, IsPosCostVec uA ∧
      ∀ (y : Y) (x' : X), g x' y ≠ g (ψ y) y →
        vPlusCost uA (g (ψ y) y) < vPlusCost uA (g x' y) := Iff.rfl

/-- Every unique-vector PBR of Alice is a PBR. -/
theorem IsStrictAlicePBR.isAlicePBR {g : X → Y → WithTop (Fin m → ℝ)} {ψ : Y → X}
    (h : IsStrictAlicePBR g ψ) : IsAlicePBR g ψ := by
  obtain ⟨uA, huA, hs⟩ := h
  refine ⟨uA, huA, fun y x' ↦ ?_⟩
  by_cases heq : g x' y = g (ψ y) y
  · rw [heq]
  · exact (hs y x' heq).le

private lemma geom_sum_fin_lt {n : ℕ} {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M) :
    ∑ j : Fin n, (δ / (M + δ)) ^ (j.1 + 1) < δ / M := by
  set t : ℝ := δ / (M + δ)
  have ht_pos : 0 < t := div_pos hδ (by linarith)
  have h1t : 1 - t = M / (M + δ) := by dsimp only [t]; field_simp; ring
  have h_ind : ∀ k : ℕ, (∑ j ∈ Finset.range k, t ^ (j + 1)) * (1 - t) = t - t ^ (k + 1) := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ t ^ (j + 1)) n]
  have hmul : (∑ j ∈ Finset.range n, t ^ (j + 1)) * (1 - t) < (δ / M) * (1 - t) := by
    rw [h_ind n, h1t]
    have hpow : 0 < t ^ (n + 1) := pow_pos ht_pos (n + 1)
    have hdiv : (δ / M) * (M / (M + δ)) = t := by dsimp only [t]; field_simp
    linarith
  have h1t_pos : 0 < 1 - t := by
    rw [h1t]
    have hMδ : 0 < M + δ := by linarith
    exact div_pos hM hMδ
  exact lt_of_mul_lt_mul_right hmul h1t_pos.le

private lemma poly_eval_ne_zero {n : ℕ} {d : Fin n → ℝ} {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    (hd_ne : ∃ i : Fin n, d i ≠ 0) (hd_bound : ∀ i : Fin n, d i ≠ 0 → δ ≤ |d i| ∧ |d i| ≤ M) :
    ∑ i : Fin n, (δ / (M + δ)) ^ (i.1 + 1) * d i ≠ 0 := by
  induction n with
  | zero => obtain ⟨i, _⟩ := hd_ne; exact Fin.elim0 i
  | succ n ih =>
    set t : ℝ := δ / (M + δ)
    have ht_pos : 0 < t := div_pos hδ (by linarith)
    rw [Fin.sum_univ_succ]
    have hfactor : t ^ ((0 : Fin (n + 1)).1 + 1) * d 0 +
        ∑ j : Fin n, t ^ (j.succ.1 + 1) * d j.succ =
        t * (d 0 + ∑ j : Fin n, t ^ (j.1 + 1) * d j.succ) := by
      rw [mul_add, Finset.mul_sum]; simp only [Fin.val_zero, Nat.zero_add, pow_one, Fin.val_succ]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_succ']; ring
    rw [hfactor]; refine mul_ne_zero (ne_of_gt ht_pos) ?_
    by_cases hd0 : d 0 = 0
    · rw [hd0, zero_add]
      refine ih ?_ (fun j hj ↦ hd_bound j.succ hj)
      obtain ⟨i, hi⟩ := hd_ne
      exact Fin.cases (fun h0 ↦ (h0 hd0).elim) (fun j hj ↦ ⟨j, hj⟩) i hi
    · have htail_abs : |∑ j : Fin n, t ^ (j.1 + 1) * d j.succ| < δ := by
        calc |∑ j : Fin n, t ^ (j.1 + 1) * d j.succ|
            ≤ ∑ j : Fin n, |t ^ (j.1 + 1) * d j.succ| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin n, t ^ (j.1 + 1) * M := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, abs_of_pos (pow_pos ht_pos _)]
              by_cases hdj : d j.succ = 0
              · simp [hdj, mul_nonneg (pow_nonneg ht_pos.le _) hM.le]
              · exact mul_le_mul_of_nonneg_left (hd_bound j.succ hdj).2 (pow_nonneg ht_pos.le _)
          _ = (∑ j : Fin n, t ^ (j.1 + 1)) * M := (Finset.sum_mul _ _ _).symm
          _ < (δ / M) * M := mul_lt_mul_of_pos_right (geom_sum_fin_lt hδ hM) hM
          _ = δ := div_mul_cancel₀ δ (ne_of_gt hM)
      have hd0_ge : δ ≤ |d 0| := (hd_bound 0 hd0).1
      intro hzero
      have habs_eq : |d 0| = |∑ j : Fin n, t ^ (j.1 + 1) * d j.succ| := by
        rw [eq_neg_of_add_eq_zero_left hzero, abs_neg]
      linarith

/-- Given a positive cost vector `uB` and a best-response map `φ : X → Y` for `uB`, there exist
a perturbed positive cost vector `u'B` and a tie-broken best-response map `φ' : X → Y` preserving
all `uB`-costs while making `g x (φ' x)` the unique `u'B`-minimum outcome (lines 1069–1078). -/
theorem exists_unique_bestResponse_of_costVec [Finite X] [Finite Y]
    {g : X → Y → WithTop (Fin m → ℝ)} {uB : Fin m → ℝ} (huB : IsPosCostVec uB)
    {φ : X → Y} (hbr : ∀ (x : X) (y' : Y), vPlusCost uB (g x (φ x)) ≤ vPlusCost uB (g x y')) :
    ∃ (u'B : Fin m → ℝ) (φ' : X → Y),
      IsPosCostVec u'B ∧
      (∀ x : X, vPlusCost uB (g x (φ' x)) = vPlusCost uB (g x (φ x))) ∧
      (∀ x : X, vPlusCost u'B (g x (φ' x)) ≤ vPlusCost u'B (g x (φ x))) ∧
      ∀ (x : X) (y' : Y), g x y' ≠ g x (φ' x) →
        vPlusCost u'B (g x (φ' x)) < vPlusCost u'B (g x y') := by
  classical
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y
  let diffs : Finset ℝ :=
    ((Finset.univ ×ˢ Finset.univ) ×ˢ (Finset.univ ×ˢ Finset.univ) ×ˢ Finset.univ).biUnion
      fun p : (X × Y) × (X × Y) × Fin m ↦
        match g p.1.1 p.1.2, g p.2.1.1 p.2.1.2 with
        | (w : Fin m → ℝ), (w' : Fin m → ℝ) =>
          if w p.2.2 = w' p.2.2 then ∅ else {|w' p.2.2 - w p.2.2|}
        | _, _ => ∅
  have hdiffs_pos : ∀ r ∈ diffs, 0 < r := by
    intro r hr; rcases Finset.mem_biUnion.mp hr with ⟨⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, i⟩, _, hr'⟩
    cases hg₁ : g x₁ y₁ <;> cases hg₂ : g x₂ y₂ <;> simp only [hg₁, hg₂] at hr'
    · exact (Finset.notMem_empty r hr').elim
    · exact (Finset.notMem_empty r hr').elim
    · exact (Finset.notMem_empty r hr').elim
    · split_ifs at hr' with heq
      · exact (Finset.notMem_empty r hr').elim
      · rw [Finset.mem_singleton] at hr'; subst hr'
        exact abs_pos.mpr (sub_ne_zero.mpr (Ne.symm heq))
  let δ : ℝ := if h : diffs.Nonempty then diffs.min' h else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with h
    · exact hdiffs_pos _ (Finset.min'_mem diffs h)
    · exact zero_lt_one
  let M : ℝ := max 1 (if h : diffs.Nonempty then diffs.max' h else 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdiff_bounds : ∀ (x₁ x₂ : X) (y₁ y₂ : Y) (w w' : Fin m → ℝ) (i : Fin m),
      g x₁ y₁ = ↑w → g x₂ y₂ = ↑w' → w' i - w i ≠ 0 → δ ≤ |w' i - w i| ∧ |w' i - w i| ≤ M := by
    intro x₁ x₂ y₁ y₂ w w' i hg₁ hg₂ hne
    have hmem : |w' i - w i| ∈ diffs := by
      refine Finset.mem_biUnion.mpr ⟨((x₁, y₁), (x₂, y₂), i), Finset.mem_univ _, ?_⟩
      have hne' : w i ≠ w' i := Ne.symm (sub_ne_zero.mp hne); rw [hg₁, hg₂]; simp [hne']
    have hne_diffs : diffs.Nonempty := ⟨_, hmem⟩
    refine ⟨?_, le_trans ?_ (le_max_right 1 _)⟩
    · dsimp only [δ]; split_ifs; exact Finset.min'_le diffs _ hmem
    · split_ifs; exact Finset.le_max' diffs _ hmem
  let gaps : Finset ℝ :=
    (Finset.univ ×ˢ Finset.univ).biUnion fun p : X × Y ↦
      match g p.1 (φ p.1), g p.1 p.2 with
      | (w : Fin m → ℝ), (w' : Fin m → ℝ) =>
        if ∑ i, uB i * w i < ∑ i, uB i * w' i then {(∑ i, uB i * w' i) - ∑ i, uB i * w i} else ∅
      | _, _ => ∅
  have hgaps_pos : ∀ r ∈ gaps, 0 < r := by
    intro r hr; rcases Finset.mem_biUnion.mp hr with ⟨⟨x, y'⟩, _, hr'⟩
    cases hg₁ : g x (φ x) <;> cases hg₂ : g x y' <;> simp only [hg₁, hg₂] at hr'
    · exact (Finset.notMem_empty r hr').elim
    · exact (Finset.notMem_empty r hr').elim
    · exact (Finset.notMem_empty r hr').elim
    · split_ifs at hr' with hlt
      · rw [Finset.mem_singleton] at hr'; subst hr'; linarith
      · exact (Finset.notMem_empty r hr').elim
  let Δ : ℝ := if h : gaps.Nonempty then gaps.min' h else 1
  have hΔ_pos : 0 < Δ := by
    dsimp only [Δ]; split_ifs with h
    · exact hgaps_pos _ (Finset.min'_mem gaps h)
    · exact zero_lt_one
  let t : ℝ := δ / (M + δ); have ht_pos : 0 < t := div_pos hδ_pos (by linarith)
  let ε : ℝ := Δ / ((m : ℝ) * M + 1); have hε_pos : 0 < ε := div_pos hΔ_pos (by positivity)
  let u'B : Fin m → ℝ := fun i ↦ uB i + ε * t ^ (i.1 + 1)
  have hu'B : IsPosCostVec u'B := fun i ↦ by dsimp only [u'B]; have := huB i; positivity
  let bestSet (x : X) : Finset Y :=
    Finset.univ.filter fun y' : Y ↦ vPlusCost uB (g x y') = vPlusCost uB (g x (φ x))
  let costVal (u : Fin m → ℝ) (o : WithTop (Fin m → ℝ)) : ℝ :=
    match o with | ⊤ => 0 | (w : Fin m → ℝ) => ∑ i, u i * w i
  have hφ'_ex : ∀ x : X, ∃ y₀ ∈ bestSet x, ∀ y' ∈ bestSet x,
      costVal u'B (g x y₀) ≤ costVal u'B (g x y') := fun x ↦
    Finset.exists_min_image (bestSet x) (fun y' ↦ costVal u'B (g x y'))
      ⟨φ x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  choose φ' hφ'_mem hφ'_min using hφ'_ex
  refine ⟨u'B, φ', hu'B, fun x ↦ (Finset.mem_filter.mp (hφ'_mem x)).2, fun x ↦ ?_,
    fun x y' hne ↦ ?_⟩
  · have hcost_eq := (Finset.mem_filter.mp (hφ'_mem x)).2
    cases hg : g x (φ' x) with
    | top =>
      rw [hg, vPlusCost_top] at hcost_eq
      have hφ_top : g x (φ x) = ⊤ := by
        simpa [vPlusCost_def, WithTop.map_eq_top_iff] using hcost_eq.symm
      rw [hφ_top]
    | coe w' =>
      cases hg₀ : g x (φ x) with
      | top => rw [hg, hg₀, vPlusCost_coe, vPlusCost_top] at hcost_eq
               exact absurd hcost_eq WithTop.coe_ne_top
      | coe w₀ =>
        have hle := hφ'_min x (φ x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        simp only [costVal, hg, hg₀, vPlusCost_coe, WithTop.coe_le_coe] at hle ⊢; exact hle
  · have hcost_eq := (Finset.mem_filter.mp (hφ'_mem x)).2
    cases hg' : g x (φ' x) with
    | top =>
      rw [hg', vPlusCost_top] at hcost_eq
      have hφ_top : g x (φ x) = ⊤ := by
        simpa [vPlusCost_def, WithTop.map_eq_top_iff] using hcost_eq.symm
      cases hgy : g x y' with
      | top => exact absurd (hgy.trans hg'.symm) hne
      | coe w' =>
        have hle := hbr x y'
        rw [hφ_top, hgy, vPlusCost_top, vPlusCost_coe, top_le_iff] at hle
        exact absurd hle WithTop.coe_ne_top
    | coe w =>
      cases hgy : g x y' with
      | top => simp only [vPlusCost_coe, vPlusCost_top, WithTop.coe_lt_top]
      | coe w' =>
        have hw_ne : w' ≠ w := fun h ↦ hne (by rw [hgy, hg', h])
        simp only [vPlusCost_coe, WithTop.coe_lt_coe]
        have huB_le : ∑ i, uB i * w i ≤ ∑ i, uB i * w' i := by
          have hle := hbr x y'
          rw [← hcost_eq, hg', hgy, vPlusCost_coe, vPlusCost_coe, WithTop.coe_le_coe] at hle
          exact hle
        rcases lt_or_eq_of_le huB_le with hlt | heq_uB
        · cases hgφ : g x (φ x) with
          | top => rw [hgφ, hg', vPlusCost_top, vPlusCost_coe] at hcost_eq
                   exact (WithTop.coe_ne_top hcost_eq).elim
          | coe wφ =>
            have hwφ_eq : ∑ i, uB i * w i = ∑ i, uB i * wφ i :=
              WithTop.coe_injective (by rwa [hg', hgφ, vPlusCost_coe, vPlusCost_coe] at hcost_eq)
            have hgap_mem : (∑ i, uB i * w' i) - ∑ i, uB i * wφ i ∈ gaps := by
              refine Finset.mem_biUnion.mpr ⟨(x, y'), Finset.mem_univ _, ?_⟩
              have hlt' : ∑ i, uB i * wφ i < ∑ i, uB i * w' i := by linarith
              rw [hgφ, hgy]; simp [hlt']
            have hne_gaps : gaps.Nonempty := ⟨_, hgap_mem⟩
            have hΔ_le : Δ ≤ (∑ i, uB i * w' i) - ∑ i, uB i * w i := by
              rw [hwφ_eq]; dsimp only [Δ]; split_ifs; exact Finset.min'_le gaps _ hgap_mem
            have hrewrite : (∑ i, u'B i * w i - ∑ i, uB i * w i) -
                (∑ i, u'B i * w' i - ∑ i, uB i * w' i) =
                ε * ∑ i : Fin m, t ^ (i.1 + 1) * (w i - w' i) := by
              simp only [u'B, add_mul, Finset.sum_add_distrib, Finset.mul_sum]; ring_nf
              simp only [← Finset.sum_sub_distrib]
            have hsum_le : |∑ i : Fin m, t ^ (i.1 + 1) * (w i - w' i)| ≤ (m : ℝ) * M := by
              calc |∑ i : Fin m, t ^ (i.1 + 1) * (w i - w' i)|
                  ≤ ∑ i : Fin m, |t ^ (i.1 + 1) * (w i - w' i)| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _i : Fin m, M := Finset.sum_le_sum fun i _ ↦ by
                    rw [abs_mul, abs_of_pos (pow_pos ht_pos _)]
                    have hpow_le : t ^ (i.1 + 1) ≤ 1 :=
                      pow_le_one₀ ht_pos.le ((div_le_one (by linarith)).mpr (by linarith))
                    by_cases hwi : w i - w' i = 0
                    · simp [hwi, hM_pos.le]
                    · have hb := (hdiff_bounds x x y' (φ' x) w' w i hgy hg' hwi).2
                      nlinarith [abs_nonneg (w i - w' i)]
                _ = (m : ℝ) * M := by simp
            have hε_lt : ε * ((m : ℝ) * M) < Δ := by
              dsimp only [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith
            have hpert_bound :
                |(∑ i, u'B i * w i - ∑ i, uB i * w i) - (∑ i, u'B i * w' i - ∑ i, uB i * w' i)| <
                  Δ := by
              rw [hrewrite, abs_mul, abs_of_pos hε_pos]
              exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum_le hε_pos.le) hε_lt
            have habs_lt := abs_lt.mp hpert_bound
            linarith
        · have hy'_best : y' ∈ bestSet x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [← hcost_eq, hg', hgy, vPlusCost_coe, vPlusCost_coe, ← heq_uB]⟩
          have hmin_le : ∑ i, u'B i * w i ≤ ∑ i, u'B i * w' i := by
            have h := hφ'_min x y' hy'_best; simp only [costVal, hg', hgy] at h; exact h
          have hd_ne : ∃ i : Fin m, w' i - w i ≠ 0 := by
            by_contra! hall; exact hw_ne (funext fun i ↦ sub_eq_zero.mp (hall i))
          have hpoly_ne := poly_eval_ne_zero hδ_pos hM_pos hd_ne fun i hne_i ↦
            hdiff_bounds x x (φ' x) y' w w' i hg' hgy hne_i
          have hdiff_eq : ∑ i, u'B i * w' i - ∑ i, u'B i * w i =
              ε * ∑ i : Fin m, t ^ (i.1 + 1) * (w' i - w i) := by
            simp only [u'B, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
            have h1 : ∑ i : Fin m, uB i * w' i = ∑ i : Fin m, uB i * w i := heq_uB.symm
            have h2 : ∑ i : Fin m, ε * t ^ (i.1 + 1) * w' i -
                ∑ i : Fin m, ε * t ^ (i.1 + 1) * w i =
                ∑ i : Fin m, ε * (t ^ (i.1 + 1) * (w' i - w i)) := by
              rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
            linarith
          have hnonneg : 0 ≤ ∑ i : Fin m, t ^ (i.1 + 1) * (w' i - w i) := by
            by_contra! hneg
            have : ∑ i, u'B i * w' i - ∑ i, u'B i * w i < 0 := by
              rw [hdiff_eq]; exact mul_neg_of_pos_of_neg hε_pos hneg
            linarith
          have hlt_diff : 0 < ∑ i, u'B i * w' i - ∑ i, u'B i * w i := by
            rw [hdiff_eq]; exact mul_pos hε_pos (lt_of_le_of_ne hnonneg (Ne.symm hpoly_ne))
          linarith

/-- **Perturbation Lemma for Bob's PBRs** (Section 3.1, lines 1069–1078): on finite strategy sets,
for any PBR `φ : X → Y` of Bob, a sufficiently small perturbation of the cost vector together with
tie-breaking among best responses yields a strictly positive cost vector `u'B` and a refined
strategy `φ' : X → Y` such that `g x (φ' x)` is the unique minimum-cost outcome in `g(x)` under
`u'B`. -/
theorem IsBobPBR.exists_unique_bestResponse_costVec [Finite X] [Finite Y]
    {g : X → Y → WithTop (Fin m → ℝ)} {φ : X → Y} (hφ : IsBobPBR g φ) :
    ∃ (u'B : Fin m → ℝ) (φ' : X → Y),
      IsPosCostVec u'B ∧
      (∀ x : X, vPlusCost u'B (g x (φ' x)) ≤ vPlusCost u'B (g x (φ x))) ∧
      ∀ (x : X) (y' : Y), g x y' ≠ g x (φ' x) →
        vPlusCost u'B (g x (φ' x)) < vPlusCost u'B (g x y') := by
  obtain ⟨uB, huB, hbr⟩ := hφ
  obtain ⟨u'B, φ', hu'B, _, hle, hstrict⟩ := exists_unique_bestResponse_of_costVec huB hbr
  exact ⟨u'B, φ', hu'B, hle, hstrict⟩

/-- **Perturbation Lemma for Alice's PBRs** (Section 3.1, lines 1069–1083): symmetric counterpart
of `IsBobPBR.exists_unique_bestResponse_costVec` obtained by swapping Alice and Bob. -/
theorem IsAlicePBR.exists_unique_bestResponse_costVec [Finite X] [Finite Y]
    {g : X → Y → WithTop (Fin m → ℝ)} {ψ : Y → X} (hψ : IsAlicePBR g ψ) :
    ∃ (u'A : Fin m → ℝ) (ψ' : Y → X),
      IsPosCostVec u'A ∧
      (∀ y : Y, vPlusCost u'A (g (ψ' y) y) ≤ vPlusCost u'A (g (ψ y) y)) ∧
      ∀ (y : Y) (x' : X), g x' y ≠ g (ψ' y) y →
        vPlusCost u'A (g (ψ' y) y) < vPlusCost u'A (g x' y) :=
  IsBobPBR.exists_unique_bestResponse_costVec (g := fun y x ↦ g x y) hψ

/-- A $v^+$-form `g` is **tight** if `g(gr(φ)) ∩ g(gr(ψ)) ≠ ∅` for every pair of PBR strategies
`φ : X → Y` of Bob and `ψ : Y → X` of Alice (Section 3.1, lines 1086–1093). -/
def IsTightVPlus (g : X → Y → WithTop (Fin m → ℝ)) : Prop :=
  ∀ (φ : X → Y) (ψ : Y → X), IsBobPBR g φ → IsAlicePBR g ψ →
    (bobGraphImg g φ ∩ aliceGraphImg g ψ).Nonempty

theorem isTightVPlus_def (g : X → Y → WithTop (Fin m → ℝ)) :
    IsTightVPlus g = ∀ (φ : X → Y) (ψ : Y → X), IsBobPBR g φ → IsAlicePBR g ψ →
      (bobGraphImg g φ ∩ aliceGraphImg g ψ).Nonempty := rfl

@[simp, grind =] theorem isTightVPlus_iff {g : X → Y → WithTop (Fin m → ℝ)} :
    IsTightVPlus g ↔ ∀ (φ : X → Y) (ψ : Y → X), IsBobPBR g φ → IsAlicePBR g ψ →
      (bobGraphImg g φ ∩ aliceGraphImg g ψ).Nonempty := Iff.rfl

/-- Tightness of `g` restricted to unique-vector PBRs (`IsStrictBobPBR` and `IsStrictAlicePBR`),
corresponding to the WLOG unique best-response vector convention (lines 1069–1093, 1187–1198). -/
def IsStrictTightVPlus (g : X → Y → WithTop (Fin m → ℝ)) : Prop :=
  ∀ (φ : X → Y) (ψ : Y → X), IsStrictBobPBR g φ → IsStrictAlicePBR g ψ →
    (bobGraphImg g φ ∩ aliceGraphImg g ψ).Nonempty

theorem isStrictTightVPlus_def (g : X → Y → WithTop (Fin m → ℝ)) :
    IsStrictTightVPlus g = ∀ (φ : X → Y) (ψ : Y → X), IsStrictBobPBR g φ → IsStrictAlicePBR g ψ →
      (bobGraphImg g φ ∩ aliceGraphImg g ψ).Nonempty := rfl

@[simp, grind =] theorem isStrictTightVPlus_iff {g : X → Y → WithTop (Fin m → ℝ)} :
    IsStrictTightVPlus g ↔ ∀ (φ : X → Y) (ψ : Y → X), IsStrictBobPBR g φ → IsStrictAlicePBR g ψ →
      (bobGraphImg g φ ∩ aliceGraphImg g ψ).Nonempty := Iff.rfl

/-- Every tight $v^+$-form satisfies `IsStrictTightVPlus`. -/
theorem IsTightVPlus.isStrictTightVPlus {g : X → Y → WithTop (Fin m → ℝ)}
    (htight : IsTightVPlus g) : IsStrictTightVPlus g := fun _ _ hφ hψ ↦
  htight _ _ hφ.isBobPBR hψ.isAlicePBR

end VPlusConcepts

/-! ### Subsection 3.2: Degenerate Strategy Deletion and Theorem 2 -/

section MainTheoremVPlus

variable {X Y : Type*} {m : ℕ}

/-- Restriction of `g` obtained by deleting all degenerate strategies of Bob (lines 1202–1206). -/
def deleteDegenerateCols (g : X → Y → WithTop (Fin m → ℝ)) :
    X → {y : Y // ¬ IsDegenerateCol g y} → WithTop (Fin m → ℝ) := fun x y ↦ g x y.1

theorem deleteDegenerateCols_def (g : X → Y → WithTop (Fin m → ℝ)) :
    deleteDegenerateCols g = fun x (y : {y : Y // ¬ IsDegenerateCol g y}) ↦ g x y.1 := rfl

@[simp, grind =] theorem deleteDegenerateCols_apply (g : X → Y → WithTop (Fin m → ℝ))
    (x : X) (y : {y : Y // ¬ IsDegenerateCol g y}) : deleteDegenerateCols g x y = g x y.1 := rfl

/-- Restriction of `g` obtained by deleting all degenerate strategies of Alice (lines 1202–1206). -/
def deleteDegenerateRows (g : X → Y → WithTop (Fin m → ℝ)) :
    {x : X // ¬ IsDegenerateRow g x} → Y → WithTop (Fin m → ℝ) := fun x y ↦ g x.1 y

theorem deleteDegenerateRows_def (g : X → Y → WithTop (Fin m → ℝ)) :
    deleteDegenerateRows g = fun (x : {x : X // ¬ IsDegenerateRow g x}) y ↦ g x.1 y := rfl

@[simp, grind =] theorem deleteDegenerateRows_apply (g : X → Y → WithTop (Fin m → ℝ))
    (x : {x : X // ¬ IsDegenerateRow g x}) (y : Y) : deleteDegenerateRows g x y = g x.1 y := rfl

/-- When `X` is nonempty and Alice has no degenerate strategy, Bob has a non-degenerate
strategy (Section 3.2, lines 1202–1206). -/
theorem nonempty_nondegenerateCol_of_forall_not_isDegenerateRow [Nonempty X]
    {g : X → Y → WithTop (Fin m → ℝ)} (hA : ∀ x : X, ¬ IsDegenerateRow g x) :
    Nonempty {y : Y // ¬ IsDegenerateCol g y} := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀, hy₀⟩ := not_forall.mp (hA x₀)
  exact ⟨⟨y₀, fun hcol ↦ hy₀ (hcol x₀)⟩⟩

/-- When `Y` is nonempty and Bob has no degenerate strategy, Alice has a non-degenerate
strategy (Section 3.2, lines 1202–1206). -/
theorem nonempty_nondegenerateRow_of_forall_not_isDegenerateCol [Nonempty Y]
    {g : X → Y → WithTop (Fin m → ℝ)} (hB : ∀ y : Y, ¬ IsDegenerateCol g y) :
    Nonempty {x : X // ¬ IsDegenerateRow g x} :=
  nonempty_nondegenerateCol_of_forall_not_isDegenerateRow (g := fun y x ↦ g x y) hB

/-- Deleting degenerate columns preserves `IsVPlusForm`. -/
theorem IsVPlusForm.deleteDegenerateCols {g : X → Y → WithTop (Fin m → ℝ)} (hg : IsVPlusForm g) :
    IsVPlusForm (deleteDegenerateCols g) := fun x y w hw ↦ hg x y.1 w hw

/-- Deleting degenerate rows preserves `IsVPlusForm`. -/
theorem IsVPlusForm.deleteDegenerateRows {g : X → Y → WithTop (Fin m → ℝ)} (hg : IsVPlusForm g) :
    IsVPlusForm (deleteDegenerateRows g) := fun x y w hw ↦ hg x.1 y w hw

/-- Deleting degenerate columns preserves weak rectangularity. -/
theorem IsWeaklyRectangularVPlus.deleteDegenerateCols {g : X → Y → WithTop (Fin m → ℝ)}
    (hwr : IsWeaklyRectangularVPlus g) : IsWeaklyRectangularVPlus (deleteDegenerateCols g) :=
  fun _ ↦ fillsBox_iff_corner.mpr fun _ _ _ _ h₁ h₂ ↦ hwr.eq_of_eq_coe h₁ h₂

/-- Deleting degenerate rows preserves weak rectangularity. -/
theorem IsWeaklyRectangularVPlus.deleteDegenerateRows {g : X → Y → WithTop (Fin m → ℝ)}
    (hwr : IsWeaklyRectangularVPlus g) : IsWeaklyRectangularVPlus (deleteDegenerateRows g) :=
  fun _ ↦ fillsBox_iff_corner.mpr fun _ _ _ _ h₁ h₂ ↦ hwr.eq_of_eq_coe h₁ h₂

private lemma not_isDegenerateCol_of_bestResponse {g : X → Y → WithTop (Fin m → ℝ)}
    (hA : ∀ x : X, ¬ IsDegenerateRow g x) {uB : Fin m → ℝ} {x : X} {y : Y}
    (hbr : ∀ y' : Y, vPlusCost uB (g x y) ≤ vPlusCost uB (g x y')) : ¬ IsDegenerateCol g y := by
  intro hcol
  obtain ⟨y₁, hy₁⟩ := not_forall.mp (hA x)
  have hle := hbr y₁
  rw [hcol x, vPlusCost_top, top_le_iff] at hle
  cases hgy₁ : g x y₁ with
  | top => exact hy₁ hgy₁
  | coe w₁ => rw [hgy₁, vPlusCost_coe] at hle; exact WithTop.coe_ne_top hle

private lemma isStrictTightVPlus_deleteDegenerateCols_of [Nonempty X]
    {g : X → Y → WithTop (Fin m → ℝ)} (hA : ∀ x : X, ¬ IsDegenerateRow g x)
    (htight : IsStrictTightVPlus g) : IsStrictTightVPlus (deleteDegenerateCols g) := by
  intro φ' ψ' ⟨u'B, hu'B, hφ'⟩ ⟨u'A, hu'A, hψ'⟩
  classical
  obtain ⟨x_def⟩ := ‹Nonempty X›
  let φ : X → Y := fun x ↦ (φ' x).1
  let ψ : Y → X := fun y ↦ if hy : IsDegenerateCol g y then x_def else ψ' ⟨y, hy⟩
  have hφ_strict : IsStrictBobPBR g φ := ⟨u'B, hu'B, fun x y' hne ↦ by
    by_cases hy' : IsDegenerateCol g y'
    · rw [hy' x, vPlusCost_top]
      cases hgx : g x (φ x) with
      | top => exact absurd ((hy' x).trans hgx.symm) hne
      | coe w => simp only [vPlusCost_coe, WithTop.coe_lt_top]
    · exact hφ' x ⟨y', hy'⟩ hne⟩
  have hψ_strict : IsStrictAlicePBR g ψ := ⟨u'A, hu'A, fun y x' hne ↦ by
    dsimp only [ψ] at hne ⊢; split_ifs at hne ⊢ with hy
    · exact absurd ((hy x').trans (hy x_def).symm) hne
    · exact hψ' ⟨y, hy⟩ x' hne⟩
  obtain ⟨o, ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := htight φ ψ hφ_strict hψ_strict
  change g x₀ (φ x₀) = o at hx₀; change g (ψ y₀) y₀ = o at hy₀
  have ho_ne_top : o ≠ ⊤ := by
    rw [← hx₀]; intro htop
    obtain ⟨y₂, hy₂⟩ := not_forall.mp (hA x₀)
    have hne₂ : deleteDegenerateCols g x₀ ⟨y₂, fun hcol ↦ hy₂ (hcol x₀)⟩ ≠
        deleteDegenerateCols g x₀ (φ' x₀) := by
      change g x₀ y₂ ≠ g x₀ (φ x₀); rw [htop]; exact hy₂
    have hlt := hφ' x₀ ⟨y₂, fun hcol ↦ hy₂ (hcol x₀)⟩ hne₂
    change vPlusCost u'B (g x₀ (φ x₀)) < vPlusCost u'B (g x₀ y₂) at hlt
    rw [htop, vPlusCost_top] at hlt; exact not_lt_of_ge le_top hlt
  have hy₀_nd : ¬ IsDegenerateCol g y₀ := fun hcol ↦ ho_ne_top (hy₀ ▸ hcol (ψ y₀))
  have hψ_eq : ψ y₀ = ψ' ⟨y₀, hy₀_nd⟩ := by dsimp only [ψ]; split_ifs; rfl
  refine ⟨o, ⟨x₀, hx₀⟩, ⟨⟨y₀, hy₀_nd⟩, ?_⟩⟩
  dsimp only
  rw [deleteDegenerateCols_apply, ← hψ_eq]
  exact hy₀

/-- When Alice has no degenerate strategy, deleting Bob's degenerate strategies preserves and
reflects tightness (Section 3.2, lines 1202–1206). -/
theorem isTightVPlus_deleteDegenerateCols_iff [Nonempty X]
    {g : X → Y → WithTop (Fin m → ℝ)} (hA : ∀ x : X, ¬ IsDegenerateRow g x) :
    IsTightVPlus (deleteDegenerateCols g) ↔ IsTightVPlus g := by
  constructor
  · intro htight' φ ψ ⟨uB, huB, hφ⟩ ⟨uA, huA, hψ⟩
    let φ' : X → {y : Y // ¬ IsDegenerateCol g y} :=
      fun x ↦ ⟨φ x, not_isDegenerateCol_of_bestResponse hA (hφ x)⟩
    obtain ⟨o, ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ :=
      htight' φ' (fun y ↦ ψ y.1) ⟨uB, huB, fun x y' ↦ hφ x y'.1⟩ ⟨uA, huA, fun y x' ↦ hψ y.1 x'⟩
    exact ⟨o, ⟨x₀, hx₀⟩, ⟨y₀.1, hy₀⟩⟩
  · intro htight φ' ψ' ⟨uB, huB, hφ'⟩ ⟨uA, huA, hψ'⟩
    classical
    obtain ⟨x_def⟩ := ‹Nonempty X›
    let φ : X → Y := fun x ↦ (φ' x).1
    let ψ : Y → X := fun y ↦ if hy : IsDegenerateCol g y then x_def else ψ' ⟨y, hy⟩
    have hφ_pbr : IsBobPBR g φ := ⟨uB, huB, fun x y' ↦ by
      by_cases hy' : IsDegenerateCol g y'
      · rw [hy' x, vPlusCost_top]; exact le_top
      · exact hφ' x ⟨y', hy'⟩⟩
    have hψ_pbr : IsAlicePBR g ψ := ⟨uA, huA, fun y x' ↦ by
      dsimp only [ψ]; split_ifs with hy
      · rw [hy x_def, hy x', vPlusCost_top]
      · exact hψ' ⟨y, hy⟩ x'⟩
    obtain ⟨o, ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := htight φ ψ hφ_pbr hψ_pbr
    change g x₀ (φ x₀) = o at hx₀; change g (ψ y₀) y₀ = o at hy₀
    have ho_ne_top : o ≠ ⊤ := by
      rw [← hx₀]; intro htop
      obtain ⟨y₂, hy₂⟩ := not_forall.mp (hA x₀)
      have hle₂ := hφ' x₀ ⟨y₂, fun hcol ↦ hy₂ (hcol x₀)⟩
      change vPlusCost uB (g x₀ (φ x₀)) ≤ vPlusCost uB (g x₀ y₂) at hle₂
      rw [htop, vPlusCost_top, top_le_iff] at hle₂
      cases hgy₂ : g x₀ y₂ with
      | top => exact hy₂ hgy₂
      | coe w₂ => rw [hgy₂, vPlusCost_coe] at hle₂; exact WithTop.coe_ne_top hle₂
    have hy₀_nd : ¬ IsDegenerateCol g y₀ := fun hcol ↦ ho_ne_top (hy₀ ▸ hcol (ψ y₀))
    have hψ_eq : ψ y₀ = ψ' ⟨y₀, hy₀_nd⟩ := by dsimp only [ψ]; split_ifs; rfl
    refine ⟨o, ⟨x₀, hx₀⟩, ⟨⟨y₀, hy₀_nd⟩, ?_⟩⟩
    dsimp only
    rw [deleteDegenerateCols_apply, ← hψ_eq]
    exact hy₀

/-- When Alice has no degenerate strategy, deleting Bob's degenerate strategies preserves and
reflects Nash-solvability (Section 3.2, lines 1202–1206). -/
theorem isNashSolvableVPlus_deleteDegenerateCols_iff
    {g : X → Y → WithTop (Fin m → ℝ)} (hA : ∀ x : X, ¬ IsDegenerateRow g x) :
    IsNashSolvableVPlus (deleteDegenerateCols g) ↔ IsNashSolvableVPlus g := by
  constructor
  · intro hns' uA uB huA huB
    obtain ⟨x, y, hA_ne, hB_ne⟩ := hns' uA uB huA huB
    refine ⟨x, y.1, hA_ne, fun y' ↦ ?_⟩
    by_cases hy' : IsDegenerateCol g y'
    · rw [hy' x, vPlusCost_top]; exact le_top
    · exact hB_ne ⟨y', hy'⟩
  · intro hns uA uB huA huB
    obtain ⟨x, y, hA_ne, hB_ne⟩ := hns uA uB huA huB
    exact ⟨x, ⟨y, not_isDegenerateCol_of_bestResponse hA hB_ne⟩, hA_ne, fun y' ↦ hB_ne y'.1⟩

/-- When Bob has no degenerate strategy, deleting Alice's degenerate strategies preserves and
reflects tightness (Section 3.2, lines 1202–1206). -/
theorem isTightVPlus_deleteDegenerateRows_iff [Nonempty Y]
    {g : X → Y → WithTop (Fin m → ℝ)} (hB : ∀ y : Y, ¬ IsDegenerateCol g y) :
    IsTightVPlus (deleteDegenerateRows g) ↔ IsTightVPlus g := by
  have hswap := isTightVPlus_deleteDegenerateCols_iff (g := fun y x ↦ g x y) hB
  constructor
  · intro h φ ψ hφ hψ; rw [Set.inter_comm]
    exact hswap.mp (fun ψ' φ' hψ' hφ' ↦ by rw [Set.inter_comm]; exact h φ' ψ' hφ' hψ') ψ φ hψ hφ
  · intro h φ' ψ' hφ' hψ'; rw [Set.inter_comm]
    exact hswap.mpr (fun ψ φ hψ hφ ↦ by rw [Set.inter_comm]; exact h φ ψ hφ hψ) ψ' φ' hψ' hφ'

/-- When Bob has no degenerate strategy, deleting Alice's degenerate strategies preserves and
reflects Nash-solvability (Section 3.2, lines 1202–1206). -/
theorem isNashSolvableVPlus_deleteDegenerateRows_iff
    {g : X → Y → WithTop (Fin m → ℝ)} (hB : ∀ y : Y, ¬ IsDegenerateCol g y) :
    IsNashSolvableVPlus (deleteDegenerateRows g) ↔ IsNashSolvableVPlus g := by
  have hswap := isNashSolvableVPlus_deleteDegenerateCols_iff (g := fun y x ↦ g x y) hB
  constructor
  · intro h uA uB huA huB
    obtain ⟨y, x, hB_ne, hA_ne⟩ := hswap.mp (fun uB' uA' huB' huA' ↦ by
      obtain ⟨x, y, hA_ne, hB_ne⟩ := h uA' uB' huA' huB'; exact ⟨y, x, hB_ne, hA_ne⟩) uB uA huB huA
    exact ⟨x, y, hA_ne, hB_ne⟩
  · intro h uA uB huA huB
    obtain ⟨y, x, hB_ne, hA_ne⟩ := hswap.mpr (fun uB' uA' huB' huA' ↦ by
      obtain ⟨x, y, hA_ne, hB_ne⟩ := h uA' uB' huA' huB'; exact ⟨y, x, hB_ne, hA_ne⟩) uB uA huB huA
    exact ⟨x, y, hA_ne, hB_ne⟩

private lemma exists_bestResponse_of_no_degenerateRow [Finite X] [Finite Y]
    {g : X → Y → WithTop (Fin m → ℝ)} (hA : ∀ x : X, ¬ IsDegenerateRow g x)
    (uB : Fin m → ℝ) :
    ∃ φ₀ : X → Y, ∀ x : X,
      g x (φ₀ x) ≠ ⊤ ∧ ∀ y' : Y, vPlusCost uB (g x (φ₀ x)) ≤ vPlusCost uB (g x y') := by
  classical
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y
  let costVal (o : WithTop (Fin m → ℝ)) : ℝ :=
    match o with | ⊤ => 0 | (w : Fin m → ℝ) => ∑ i, uB i * w i
  have hex : ∀ x : X, ∃ y : Y,
      g x y ≠ ⊤ ∧ ∀ y' : Y, vPlusCost uB (g x y) ≤ vPlusCost uB (g x y') := by
    intro x
    let finY : Finset Y := Finset.univ.filter fun y ↦ g x y ≠ ⊤
    have hfinY_ne : finY.Nonempty := by
      obtain ⟨y₁, hy₁⟩ := not_forall.mp (hA x)
      exact ⟨y₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₁⟩⟩
    obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := Finset.exists_min_image finY (fun y ↦ costVal (g x y)) hfinY_ne
    have hy₀_ne : g x y₀ ≠ ⊤ := (Finset.mem_filter.mp hy₀_mem).2
    refine ⟨y₀, hy₀_ne, fun y' ↦ ?_⟩
    cases hgy' : g x y' with
    | top => rw [vPlusCost_top]; exact le_top
    | coe w' =>
      have hmin := hy₀_min y'
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hgy']; exact WithTop.coe_ne_top⟩)
      cases hgy₀ : g x y₀ with
      | top => exact (hy₀_ne hgy₀).elim
      | coe w₀ => simp only [costVal, hgy₀, hgy', vPlusCost_coe, WithTop.coe_le_coe] at hmin ⊢
                  exact hmin
  choose φ₀ hφ₀ using hex
  exact ⟨φ₀, hφ₀⟩

private lemma exists_nondegenerate_ne_of_no_degenerate_row
    [Finite X] [Nonempty X] [Finite Y]
    {g : X → Y → WithTop (Fin m → ℝ)}
    (htight : IsStrictTightVPlus g) (hwr : IsWeaklyRectangularVPlus g)
    (hA : ∀ x : X, ¬ IsDegenerateRow g x)
    (uA uB : Fin m → ℝ) (huA : IsPosCostVec uA) (huB : IsPosCostVec uB) :
    ∃ (x : X) (y : Y), ¬ IsDegenerateSituation g x y ∧ IsVPlusNashEquilibrium g uA uB x y := by
  let _ : Nonempty {y : Y // ¬ IsDegenerateCol g y} :=
    nonempty_nondegenerateCol_of_forall_not_isDegenerateRow hA
  let g' := deleteDegenerateCols g
  have hA' : ∀ x : X, ¬ IsDegenerateRow g' x := fun x hrow ↦ by
    obtain ⟨y₁, hy₁⟩ := not_forall.mp (hA x)
    exact hy₁ (hrow ⟨y₁, fun hcol ↦ hy₁ (hcol x)⟩)
  have hB' : ∀ y : {y : Y // ¬ IsDegenerateCol g y}, ¬ IsDegenerateCol g' y :=
    fun y hcol ↦ y.2 fun x ↦ hcol x
  obtain ⟨φ₀, hφ₀⟩ := exists_bestResponse_of_no_degenerateRow hA' uB
  obtain ⟨ψ₀, hψ₀⟩ := exists_bestResponse_of_no_degenerateRow (g := fun y x ↦ g' x y) hB' uA
  obtain ⟨u'B, φ, hu'B, hφ_eq, _, hφ_strict⟩ :=
    exists_unique_bestResponse_of_costVec huB fun x ↦ (hφ₀ x).2
  obtain ⟨u'A, ψ, hu'A, hψ_eq, _, hψ_strict⟩ :=
    exists_unique_bestResponse_of_costVec (g := fun y x ↦ g' x y) huA fun y ↦ (hψ₀ y).2
  obtain ⟨o, ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ :=
    isStrictTightVPlus_deleteDegenerateCols_of hA htight φ ψ
      ⟨u'B, hu'B, hφ_strict⟩ ⟨u'A, hu'A, hψ_strict⟩
  change g' x₀ (φ x₀) = o at hx₀; change g' (ψ y₀) y₀ = o at hy₀
  have ho_ne_top : o ≠ ⊤ := by
    rw [← hx₀]; intro htop
    have heq := hφ_eq x₀; rw [htop, vPlusCost_top] at heq
    cases hgφ₀ : g' x₀ (φ₀ x₀) with
    | top => exact (hφ₀ x₀).1 hgφ₀
    | coe w₀ => rw [hgφ₀, vPlusCost_coe] at heq; exact WithTop.coe_ne_top heq.symm
  cases ho : o with
  | top => exact (ho_ne_top ho).elim
  | coe w =>
    rw [ho] at hx₀ hy₀
    have hrect : g x₀ y₀.1 = ↑w := hwr.eq_of_eq_coe hx₀ hy₀
    refine ⟨x₀, y₀.1, by rw [isDegenerateSituation_iff, hrect]; exact WithTop.coe_ne_top,
      fun x' ↦ ?_, fun y' ↦ ?_⟩
    · rw [hrect, ← hy₀, hψ_eq y₀]; exact (hψ₀ y₀).2 x'
    · by_cases hy' : IsDegenerateCol g y'
      · rw [hy' x₀, vPlusCost_top]; exact le_top
      · rw [hrect, ← hx₀, hφ_eq x₀]; exact (hφ₀ x₀).2 ⟨y', hy'⟩

/-- **Theorem 2, Part 2** (Section 3.2, lines 1101–1105): if a weakly rectangular $v^+$-form `g` is
tight (`IsStrictTightVPlus g`) and at least one player has no degenerate strategy, then for every
pair of strictly positive cost vectors `(uA, uB)`, the game `(g, uA, uB)` possesses a
non-degenerate Nash equilibrium. -/
theorem IsStrictTightVPlus.exists_nondegenerate_isVPlusNashEquilibrium
    [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {g : X → Y → WithTop (Fin m → ℝ)}
    (htight : IsStrictTightVPlus g) (hwr : IsWeaklyRectangularVPlus g)
    (hnd : (∀ x : X, ¬ IsDegenerateRow g x) ∨ (∀ y : Y, ¬ IsDegenerateCol g y))
    (uA uB : Fin m → ℝ) (huA : IsPosCostVec uA) (huB : IsPosCostVec uB) :
    ∃ (x : X) (y : Y), ¬ IsDegenerateSituation g x y ∧ IsVPlusNashEquilibrium g uA uB x y := by
  rcases hnd with hA | hB
  · exact exists_nondegenerate_ne_of_no_degenerate_row htight hwr hA uA uB huA huB
  · have htight_swap : IsStrictTightVPlus (fun y x ↦ g x y) := fun ψ φ hψ hφ ↦ by
      rw [Set.inter_comm]; exact htight φ ψ hφ hψ
    have hwr_swap : IsWeaklyRectangularVPlus (fun y x ↦ g x y) := fun w ↦
      fillsBox_iff_corner.mpr fun y₁ y₂ x₁ x₂ h₁ h₂ ↦ hwr.eq_of_eq_coe h₂ h₁
    obtain ⟨y₀, x₀, hnd₀, hneB, hneA⟩ :=
      exists_nondegenerate_ne_of_no_degenerate_row htight_swap hwr_swap hB uB uA huB huA
    exact ⟨x₀, y₀, hnd₀, hneA, hneB⟩

/-- **Theorem 2, Part 2** (for `IsTightVPlus`, Section 3.2, lines 1101–1105): if a weakly
rectangular $v^+$-form `g` is tight (`IsTightVPlus g`) and Alice or Bob has no degenerate
strategy, then `(g, uA, uB)` admits a non-degenerate Nash equilibrium for all strictly positive
cost vectors `uA, uB`. -/
theorem IsTightVPlus.exists_nondegenerate_isVPlusNashEquilibrium
    [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {g : X → Y → WithTop (Fin m → ℝ)}
    (htight : IsTightVPlus g) (hwr : IsWeaklyRectangularVPlus g)
    (hnd : (∀ x : X, ¬ IsDegenerateRow g x) ∨ (∀ y : Y, ¬ IsDegenerateCol g y))
    (uA uB : Fin m → ℝ) (huA : IsPosCostVec uA) (huB : IsPosCostVec uB) :
    ∃ (x : X) (y : Y), ¬ IsDegenerateSituation g x y ∧ IsVPlusNashEquilibrium g uA uB x y :=
  htight.isStrictTightVPlus.exists_nondegenerate_isVPlusNashEquilibrium hwr hnd uA uB huA huB

/-- **Theorem 2, Part 1 (Forward implication)** (Section 3.2, line 1099): every tight weakly
rectangular $v^+$-form on finite nonempty strategy sets is Nash-solvable. -/
theorem IsStrictTightVPlus.isNashSolvableVPlus [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {g : X → Y → WithTop (Fin m → ℝ)}
    (htight : IsStrictTightVPlus g) (hwr : IsWeaklyRectangularVPlus g) :
    IsNashSolvableVPlus g := by
  intro uA uB huA huB
  by_cases hA : ∀ x : X, ¬ IsDegenerateRow g x
  · obtain ⟨x, y, _, hne⟩ :=
      htight.exists_nondegenerate_isVPlusNashEquilibrium hwr (Or.inl hA) uA uB huA huB
    exact ⟨x, y, hne⟩
  · push Not at hA; obtain ⟨x₀, hx₀⟩ := hA
    by_cases hB : ∀ y : Y, ¬ IsDegenerateCol g y
    · obtain ⟨x, y, _, hne⟩ :=
        htight.exists_nondegenerate_isVPlusNashEquilibrium hwr (Or.inr hB) uA uB huA huB
      exact ⟨x, y, hne⟩
    · push Not at hB; obtain ⟨y₀, hy₀⟩ := hB
      exact ⟨x₀, y₀, (isVPlusNashEquilibrium_of_isDegenerateSituation_iff (hx₀ y₀)).mpr ⟨hx₀, hy₀⟩⟩

/-- **Theorem 2, Part 1 (Forward implication for `IsTightVPlus`)** (Section 3.2, line 1099):
every tight weakly rectangular $v^+$-form on finite nonempty strategy sets is Nash-solvable. -/
theorem IsTightVPlus.isNashSolvableVPlus [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {g : X → Y → WithTop (Fin m → ℝ)}
    (htight : IsTightVPlus g) (hwr : IsWeaklyRectangularVPlus g) :
    IsNashSolvableVPlus g :=
  htight.isStrictTightVPlus.isNashSolvableVPlus hwr

/-- **Theorem 2, Part 1 (Backward implication)** (Section 3.2, lines 1187–1198): every
Nash-solvable $v^+$-form is tight with respect to unique-vector PBRs. -/
theorem IsNashSolvableVPlus.isStrictTightVPlus {g : X → Y → WithTop (Fin m → ℝ)}
    (hns : IsNashSolvableVPlus g) : IsStrictTightVPlus g := by
  intro φ ψ ⟨uB, huB, hφ⟩ ⟨uA, huA, hψ⟩
  obtain ⟨x, y, hneA, hneB⟩ := hns uA uB huA huB
  have hgx : g x (φ x) = g x y := by
    by_contra hne; exact not_lt_of_ge (hneB (φ x)) (hφ x y (Ne.symm hne))
  have hgy : g (ψ y) y = g x y := by
    by_contra hne; exact not_lt_of_ge (hneA (ψ y)) (hψ y x (Ne.symm hne))
  exact ⟨g x y, ⟨x, hgx⟩, ⟨y, hgy⟩⟩

/-- **Theorem 2, Part 1** (Section 3.2, lines 1097–1099): on finite nonempty strategy sets, a
weakly rectangular $v^+$-form is tight (with respect to unique-vector PBRs) if and only if it is
Nash-solvable. -/
theorem isStrictTightVPlus_iff_isNashSolvableVPlus
    [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {g : X → Y → WithTop (Fin m → ℝ)} (hwr : IsWeaklyRectangularVPlus g) :
    IsStrictTightVPlus g ↔ IsNashSolvableVPlus g :=
  ⟨fun h ↦ h.isNashSolvableVPlus hwr, fun h ↦ h.isStrictTightVPlus⟩

end MainTheoremVPlus

/-! ### Subsection 3.3: Asumability Conditions (Proposition 1) -/

section AsumabilityConditions

variable {X Y : Type*} {m : ℕ}

/-- **Proposition 1, Part 1 (for Bob)** (Section 3.3, lines 1224–1232): if `g x (φ' x) = ↑(w' x)`
and `g x (φ'' x) = ↑(w'' x)` for all `x ∈ X*` and `∑ x ∈ X*, w'' x < ∑ x ∈ X*, w' x` in the
pointwise partial order on `Fin m → ℝ`, then no extension `φ : X → Y` agreeing with `φ'` on
`X*` can be a PBR (`IsBobPBR g φ`). -/
theorem not_isBobPBR_of_sum_lt {g : X → Y → WithTop (Fin m → ℝ)}
    {Xstar : Finset X} {φ' φ'' φ : X → Y} {w' w'' : X → Fin m → ℝ}
    (hw' : ∀ x ∈ Xstar, g x (φ' x) = ↑(w' x))
    (hw'' : ∀ x ∈ Xstar, g x (φ'' x) = ↑(w'' x))
    (hsum : ∑ x ∈ Xstar, w'' x < ∑ x ∈ Xstar, w' x)
    (hext : ∀ x ∈ Xstar, φ x = φ' x) : ¬ IsBobPBR g φ := by
  rintro ⟨uB, huB, hbr⟩
  obtain ⟨hle_pi, i₀, hlt_pi⟩ := Pi.lt_def.mp hsum
  have hle_sum : ∑ x ∈ Xstar, ∑ i : Fin m, uB i * w' x i ≤
      ∑ x ∈ Xstar, ∑ i : Fin m, uB i * w'' x i := Finset.sum_le_sum fun x hx ↦ by
    have h := hbr x (φ'' x)
    rwa [hext x hx, hw' x hx, hw'' x hx, vPlusCost_coe, vPlusCost_coe, WithTop.coe_le_coe] at h
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x i ↦ uB i * w'' x i)] at hle_sum
  simp_rw [← Finset.mul_sum] at hle_sum
  have hlt_inner : ∑ i : Fin m, uB i * ∑ x ∈ Xstar, w'' x i <
      ∑ i : Fin m, uB i * ∑ x ∈ Xstar, w' x i := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hi := hle_pi i; simp only [Finset.sum_apply] at hi
      exact mul_le_mul_of_nonneg_left hi (huB i).le
    · have hi₀ := hlt_pi; simp only [Finset.sum_apply] at hi₀
      exact mul_lt_mul_of_pos_left hi₀ (huB i₀)
  linarith

/-- **Proposition 1, Part 2 (for Bob)** (Section 3.3, lines 1236–1269): if `1 ≤ X*.card` (in
particular, `|X*| ≥ 2`), `g x (φ' x) = ↑(w' x)` and `g x (φ'' x) = ↑(w'' x)` with
`w' x ≠ w'' x` for all `x ∈ X*`, and `∑ x ∈ X*, w' x = ∑ x ∈ X*, w'' x`, then neither `φ'` nor
`φ''` can be extended to a unique-vector PBR `φ : X → Y` (`IsStrictBobPBR g φ`). -/
theorem not_isStrictBobPBR_of_sum_eq {g : X → Y → WithTop (Fin m → ℝ)}
    {Xstar : Finset X} {φ' φ'' : X → Y} {w' w'' : X → Fin m → ℝ}
    (hcard : 1 ≤ Xstar.card)
    (hw' : ∀ x ∈ Xstar, g x (φ' x) = ↑(w' x))
    (hw'' : ∀ x ∈ Xstar, g x (φ'' x) = ↑(w'' x))
    (hne : ∀ x ∈ Xstar, w' x ≠ w'' x)
    (hsum : ∑ x ∈ Xstar, w' x = ∑ x ∈ Xstar, w'' x) :
    (∀ φ : X → Y, (∀ x ∈ Xstar, φ x = φ' x) → ¬ IsStrictBobPBR g φ) ∧
      ∀ φ : X → Y, (∀ x ∈ Xstar, φ x = φ'' x) → ¬ IsStrictBobPBR g φ := by
  have aux : ∀ {ψ₁ ψ₂ : X → Y} {v₁ v₂ : X → Fin m → ℝ},
      (∀ x ∈ Xstar, g x (ψ₁ x) = ↑(v₁ x)) → (∀ x ∈ Xstar, g x (ψ₂ x) = ↑(v₂ x)) →
      (∀ x ∈ Xstar, v₁ x ≠ v₂ x) → ∑ x ∈ Xstar, v₁ x = ∑ x ∈ Xstar, v₂ x →
      ∀ φ : X → Y, (∀ x ∈ Xstar, φ x = ψ₁ x) → ¬ IsStrictBobPBR g φ := by
    intro ψ₁ ψ₂ v₁ v₂ hv₁ hv₂ hv_ne hv_sum φ hext ⟨uB, huB, hstrict⟩
    have hlt_sum : ∑ x ∈ Xstar, ∑ i : Fin m, uB i * v₁ x i <
        ∑ x ∈ Xstar, ∑ i : Fin m, uB i * v₂ x i := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hcard) fun x hx ↦ ?_
      have hne_out : g x (ψ₂ x) ≠ g x (φ x) := by
        rw [hext x hx, hv₁ x hx, hv₂ x hx]
        exact fun h ↦ hv_ne x hx (WithTop.coe_injective h).symm
      have hlt := hstrict x (ψ₂ x) hne_out
      rwa [hext x hx, hv₁ x hx, hv₂ x hx, vPlusCost_coe, vPlusCost_coe, WithTop.coe_lt_coe] at hlt
    rw [Finset.sum_comm, Finset.sum_comm (f := fun x i ↦ uB i * v₂ x i)] at hlt_sum
    simp_rw [← Finset.mul_sum] at hlt_sum
    have heq_inner : ∑ i : Fin m, uB i * ∑ x ∈ Xstar, v₁ x i =
        ∑ i : Fin m, uB i * ∑ x ∈ Xstar, v₂ x i := Finset.sum_congr rfl fun i _ ↦ by
      have hi := congr_fun hv_sum i; simp only [Finset.sum_apply] at hi; rw [hi]
    linarith
  exact ⟨aux hw' hw'' hne hsum, aux hw'' hw' (fun x hx ↦ (hne x hx).symm) hsum.symm⟩

/-- **Proposition 1, Part 1 (for Alice)** (Section 3.3, lines 1273–1275): symmetric counterpart of
`not_isBobPBR_of_sum_lt` for Alice's PBRs. -/
theorem not_isAlicePBR_of_sum_lt {g : X → Y → WithTop (Fin m → ℝ)}
    {Ystar : Finset Y} {ψ' ψ'' ψ : Y → X} {w' w'' : Y → Fin m → ℝ}
    (hw' : ∀ y ∈ Ystar, g (ψ' y) y = ↑(w' y))
    (hw'' : ∀ y ∈ Ystar, g (ψ'' y) y = ↑(w'' y))
    (hsum : ∑ y ∈ Ystar, w'' y < ∑ y ∈ Ystar, w' y)
    (hext : ∀ y ∈ Ystar, ψ y = ψ' y) : ¬ IsAlicePBR g ψ :=
  not_isBobPBR_of_sum_lt (g := fun y x ↦ g x y) hw' hw'' hsum hext

/-- **Proposition 1, Part 2 (for Alice)** (Section 3.3, lines 1273–1275): symmetric counterpart of
`not_isStrictBobPBR_of_sum_eq` for Alice's unique-vector PBRs. -/
theorem not_isStrictAlicePBR_of_sum_eq {g : X → Y → WithTop (Fin m → ℝ)}
    {Ystar : Finset Y} {ψ' ψ'' : Y → X} {w' w'' : Y → Fin m → ℝ}
    (hcard : 1 ≤ Ystar.card)
    (hw' : ∀ y ∈ Ystar, g (ψ' y) y = ↑(w' y))
    (hw'' : ∀ y ∈ Ystar, g (ψ'' y) y = ↑(w'' y))
    (hne : ∀ y ∈ Ystar, w' y ≠ w'' y)
    (hsum : ∑ y ∈ Ystar, w' y = ∑ y ∈ Ystar, w'' y) :
    (∀ ψ : Y → X, (∀ y ∈ Ystar, ψ y = ψ' y) → ¬ IsStrictAlicePBR g ψ) ∧
      ∀ ψ : Y → X, (∀ y ∈ Ystar, ψ y = ψ'' y) → ¬ IsStrictAlicePBR g ψ :=
  not_isStrictBobPBR_of_sum_eq (g := fun y x ↦ g x y) hcard hw' hw'' hne hsum

/-- Non-strict PBR counterexample for Proposition 1, Part 2 (Section 3.3, lines 1216–1269):
for the weakly rectangular `$2 \times 2$` $v^+$-form `g = ((1, 4), (2, 3); (3, 2), (4, 1))` with
`X* = Finset.univ` (`|X*| = 2`), all `2 * |X*| = 4` vectors `w' 0 = ![1, 4]`, `w' 1 = ![4, 1]`,
`w'' 0 = ![2, 3]`, `w'' 1 = ![3, 2]` are pairwise distinct and satisfy
`∑ x ∈ X*, w' x = ∑ x ∈ X*, w'' x = ![5, 5]`, yet both `φ'(x) = x` and `φ''(x) = x + 1` are
non-strict PBRs (`IsBobPBR`) witnessed by `u_B = ![1, 1]`. -/
theorem exists_isBobPBR_of_sum_eq :
    ∃ (g : Fin 2 → Fin 2 → WithTop (Fin 2 → ℝ)) (Xstar : Finset (Fin 2))
      (φ' φ'' : Fin 2 → Fin 2) (w' w'' : Fin 2 → Fin 2 → ℝ),
      IsVPlusForm g ∧
      IsWeaklyRectangularVPlus g ∧
      2 ≤ Xstar.card ∧
      (∀ x ∈ Xstar, g x (φ' x) = ↑(w' x)) ∧
      (∀ x ∈ Xstar, g x (φ'' x) = ↑(w'' x)) ∧
      Function.Injective (fun p : Xstar × Bool ↦ if p.2 then w' p.1 else w'' p.1) ∧
      (∀ x ∈ Xstar, w' x ≠ w'' x) ∧
      ∑ x ∈ Xstar, w' x = ∑ x ∈ Xstar, w'' x ∧
      IsBobPBR g φ' ∧ IsBobPBR g φ'' := by
  let v00 : Fin 2 → ℝ := ![1, 4]
  let v01 : Fin 2 → ℝ := ![2, 3]
  let v10 : Fin 2 → ℝ := ![3, 2]
  let v11 : Fin 2 → ℝ := ![4, 1]
  let g : Fin 2 → Fin 2 → WithTop (Fin 2 → ℝ) := fun x y ↦
    if x == 0 then (if y == 0 then ↑v00 else ↑v01) else (if y == 0 then ↑v10 else ↑v11)
  let φ' : Fin 2 → Fin 2 := fun x ↦ x
  let φ'' : Fin 2 → Fin 2 := fun x ↦ x + 1
  let w' : Fin 2 → Fin 2 → ℝ := fun x ↦ if x = 0 then v00 else v11
  let w'' : Fin 2 → Fin 2 → ℝ := fun x ↦ if x = 0 then v01 else v10
  have hginj : ∀ x₁ x₂ y₁ y₂, g x₁ y₁ = g x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂ := by
    intro x₁ x₂ y₁ y₂ h
    fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;>
      try exact ⟨rfl, rfl⟩
    all_goals
      simp only [g, BEq.rfl, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceBEq,
        Bool.false_eq_true] at h
      have h0 := congr_fun (WithTop.coe_injective h) 0
      norm_num [v00, v01, v10, v11] at h0
  refine ⟨g, Finset.univ, φ', φ'', w', w'', ?_, ?_, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y w hw
    fin_cases x <;> fin_cases y <;>
      simp only [g, BEq.rfl, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceBEq,
        Bool.false_eq_true] at hw <;>
      obtain rfl := WithTop.coe_injective hw
    · exact ⟨fun i ↦ by fin_cases i <;> norm_num [v00], ⟨0, by norm_num [v00]⟩⟩
    · exact ⟨fun i ↦ by fin_cases i <;> norm_num [v01], ⟨0, by norm_num [v01]⟩⟩
    · exact ⟨fun i ↦ by fin_cases i <;> norm_num [v10], ⟨0, by norm_num [v10]⟩⟩
    · exact ⟨fun i ↦ by fin_cases i <;> norm_num [v11], ⟨0, by norm_num [v11]⟩⟩
  · intro w
    rw [fillsBox_iff_corner]
    intro x₁ x₂ y₁ y₂ h₁ h₂
    obtain ⟨rfl, rfl⟩ := hginj x₁ x₂ y₁ y₂ (h₁.trans h₂.symm)
    exact h₁
  · intro x _; fin_cases x <;> simp [g, φ', w', v00, v11]
  · intro x _; fin_cases x <;> simp [g, φ'', w'', v01, v10]
  · rintro ⟨⟨x₁, _⟩, b₁⟩ ⟨⟨x₂, _⟩, b₂⟩ h
    fin_cases x₁ <;> fin_cases x₂ <;> cases b₁ <;> cases b₂ <;>
      try rfl
    all_goals
      have h0 := congr_fun h 0
      norm_num [w', w'', v00, v01, v10, v11] at h0
  · intro x _ h
    fin_cases x <;>
      · have h0 := congr_fun h 0; norm_num [w', w'', v00, v01, v10, v11] at h0
  · ext i; fin_cases i <;> norm_num [Fin.sum_univ_two, w', w'', v00, v01, v10, v11]
  · refine ⟨![1, 1], fun i ↦ by fin_cases i <;> norm_num, fun x y ↦ ?_⟩
    fin_cases x <;> fin_cases y <;> norm_num [g, φ', v00, v01, v10, v11, Fin.sum_univ_two]
  · refine ⟨![1, 1], fun i ↦ by fin_cases i <;> norm_num, fun x y ↦ ?_⟩
    fin_cases x <;> fin_cases y <;> norm_num [g, φ'', v00, v01, v10, v11, Fin.sum_univ_two]

/-- Counterexample separating non-strict tightness (`IsTightVPlus`) from Nash-solvability
(`IsNashSolvableVPlus`) in Theorem 2 (Section 3.1–3.2, lines 1062–1106): on the weakly
rectangular `$2 \times 2$` $v^+$-form `g = ((1, 4), (2, 3); (3, 2), (4, 1))`, every positive
cost pair `(uA, uB)` admits a dominant-strategy Nash equilibrium (so `IsNashSolvableVPlus g`),
yet the non-strict PBRs `φ(x) = x` and `ψ(y) = y + 1` (both witnessed by `![1, 1]`) have disjoint
images, so `¬ IsTightVPlus g`. Thus Theorem 2 requires unique-vector PBR tightness
(`IsStrictTightVPlus`). -/
theorem exists_isNashSolvableVPlus_not_isTightVPlus :
    ∃ g : Fin 2 → Fin 2 → WithTop (Fin 2 → ℝ),
      IsVPlusForm g ∧ IsWeaklyRectangularVPlus g ∧
      IsNashSolvableVPlus g ∧ ¬ IsTightVPlus g := by
  let v00 : Fin 2 → ℝ := ![1, 4]
  let v01 : Fin 2 → ℝ := ![2, 3]
  let v10 : Fin 2 → ℝ := ![3, 2]
  let v11 : Fin 2 → ℝ := ![4, 1]
  let g : Fin 2 → Fin 2 → WithTop (Fin 2 → ℝ) := fun x y ↦
    if x == 0 then (if y == 0 then ↑v00 else ↑v01) else (if y == 0 then ↑v10 else ↑v11)
  have hginj : ∀ x₁ x₂ y₁ y₂, g x₁ y₁ = g x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂ := by
    intro x₁ x₂ y₁ y₂ h
    fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;>
      try exact ⟨rfl, rfl⟩
    all_goals
      simp only [g, BEq.rfl, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceBEq,
        Bool.false_eq_true] at h
      have h0 := congr_fun (WithTop.coe_injective h) 0
      norm_num [v00, v01, v10, v11] at h0
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro x y w hw
    fin_cases x <;> fin_cases y <;>
      simp only [g, BEq.rfl, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceBEq,
        Bool.false_eq_true] at hw <;>
      obtain rfl := WithTop.coe_injective hw
    · exact ⟨fun i ↦ by fin_cases i <;> norm_num [v00], ⟨0, by norm_num [v00]⟩⟩
    · exact ⟨fun i ↦ by fin_cases i <;> norm_num [v01], ⟨0, by norm_num [v01]⟩⟩
    · exact ⟨fun i ↦ by fin_cases i <;> norm_num [v10], ⟨0, by norm_num [v10]⟩⟩
    · exact ⟨fun i ↦ by fin_cases i <;> norm_num [v11], ⟨0, by norm_num [v11]⟩⟩
  · intro w
    rw [fillsBox_iff_corner]
    intro x₁ x₂ y₁ y₂ h₁ h₂
    obtain ⟨rfl, rfl⟩ := hginj x₁ x₂ y₁ y₂ (h₁.trans h₂.symm)
    exact h₁
  · intro uA uB _ _
    let x₀ : Fin 2 := if uA 1 ≤ uA 0 then 0 else 1
    let y₀ : Fin 2 := if uB 1 ≤ uB 0 then 0 else 1
    refine ⟨x₀, y₀, fun x' ↦ ?_, fun y' ↦ ?_⟩
    · dsimp only [x₀, y₀]
      split_ifs with hA hB <;> fin_cases x' <;>
        simp only [g, v00, v01, v10, v11, Fin.zero_eta, Fin.mk_one, BEq.rfl, Fin.reduceBEq,
          Bool.false_eq_true, ↓reduceIte, vPlusCost_coe, WithTop.coe_le_coe, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> linarith
    · dsimp only [x₀, y₀]
      split_ifs with hA hB <;> fin_cases y' <;>
        simp only [g, v00, v01, v10, v11, Fin.zero_eta, Fin.mk_one, BEq.rfl, Fin.reduceBEq,
          Bool.false_eq_true, ↓reduceIte, vPlusCost_coe, WithTop.coe_le_coe, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> linarith
  · intro htight
    let φ : Fin 2 → Fin 2 := fun x ↦ x
    let ψ : Fin 2 → Fin 2 := fun y ↦ y + 1
    have hφ : IsBobPBR g φ := by
      refine ⟨![1, 1], fun i ↦ by fin_cases i <;> norm_num, fun x y ↦ ?_⟩
      fin_cases x <;> fin_cases y <;> norm_num [g, φ, v00, v01, v10, v11, Fin.sum_univ_two]
    have hψ : IsAlicePBR g ψ := by
      refine ⟨![1, 1], fun i ↦ by fin_cases i <;> norm_num, fun y x ↦ ?_⟩
      fin_cases y <;> fin_cases x <;> norm_num [g, ψ, v00, v01, v10, v11, Fin.sum_univ_two]
    obtain ⟨o, ⟨x, hx⟩, ⟨y, hy⟩⟩ := htight φ ψ hφ hψ
    have hxy := hginj x (ψ y) (φ x) y (hx.trans hy.symm)
    fin_cases x <;> fin_cases y <;> simp [φ, ψ] at hxy

end AsumabilityConditions

end Papers.arxiv_2204_10241
