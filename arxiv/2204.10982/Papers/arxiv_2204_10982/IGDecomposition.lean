module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Rauh, Pradeep Kr. Banerjee,
   Eckehard Olbrich, Guido Montúfar, and Jürgen Jost, "Continuity and Additivity Properties
   of Information Decompositions", arXiv:2204.10982 (v2), https://arxiv.org/abs/2204.10982.
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10982.InfoGeometry

/-!
# Information-Geometric Bivariate Decomposition $I_{\IG}$

Formalizes the Niu–Quinn information-geometric bivariate decomposition $I_{\IG}$
for full-support joint distributions (`IsFullSupport P`) from Section 2 of `arXiv:2204.10982v2`,
including nonnegativity of `CI_IG`, `UI_IG(S; Y \ Z)`, and `UI_IG(S; Z \ Y)`, the PID equations
on the open full-support locus, and a non-trivial full-support witness.

## Main declarations

- `cIIG`, `uIYIG`, `uIZIG`, `sIIG`, `pidIG`.
- `cIIG_of_isFullSupport`, `uIYIG_of_isFullSupport`, `uIZIG_of_isFullSupport`,
  `sIIG_eq_coInfo_add_cIIG`.
- `cIIG_nonneg_of_isFullSupport`, `uIYIG_nonneg_of_isFullSupport`,
  `uIZIG_nonneg_of_isFullSupport`, `isBivariatePIDOn_ig`, `exists_isFullSupport_ig_witness`.

## Source correspondence

- `CAD-PID.tex` (Section 2 ).

## Formalization Notes

- None in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set InformationTheory

namespace Papers.arxiv_2204_10982

section IGDecomposition

variable {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]

/-- Complementary information `CI_IG(S; Y, Z) = D(P ‖ P^*)` on full-support distributions. -/
def cIIG (P : PMF (S × Y × Z)) : ℝ := by
  classical
  exact if hP : IsFullSupport P then klDivReal P (pStarIG P hP) else 0

/-- Unique information `UI_IG(S; Y \ Z) = D(P^* ‖ P_{S-Z-Y})` on full-support distributions. -/
def uIYIG (P : PMF (S × Y × Z)) : ℝ := by
  classical
  exact if hP : IsFullSupport P then klDivReal (pStarIG P hP) (markovSZY P) else 0

/-- Unique information `UI_IG(S; Z \ Y) = D(P^* ‖ P_{S-Y-Z})` on full-support distributions. -/
def uIZIG (P : PMF (S × Y × Z)) : ℝ := by
  classical
  exact if hP : IsFullSupport P then klDivReal (pStarIG P hP) (markovSYZ P) else 0

/-- Shared information `SI_IG(S; Y, Z) = I(S; Y) - UI_IG(S; Y \ Z)` on full-support
distributions. -/
def sIIG (P : PMF (S × Y × Z)) : ℝ := miSY P - uIYIG P

lemma cIIG_of_isFullSupport {P : PMF (S × Y × Z)} (hP : IsFullSupport P) :
    cIIG P = klDivReal P (pStarIG P hP) := by
  simp only [cIIG, hP, ↓reduceDIte]

lemma uIYIG_of_isFullSupport {P : PMF (S × Y × Z)} (hP : IsFullSupport P) :
    uIYIG P = klDivReal (pStarIG P hP) (markovSZY P) := by
  simp only [uIYIG, hP, ↓reduceDIte]

lemma uIZIG_of_isFullSupport {P : PMF (S × Y × Z)} (hP : IsFullSupport P) :
    uIZIG P = klDivReal (pStarIG P hP) (markovSYZ P) := by
  simp only [uIZIG, hP, ↓reduceDIte]

lemma sIIG_eq_coInfo_add_cIIG {P : PMF (S × Y × Z)} (hP : IsFullSupport P) :
    sIIG P = miSY P - cmiSYZ P + cIIG P := by
  have hpyth := pythagorean_ig_right hP
  rw [klDivReal_markovSZY hP, ← cIIG_of_isFullSupport hP, ← uIYIG_of_isFullSupport hP] at hpyth
  rw [sIIG]
  linarith

@[simp]
lemma cIIG_swapYZ (P : PMF (S × Y × Z)) : cIIG (swapYZ P) = cIIG P := by
  by_cases hP : IsFullSupport P
  · rw [cIIG_of_isFullSupport hP.swapYZ, cIIG_of_isFullSupport hP, pStarIG_swapYZ hP,
      klDivReal_swapYZ]
  · have hP' : ¬ IsFullSupport (swapYZ P) := fun h ↦ hP (by simpa using h.swapYZ)
    simp only [cIIG, hP, hP', ↓reduceDIte]

@[simp]
lemma uIYIG_swapYZ (P : PMF (S × Y × Z)) : uIYIG (swapYZ P) = uIZIG P := by
  by_cases hP : IsFullSupport P
  · rw [uIYIG_of_isFullSupport hP.swapYZ, uIZIG_of_isFullSupport hP, pStarIG_swapYZ hP,
      markovSZY_swapYZ, klDivReal_swapYZ]
  · have hP' : ¬ IsFullSupport (swapYZ P) := fun h ↦ hP (by simpa using h.swapYZ)
    simp only [uIYIG, uIZIG, hP, hP', ↓reduceDIte]

@[simp]
lemma uIZIG_swapYZ (P : PMF (S × Y × Z)) : uIZIG (swapYZ P) = uIYIG P := by
  rw [← uIYIG_swapYZ, swapYZ_swapYZ]

lemma cIIG_nonneg_of_isFullSupport {P : PMF (S × Y × Z)} (hP : IsFullSupport P) :
    0 ≤ cIIG P := by
  rw [cIIG_of_isFullSupport hP]
  exact klDivReal_nonneg_of_ac P (pStarIG P hP) fun x hx ↦
    absurd hx (hP.pStarIG x).ne'

lemma uIYIG_nonneg_of_isFullSupport {P : PMF (S × Y × Z)} (hP : IsFullSupport P) :
    0 ≤ uIYIG P := by
  rw [uIYIG_of_isFullSupport hP]
  exact klDivReal_nonneg_of_ac (pStarIG P hP) (markovSZY P) fun x hx ↦
    absurd hx (hP.markovSZY x).ne'

lemma uIZIG_nonneg_of_isFullSupport {P : PMF (S × Y × Z)} (hP : IsFullSupport P) :
    0 ≤ uIZIG P := by
  rw [← uIYIG_swapYZ]
  exact uIYIG_nonneg_of_isFullSupport hP.swapYZ

/-- `I_IG` satisfies the bivariate PID equations on the open locus of full-support
distributions. -/
theorem isBivariatePIDOn_ig :
    IsBivariatePIDOn { P : PMF (S × Y × Z) | IsFullSupport P } sIIG cIIG uIYIG uIZIG := by
  intro P hP
  have hR := pythagorean_ig_right hP
  have hL := pythagorean_ig_left hP
  rw [klDivReal_markovSZY hP, ← cIIG_of_isFullSupport hP, ← uIYIG_of_isFullSupport hP] at hR
  rw [klDivReal_markovSYZ hP, ← cIIG_of_isFullSupport hP, ← uIZIG_of_isFullSupport hP] at hL
  have hchain1 := miSYZ_eq_miSZ_add_cmiSYZ P
  have hchain2 := miSYZ_eq_miSY_add_cmiSZY P
  rw [sIIG]
  refine ⟨by linarith, by ring, by linarith⟩

@[simp]
lemma sIIG_swapYZ {P : PMF (S × Y × Z)} (hP : IsFullSupport P) :
    sIIG (swapYZ P) = sIIG P := by
  obtain ⟨_, h2, h3⟩ := isBivariatePIDOn_ig (S := S) (Y := Y) (Z := Z) P hP
  rw [sIIG, miSY_swapYZ, uIYIG_swapYZ]
  linarith

end IGDecomposition

/-- Bundled information-geometric decomposition `I_IG`. -/
def pidIG (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] : BivariatePID S Y Z where
  sI := sIIG
  cI := cIIG
  uIY := uIYIG
  uIZ := uIZIG

/-- Non-trivial full-support witness on `Bool × Bool × Bool` for `I_IG`, verifying full support,
PID consistency, and nonnegativity of `CI_IG`, `UI_IG(S; Y \ Z)`, and `UI_IG(S; Z \ Y)`. -/
theorem exists_isFullSupport_ig_witness :
    ∃ P : PMF (Bool × Bool × Bool), IsFullSupport P ∧
      0 ≤ cIIG P ∧ 0 ≤ uIYIG P ∧ 0 ≤ uIZIG P ∧
      miSYZ P = sIIG P + cIIG P + uIYIG P + uIZIG P := by
  let w : Bool × Bool × Bool → ℝ := fun x ↦
    if x.1 = x.2.1 ∧ x.2.1 = x.2.2 then (5 : ℝ) / 16 else (1 : ℝ) / 16
  have hw0 : ∀ x, 0 ≤ w x := fun x ↦ by dsimp [w]; split_ifs <;> norm_num
  have hw1 : ∑ x : Bool × Bool × Bool, w x = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, w]
    norm_num
  let P : PMF (Bool × Bool × Bool) := pmfOfReal w hw0 hw1
  have hP : IsFullSupport P := fun x ↦ by
    rw [prob_pmfOfReal]
    dsimp [w]
    split_ifs <;> norm_num
  obtain ⟨hpid, _, _⟩ := isBivariatePIDOn_ig (S := Bool) (Y := Bool) (Z := Bool) P hP
  exact ⟨P, hP, cIIG_nonneg_of_isFullSupport hP, uIYIG_nonneg_of_isFullSupport hP,
    uIZIG_nonneg_of_isFullSupport hP, hpid⟩

end Papers.arxiv_2204_10982
