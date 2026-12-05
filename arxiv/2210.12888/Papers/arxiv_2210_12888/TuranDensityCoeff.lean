module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitya Mani, Edward Yu, "Turán problems for
   mixed graphs", arXiv:2210.12888, https://arxiv.org/abs/2210.12888, DOI:
   https://doi.org/10.1016/j.jctb.2024.02.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MixedGraph.Blowup
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Papers.arxiv_2210_12888.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turán Density Coefficients of Mixed Graphs and Families

This module formalizes the Turán density coefficient $\theta(F)$ and its family generalization
$\theta(\mathcal{F})$ from Section 1, Section 2.1, Section 4.1
(`\eqref{eq.theta_equiv}`), and Section 5.3 of Mani and Yu, *Turán Problems for Mixed Graphs*
(`arXiv:2210.12888`), under standard Lean axioms:

1. **Turán density coefficients for single mixed graphs and indexed families**:
   family freeness `IsFamilyFree`, asymptotic tradeoff predicates `IsValidFamilyDensityCoeff` and
   `IsValidDensityCoeff`, extended-nonnegative-real Turán density coefficients
   `familyTuranDensityCoeff` ($\theta(\mathcal{F}) \in [1, \infty]$) and `turanDensityCoeff`
   ($\theta(F) \in [1, \infty]$), and real projections `familyTuranDensityCoeffReal` and
   `turanDensityCoeffReal`.
2. **Well-definedness, maximum achievement, and sequential `limsup` equivalence**:
   characterization of $\theta = \infty$ via $\beta(G) = o(1)$, closedness and greatest-element
   achievement (`exists_isGreatest_limsup_le_one`, `isGreatest_isValidFamilyDensityCoeff`,
   `isGreatest_isValidDensityCoeff`), containment antitonicity, isomorphism and reversal
   invariance, sequential `limsup` equivalence (`isValidFamilyDensityCoeff_iff_limsup_le_one`,
   `isValidDensityCoeff_iff_limsup_le_one`), and explicit finite/infinite witnesses.

## Main declarations

- `Papers.arxiv_2210_12888.IsFamilyFree`,
  `Papers.arxiv_2210_12888.IsValidFamilyDensityCoeff`,
  `Papers.arxiv_2210_12888.familyTuranDensityCoeff`,
  `Papers.arxiv_2210_12888.familyTuranDensityCoeffReal`
- `Papers.arxiv_2210_12888.IsValidDensityCoeff`,
  `Papers.arxiv_2210_12888.turanDensityCoeff`,
  `Papers.arxiv_2210_12888.turanDensityCoeffReal`
- `Papers.arxiv_2210_12888.exists_isGreatest_limsup_le_one`,
  `Papers.arxiv_2210_12888.isGreatest_isValidDensityCoeff`,
  `Papers.arxiv_2210_12888.turanDensityCoeff_eq_top_iff_dirDensity`,
  `Papers.arxiv_2210_12888.isValidDensityCoeff_iff_limsup_le_one`

## Source correspondence

- `arxiv_submission.tex`:
  - Section 1 & Section 5.3 (`\theta(F)`, `\theta(\mathcal{F})`): `IsValidDensityCoeff`,
    `turanDensityCoeff`, `turanDensityCoeffReal`, `IsFamilyFree`, `IsValidFamilyDensityCoeff`,
    `familyTuranDensityCoeff`, `familyTuranDensityCoeffReal`.
  - `\label{prop.theta-exists}`: `exists_isGreatest_limsup_le_one`,
    `isGreatest_isValidDensityCoeff`, `isGreatest_isValidFamilyDensityCoeff`.
  - `\eqref{eq.theta_equiv}`: `isValidDensityCoeff_iff_limsup_le_one`,
    `isValidFamilyDensityCoeff_iff_limsup_le_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_12888

open Combinatorics Combinatorics.MixedGraph Filter Finset Function
open scoped Combinatorics.MixedGraph ENNReal NNReal Topology

section TuranDensityCoeff
variable {ι : Type*} {U : ι → Type*} {W V : Type*}

/-- A mixed graph `G` is `ℱ`-free for an indexed family `ℱ` of mixed graphs if `G` is `ℱ i`-free
for every `i : ι`. -/
def IsFamilyFree (ℱ : (i : ι) → MixedGraph (U i)) (G : MixedGraph V) : Prop :=
  ∀ i, (ℱ i).Free G

lemma isFamilyFree_def (ℱ : (i : ι) → MixedGraph (U i)) (G : MixedGraph V) :
    IsFamilyFree ℱ G = ∀ i, (ℱ i).Free G := rfl

@[grind =] theorem isFamilyFree_iff {ℱ : (i : ι) → MixedGraph (U i)} {G : MixedGraph V} :
    IsFamilyFree ℱ G ↔ ∀ i, (ℱ i).Free G := .rfl

@[simp] theorem isFamilyFree_unit {F : MixedGraph W} {G : MixedGraph V} :
    IsFamilyFree (fun _ : Unit ↦ F) G ↔ F.Free G :=
  ⟨fun h ↦ h (), fun h _ ↦ h⟩

/-- `IsFamilyFree` is invariant under host mixed-graph isomorphism. -/
theorem Iso.isFamilyFree_iff {V' : Type*} {ℱ : (i : ι) → MixedGraph (U i)} {G : MixedGraph V}
    {G' : MixedGraph V'} (e : G ≃ₘ G') : IsFamilyFree ℱ G ↔ IsFamilyFree ℱ G' :=
  forall_congr' fun i ↦ free_congr_right (F := ℱ i) e

/-- A real coefficient `ρ` is a valid density tradeoff coefficient for a family `ℱ` if
`α(G) + ρ * β(G) ≤ 1 + o(1)` across all `ℱ`-free `n`-vertex mixed graphs `G`. -/
def IsValidFamilyDensityCoeff (ℱ : (i : ι) → MixedGraph (U i)) (ρ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ G : MixedGraph (Fin n),
    IsFamilyFree ℱ G → undirDensity G + ρ * dirDensity G ≤ 1 + ε

lemma isValidFamilyDensityCoeff_def (ℱ : (i : ι) → MixedGraph (U i)) (ρ : ℝ) :
    IsValidFamilyDensityCoeff ℱ ρ =
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ G : MixedGraph (Fin n),
        IsFamilyFree ℱ G → undirDensity G + ρ * dirDensity G ≤ 1 + ε) := rfl

/-- A real coefficient `ρ` is a valid density tradeoff coefficient for a mixed graph `F` if
`α(G) + ρ * β(G) ≤ 1 + o(1)` across all `F`-free `n`-vertex mixed graphs `G`. -/
def IsValidDensityCoeff (F : MixedGraph W) (ρ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ G : MixedGraph (Fin n),
    F.Free G → undirDensity G + ρ * dirDensity G ≤ 1 + ε

lemma isValidDensityCoeff_def (F : MixedGraph W) (ρ : ℝ) :
    IsValidDensityCoeff F ρ =
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ G : MixedGraph (Fin n),
        F.Free G → undirDensity G + ρ * dirDensity G ≤ 1 + ε) := rfl

@[simp] theorem isValidFamilyDensityCoeff_unit (F : MixedGraph W) (ρ : ℝ) :
    IsValidFamilyDensityCoeff (fun _ : Unit ↦ F) ρ ↔ IsValidDensityCoeff F ρ := by
  simp [IsValidFamilyDensityCoeff, IsValidDensityCoeff]

/-- Polymorphic finite-carrier transfer: `IsValidFamilyDensityCoeff ℱ ρ` applies uniformly to all
finite vertex types `V` with sufficiently large `Fintype.card V`. -/
theorem IsValidFamilyDensityCoeff.eventually_fintype {ℱ : (i : ι) → MixedGraph (U i)} {ρ : ℝ}
    (h : IsValidFamilyDensityCoeff ℱ ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (T : Type*) [Fintype T], N ≤ Fintype.card T → ∀ G : MixedGraph T,
      IsFamilyFree ℱ G → undirDensity G + ρ * dirDensity G ≤ 1 + ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h ε hε)
  refine ⟨N, fun T _ hcard G hfree ↦ ?_⟩
  let eT : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  let G' : MixedGraph (Fin (Fintype.card T)) :=
    { undir := G.undir.comap eT.symm
      dir := ⟨fun x y ↦ G.dir.Adj (eT.symm x) (eT.symm y)⟩
      isOriented_dir := fun _ _ h₁ h₂ ↦ G.dir_asymm h₁ h₂
      disjoint_undir_dir := fun _ _ h₁ h₂ ↦ G.not_dir_adj_of_undir_adj h₁ h₂ }
  let isoG : G ≃ₘ G' :=
    { toEquiv := eT
      map_undir_iff' := by simp [G']
      map_dir_iff' := by simp [G'] }
  rw [Iso.undirDensity_eq isoG, Iso.dirDensity_eq isoG]
  exact hN (Fintype.card T) hcard G' ((Iso.isFamilyFree_iff isoG).mp hfree)

/-- Polymorphic finite-carrier transfer for a single forbidden mixed graph `F`. -/
theorem IsValidDensityCoeff.eventually_fintype {F : MixedGraph W} {ρ : ℝ}
    (h : IsValidDensityCoeff F ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (T : Type*) [Fintype T], N ≤ Fintype.card T → ∀ G : MixedGraph T,
      F.Free G → undirDensity G + ρ * dirDensity G ≤ 1 + ε := by
  simpa using ((isValidFamilyDensityCoeff_unit F ρ).mpr h).eventually_fintype hε

/-- Downward closure of `IsValidFamilyDensityCoeff` (`β(G) ≥ 0`). -/
theorem IsValidFamilyDensityCoeff.mono {ℱ : (i : ι) → MixedGraph (U i)} {ρ₁ ρ₂ : ℝ}
    (h₁₂ : ρ₁ ≤ ρ₂) (h₂ : IsValidFamilyDensityCoeff ℱ ρ₂) :
    IsValidFamilyDensityCoeff ℱ ρ₁ := by
  intro ε hε
  filter_upwards [h₂ ε hε] with n hn G hG
  have hβ : 0 ≤ dirDensity G := dirDensity_nonneg G
  linarith [mul_le_mul_of_nonneg_right h₁₂ hβ, hn G hG]

/-- Downward closure of `IsValidDensityCoeff`. -/
theorem IsValidDensityCoeff.mono {F : MixedGraph W} {ρ₁ ρ₂ : ℝ}
    (h₁₂ : ρ₁ ≤ ρ₂) (h₂ : IsValidDensityCoeff F ρ₂) : IsValidDensityCoeff F ρ₁ :=
  (isValidFamilyDensityCoeff_unit F ρ₁).mp <|
    ((isValidFamilyDensityCoeff_unit F ρ₂).mpr h₂).mono h₁₂

/-- `ρ = 1` is valid for every forbidden family `ℱ` since `α(G) + β(G) ≤ 1`. -/
theorem isValidFamilyDensityCoeff_one (ℱ : (i : ι) → MixedGraph (U i)) :
    IsValidFamilyDensityCoeff ℱ 1 := by
  intro ε hε
  exact Filter.Eventually.of_forall fun n G _ ↦ by
    linarith [undirDensity_add_dirDensity_le_one G]

/-- `ρ = 1` is valid for every mixed graph `F`. -/
theorem isValidDensityCoeff_one (F : MixedGraph W) : IsValidDensityCoeff F 1 :=
  (isValidFamilyDensityCoeff_unit F 1).mp (isValidFamilyDensityCoeff_one _)

/-- Closedness of `{ ρ : ℝ | IsValidFamilyDensityCoeff ℱ ρ }`, using `β(G) ≤ 1`. -/
theorem isValidFamilyDensityCoeff_of_forall_sub {ℱ : (i : ι) → MixedGraph (U i)} {ρ : ℝ}
    (h : ∀ δ > 0, IsValidFamilyDensityCoeff ℱ (ρ - δ)) :
    IsValidFamilyDensityCoeff ℱ ρ := by
  intro ε hε
  filter_upwards [h (ε / 2) (by positivity) (ε / 2) (by positivity)] with n hn G hG
  have hβ₀ : 0 ≤ dirDensity G := dirDensity_nonneg G
  have hβ₁ : dirDensity G ≤ 1 := dirDensity_le_one G
  have hstep := hn G hG
  nlinarith

/-- The set `{ ρ : ℝ | IsValidFamilyDensityCoeff ℱ ρ }` is closed in `ℝ`. -/
theorem isClosed_setOf_isValidFamilyDensityCoeff (ℱ : (i : ι) → MixedGraph (U i)) :
    IsClosed {ρ : ℝ | IsValidFamilyDensityCoeff ℱ ρ} := by
  rw [← closure_subset_iff_isClosed]
  intro ρ hρ
  rw [Metric.mem_closure_iff] at hρ
  refine isValidFamilyDensityCoeff_of_forall_sub fun δ hδ ↦ ?_
  obtain ⟨ρ', hρ', hdist⟩ := hρ δ hδ
  rw [Real.dist_eq] at hdist
  exact hρ'.mono (by linarith [abs_lt.mp hdist])

/-- The set `{ ρ : ℝ | IsValidDensityCoeff F ρ }` is closed in `ℝ`. -/
theorem isClosed_setOf_isValidDensityCoeff (F : MixedGraph W) :
    IsClosed {ρ : ℝ | IsValidDensityCoeff F ρ} := by
  simpa using isClosed_setOf_isValidFamilyDensityCoeff (fun _ : Unit ↦ F)

/-- The **Turán density coefficient** `θ(ℱ) ∈ ℝ≥0∞` of an indexed family `ℱ` of mixed graphs,
defined as the supremum of `(ρ : ℝ≥0)` satisfying `IsValidFamilyDensityCoeff ℱ ρ` (`⊤` when all
real `ρ` are valid, i.e., when `β(G) = o(1)` over `ℱ`-free `G`). -/
noncomputable def familyTuranDensityCoeff (ℱ : (i : ι) → MixedGraph (U i)) : ℝ≥0∞ :=
  ⨆ (ρ : ℝ≥0) (_ : IsValidFamilyDensityCoeff ℱ ρ), (ρ : ℝ≥0∞)

lemma familyTuranDensityCoeff_def (ℱ : (i : ι) → MixedGraph (U i)) :
    familyTuranDensityCoeff ℱ =
      ⨆ (ρ : ℝ≥0) (_ : IsValidFamilyDensityCoeff ℱ ρ), (ρ : ℝ≥0∞) := rfl

/-- Real-valued projection `(θ(ℱ)).toReal` when `θ(ℱ) < ∞`. -/
noncomputable def familyTuranDensityCoeffReal (ℱ : (i : ι) → MixedGraph (U i)) : ℝ :=
  (familyTuranDensityCoeff ℱ).toReal

lemma familyTuranDensityCoeffReal_def (ℱ : (i : ι) → MixedGraph (U i)) :
    familyTuranDensityCoeffReal ℱ = (familyTuranDensityCoeff ℱ).toReal := rfl

/-- The **Turán density coefficient** `θ(F) ∈ ℝ≥0∞` of a mixed graph `F`, defined as the supremum
of `(ρ : ℝ≥0)` satisfying `IsValidDensityCoeff F ρ` (`⊤` when `β(G) = o(1)` over `F`-free `G`). -/
noncomputable def turanDensityCoeff (F : MixedGraph W) : ℝ≥0∞ :=
  ⨆ (ρ : ℝ≥0) (_ : IsValidDensityCoeff F ρ), (ρ : ℝ≥0∞)

lemma turanDensityCoeff_def (F : MixedGraph W) :
    turanDensityCoeff F = ⨆ (ρ : ℝ≥0) (_ : IsValidDensityCoeff F ρ), (ρ : ℝ≥0∞) := rfl

/-- Real-valued projection `(θ(F)).toReal` of `turanDensityCoeff F` when `θ(F) < ∞`. -/
noncomputable def turanDensityCoeffReal (F : MixedGraph W) : ℝ :=
  (turanDensityCoeff F).toReal

lemma turanDensityCoeffReal_def (F : MixedGraph W) :
    turanDensityCoeffReal F = (turanDensityCoeff F).toReal := rfl

@[simp] theorem familyTuranDensityCoeff_unit (F : MixedGraph W) :
    familyTuranDensityCoeff (fun _ : Unit ↦ F) = turanDensityCoeff F := by
  simp [familyTuranDensityCoeff_def, turanDensityCoeff_def]

@[simp] theorem familyTuranDensityCoeffReal_unit (F : MixedGraph W) :
    familyTuranDensityCoeffReal (fun _ : Unit ↦ F) = turanDensityCoeffReal F := by
  simp [familyTuranDensityCoeffReal_def, turanDensityCoeffReal_def]

/-- For every family `ℱ`, `1 ≤ θ(ℱ)`. -/
theorem one_le_familyTuranDensityCoeff (ℱ : (i : ι) → MixedGraph (U i)) :
    1 ≤ familyTuranDensityCoeff ℱ := by
  rw [familyTuranDensityCoeff_def]
  exact le_iSup₂_of_le 1 (by simpa using isValidFamilyDensityCoeff_one ℱ) le_rfl

/-- For every mixed graph `F`, `1 ≤ θ(F)`. -/
theorem one_le_turanDensityCoeff (F : MixedGraph W) : 1 ≤ turanDensityCoeff F := by
  simpa using one_le_familyTuranDensityCoeff (fun _ : Unit ↦ F)

/-- Every valid real coefficient `ρ` satisfies `ENNReal.ofReal ρ ≤ θ(ℱ)`. -/
theorem ofReal_le_familyTuranDensityCoeff {ℱ : (i : ι) → MixedGraph (U i)} {ρ : ℝ}
    (h : IsValidFamilyDensityCoeff ℱ ρ) : ENNReal.ofReal ρ ≤ familyTuranDensityCoeff ℱ := by
  by_cases hρ : 0 ≤ ρ
  · rw [familyTuranDensityCoeff_def, ENNReal.ofReal_eq_coe_nnreal hρ]
    exact le_iSup₂_of_le ⟨ρ, hρ⟩ h le_rfl
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hρ)]
    exact bot_le

/-- Every valid real coefficient `ρ` satisfies `ENNReal.ofReal ρ ≤ θ(F)`. -/
theorem ofReal_le_turanDensityCoeff {F : MixedGraph W} {ρ : ℝ} (h : IsValidDensityCoeff F ρ) :
    ENNReal.ofReal ρ ≤ turanDensityCoeff F := by
  simpa using ofReal_le_familyTuranDensityCoeff ((isValidFamilyDensityCoeff_unit F ρ).mpr h)

/-- `θ(ℱ) = ⊤` if and only if every `ρ : ℝ` is a valid density tradeoff coefficient for `ℱ`. -/
theorem familyTuranDensityCoeff_eq_top_iff_forall (ℱ : (i : ι) → MixedGraph (U i)) :
    familyTuranDensityCoeff ℱ = ⊤ ↔ ∀ ρ : ℝ, IsValidFamilyDensityCoeff ℱ ρ := by
  constructor
  · intro htop ρ
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ρ ≤ m := exists_nat_ge ρ
    rw [familyTuranDensityCoeff_def, iSup_eq_top] at htop
    obtain ⟨r, hr⟩ := htop (m + 1 : ℝ≥0) ENNReal.coe_lt_top
    rw [lt_iSup_iff] at hr
    obtain ⟨hvalid, hlt⟩ := hr
    have hlt' : (m : ℝ) + 1 < r := by exact_mod_cast hlt
    exact hvalid.mono (by linarith)
  · intro h
    by_contra hne
    lift familyTuranDensityCoeff ℱ to ℝ≥0 using hne with r hr
    have hle : ((r + 1 : ℝ≥0) : ℝ≥0∞) ≤ (r : ℝ≥0∞) := by
      rw [hr, familyTuranDensityCoeff_def]
      exact le_iSup₂_of_le (r + 1) (h _) le_rfl
    have hle' : (r : ℝ) + 1 ≤ r := by exact_mod_cast hle
    linarith

/-- `θ(F) = ⊤` if and only if every `ρ : ℝ` satisfies `IsValidDensityCoeff F ρ`. -/
theorem turanDensityCoeff_eq_top_iff_forall (F : MixedGraph W) :
    turanDensityCoeff F = ⊤ ↔ ∀ ρ : ℝ, IsValidDensityCoeff F ρ := by
  simpa using familyTuranDensityCoeff_eq_top_iff_forall (fun _ : Unit ↦ F)

/-- **Characterization of `θ(ℱ) = ∞` via `β(G) = o(1)`**: `familyTuranDensityCoeff ℱ = ⊤` holds if
and only if `β(G) → 0` uniformly across `ℱ`-free `n`-vertex mixed graphs `G`. -/
theorem familyTuranDensityCoeff_eq_top_iff_dirDensity (ℱ : (i : ι) → MixedGraph (U i)) :
    familyTuranDensityCoeff ℱ = ⊤ ↔
      ∀ δ > 0, ∀ᶠ n in atTop, ∀ G : MixedGraph (Fin n),
        IsFamilyFree ℱ G → dirDensity G ≤ δ := by
  rw [familyTuranDensityCoeff_eq_top_iff_forall]
  constructor
  · intro hall δ hδ
    filter_upwards [hall (2 / δ) 1 zero_lt_one] with n hn G hG
    have hmul : (2 / δ) * dirDensity G ≤ 2 := by linarith [hn G hG, undirDensity_nonneg G]
    have hdiv : dirDensity G ≤ 2 / (2 / δ) := (le_div_iff₀' (by positivity)).mpr hmul
    rwa [show 2 / (2 / δ) = δ by field_simp] at hdiv
  · intro hdir ρ ε hε
    by_cases hρ : ρ ≤ 0
    · exact Filter.Eventually.of_forall fun n G _ ↦ by
        nlinarith [undirDensity_le_one G, dirDensity_nonneg G]
    · push Not at hρ
      filter_upwards [hdir (ε / ρ) (by positivity)] with n hn G hG
      have hmul : ρ * dirDensity G ≤ ε := by
        simpa [mul_div_cancel₀ ε hρ.ne'] using mul_le_mul_of_nonneg_left (hn G hG) hρ.le
      linarith [undirDensity_le_one G]

/-- **Characterization of `θ(F) = ∞` via `β(G) = o(1)`**: `turanDensityCoeff F = ⊤` holds if and
only if `β(G) = o(1)` across all `F`-free `n`-vertex mixed graphs `G`. -/
theorem turanDensityCoeff_eq_top_iff_dirDensity (F : MixedGraph W) :
    turanDensityCoeff F = ⊤ ↔
      ∀ δ > 0, ∀ᶠ n in atTop, ∀ G : MixedGraph (Fin n), F.Free G → dirDensity G ≤ δ := by
  simpa using familyTuranDensityCoeff_eq_top_iff_dirDensity (fun _ : Unit ↦ F)

/-- **Maximum achievement of `θ(ℱ)`**: whenever `familyTuranDensityCoeff ℱ ≠ ⊤`,
`familyTuranDensityCoeffReal ℱ` is the greatest valid density tradeoff coefficient for `ℱ`. -/
theorem isGreatest_isValidFamilyDensityCoeff {ℱ : (i : ι) → MixedGraph (U i)}
    (hfin : familyTuranDensityCoeff ℱ ≠ ⊤) :
    IsGreatest {ρ : ℝ | IsValidFamilyDensityCoeff ℱ ρ} (familyTuranDensityCoeffReal ℱ) := by
  have h1real : 1 ≤ familyTuranDensityCoeffReal ℱ :=
    (ENNReal.toReal_le_toReal ENNReal.one_ne_top hfin).mpr (one_le_familyTuranDensityCoeff ℱ)
  have hofReal : ENNReal.ofReal (familyTuranDensityCoeffReal ℱ) = familyTuranDensityCoeff ℱ :=
    ENNReal.ofReal_toReal hfin
  have hub : ∀ ρ : ℝ, IsValidFamilyDensityCoeff ℱ ρ → ρ ≤ familyTuranDensityCoeffReal ℱ := by
    intro ρ hρ
    by_cases hρ0 : 0 ≤ ρ
    · have hle := ofReal_le_familyTuranDensityCoeff hρ
      rw [← hofReal] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hle
    · linarith
  refine ⟨isValidFamilyDensityCoeff_of_forall_sub fun δ hδ ↦ ?_, hub⟩
  by_cases hδ1 : familyTuranDensityCoeffReal ℱ - δ ≤ 0
  · exact (isValidFamilyDensityCoeff_one ℱ).mono (by linarith)
  · push Not at hδ1
    have hlt : ENNReal.ofReal (familyTuranDensityCoeffReal ℱ - δ) < familyTuranDensityCoeff ℱ := by
      rw [← hofReal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    rw [familyTuranDensityCoeff_def, lt_iSup_iff] at hlt
    obtain ⟨r, hr⟩ := hlt
    rw [lt_iSup_iff] at hr
    obtain ⟨hvalid, hlt_r⟩ := hr
    have hnn := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top ENNReal.coe_ne_top).mpr hlt_r.le
    exact hvalid.mono (by simpa [ENNReal.toReal_ofReal hδ1.le] using hnn)

/-- **Maximum achievement of `θ(F)`**: whenever `turanDensityCoeff F ≠ ⊤`,
`turanDensityCoeffReal F` is the greatest real `ρ` satisfying `IsValidDensityCoeff F ρ`. -/
theorem isGreatest_isValidDensityCoeff {F : MixedGraph W} (hfin : turanDensityCoeff F ≠ ⊤) :
    IsGreatest {ρ : ℝ | IsValidDensityCoeff F ρ} (turanDensityCoeffReal F) := by
  simpa using isGreatest_isValidFamilyDensityCoeff (ℱ := fun _ : Unit ↦ F) (by simpa using hfin)

/-- When `familyTuranDensityCoeff ℱ ≠ ⊤`, `1 ≤ familyTuranDensityCoeffReal ℱ`. -/
theorem one_le_familyTuranDensityCoeffReal {ℱ : (i : ι) → MixedGraph (U i)}
    (hfin : familyTuranDensityCoeff ℱ ≠ ⊤) : 1 ≤ familyTuranDensityCoeffReal ℱ :=
  (isGreatest_isValidFamilyDensityCoeff hfin).2 (isValidFamilyDensityCoeff_one ℱ)

/-- When `turanDensityCoeff F ≠ ⊤`, `1 ≤ turanDensityCoeffReal F`. -/
theorem one_le_turanDensityCoeffReal {F : MixedGraph W} (hfin : turanDensityCoeff F ≠ ⊤) :
    1 ≤ turanDensityCoeffReal F :=
  (isGreatest_isValidDensityCoeff hfin).2 (isValidDensityCoeff_one F)

/-- When `familyTuranDensityCoeff ℱ ≠ ⊤`, `familyTuranDensityCoeffReal ℱ` is itself valid. -/
theorem isValidFamilyDensityCoeff_self {ℱ : (i : ι) → MixedGraph (U i)}
    (hfin : familyTuranDensityCoeff ℱ ≠ ⊤) :
    IsValidFamilyDensityCoeff ℱ (familyTuranDensityCoeffReal ℱ) :=
  (isGreatest_isValidFamilyDensityCoeff hfin).1

/-- When `turanDensityCoeff F ≠ ⊤`, `turanDensityCoeffReal F` is itself valid for `F`. -/
theorem isValidDensityCoeff_self {F : MixedGraph W} (hfin : turanDensityCoeff F ≠ ⊤) :
    IsValidDensityCoeff F (turanDensityCoeffReal F) :=
  (isGreatest_isValidDensityCoeff hfin).1

/-- When `familyTuranDensityCoeff ℱ ≠ ⊤`, `ENNReal.ofReal` recovers `familyTuranDensityCoeff ℱ`. -/
theorem ofReal_familyTuranDensityCoeffReal {ℱ : (i : ι) → MixedGraph (U i)}
    (hfin : familyTuranDensityCoeff ℱ ≠ ⊤) :
    ENNReal.ofReal (familyTuranDensityCoeffReal ℱ) = familyTuranDensityCoeff ℱ :=
  ENNReal.ofReal_toReal hfin

/-- When `turanDensityCoeff F ≠ ⊤`, `ENNReal.ofReal` recovers `turanDensityCoeff F`. -/
theorem ofReal_turanDensityCoeffReal {F : MixedGraph W} (hfin : turanDensityCoeff F ≠ ⊤) :
    ENNReal.ofReal (turanDensityCoeffReal F) = turanDensityCoeff F :=
  ENNReal.ofReal_toReal hfin

/-- If `ρ > familyTuranDensityCoeffReal ℱ` (with `θ(ℱ) ≠ ⊤`), then `ρ` is NOT a valid density
tradeoff coefficient for `ℱ`. -/
theorem not_isValidFamilyDensityCoeff_of_lt {ℱ : (i : ι) → MixedGraph (U i)}
    (hfin : familyTuranDensityCoeff ℱ ≠ ⊤) {ρ : ℝ}
    (hρ : familyTuranDensityCoeffReal ℱ < ρ) : ¬ IsValidFamilyDensityCoeff ℱ ρ :=
  fun hval ↦ not_le_of_gt hρ ((isGreatest_isValidFamilyDensityCoeff hfin).2 hval)

/-- If `ρ > turanDensityCoeffReal F` (with `θ(F) ≠ ⊤`), then `ρ` is NOT valid for `F`. -/
theorem not_isValidDensityCoeff_of_lt {F : MixedGraph W} (hfin : turanDensityCoeff F ≠ ⊤) {ρ : ℝ}
    (hρ : turanDensityCoeffReal F < ρ) : ¬ IsValidDensityCoeff F ρ :=
  fun hval ↦ not_le_of_gt hρ ((isGreatest_isValidDensityCoeff hfin).2 hval)

/-- Antitonicity of `turanDensityCoeff`: `F₁ ⊑ₘ F₂` implies `θ(F₂) ≤ θ(F₁)`. -/
theorem IsContained.turanDensityCoeff_le {F₁ : MixedGraph W} {F₂ : MixedGraph V}
    (h : F₁ ⊑ₘ F₂) : turanDensityCoeff F₂ ≤ turanDensityCoeff F₁ := by
  rw [turanDensityCoeff_def, turanDensityCoeff_def]
  refine iSup₂_mono' fun r hr ↦ ⟨r, fun ε hε ↦ ?_, le_rfl⟩
  filter_upwards [hr ε hε] with n hn G hG
  exact hn G (hG.mono_left h)

/-- Mixed-graph isomorphisms preserve `turanDensityCoeff`. -/
theorem Iso.turanDensityCoeff_eq {F₁ : MixedGraph W} {F₂ : MixedGraph V} (e : F₁ ≃ₘ F₂) :
    turanDensityCoeff F₁ = turanDensityCoeff F₂ :=
  le_antisymm (IsContained.turanDensityCoeff_le e.symm.isContained)
    (IsContained.turanDensityCoeff_le e.isContained)

/-- Arc reversal preserves `turanDensityCoeff`: `θ(F.reverse) = θ(F)`. -/
@[simp] theorem turanDensityCoeff_reverse (F : MixedGraph W) :
    turanDensityCoeff F.reverse = turanDensityCoeff F := by
  have hiff : ∀ ρ : ℝ, IsValidDensityCoeff F.reverse ρ ↔ IsValidDensityCoeff F ρ := fun ρ ↦
    ⟨fun h ε hε ↦ by
      filter_upwards [h ε hε] with n hn G hG
      simpa using hn G.reverse ((free_reverse_iff (F := F) (G := G)).mpr hG),
     fun h ε hε ↦ by
      filter_upwards [h ε hε] with n hn G hG
      have hG' : F.Free G.reverse := by
        simpa using (free_reverse_iff (F := F.reverse) (G := G)).mpr hG
      simpa using hn G.reverse hG'⟩
  simp [turanDensityCoeff_def, hiff]

@[simp] theorem turanDensityCoeffReal_reverse (F : MixedGraph W) :
    turanDensityCoeffReal F.reverse = turanDensityCoeffReal F := by
  simp [turanDensityCoeffReal_def]

end TuranDensityCoeff

section ObservationTwoOneAndLimsup
variable {ι : Type*} {U : ι → Type*} {W : Type*}

private lemma isBoundedUnder_weightedDensity {v : ℕ → ℕ}
    (G : (k : ℕ) → MixedGraph (Fin (v k))) (ρ : ℝ) :
    IsBoundedUnder (· ≤ ·) atTop (fun k ↦ undirDensity (G k) + ρ * dirDensity (G k)) := by
  refine isBoundedUnder_of ⟨1 + |ρ|, fun k ↦ ?_⟩
  have hmul : ρ * dirDensity (G k) ≤ |ρ| * 1 :=
    (mul_le_mul_of_nonneg_right (le_abs_self ρ) (dirDensity_nonneg (G k))).trans
      (mul_le_mul_of_nonneg_left (dirDensity_le_one (G k)) (abs_nonneg ρ))
  linarith [undirDensity_le_one (G k)]

private lemma isCoboundedUnder_weightedDensity {v : ℕ → ℕ}
    (G : (k : ℕ) → MixedGraph (Fin (v k))) (ρ : ℝ) :
    IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ undirDensity (G k) + ρ * dirDensity (G k)) := by
  refine isCoboundedUnder_le_of_le atTop (x := -|ρ|) fun k ↦ ?_
  have h1 : -|ρ| * 1 ≤ -|ρ| * dirDensity (G k) := by
    nlinarith [abs_nonneg ρ, dirDensity_le_one (G k)]
  have h2 := mul_le_mul_of_nonneg_right (neg_abs_le ρ) (dirDensity_nonneg (G k))
  linarith [undirDensity_nonneg (G k)]

/-- **Existence of a maximum tradeoff coefficient along a dense sequence**: for any sequence `G_k`
of finite mixed graphs satisfying `β(G_k) ≥ ε > 0` for all `k`, there exists a greatest `ρ ∈ ℝ` such
that `limsup_{k → ∞} (α(G_k) + ρ * β(G_k)) ≤ 1`. -/
theorem exists_isGreatest_limsup_le_one {v : ℕ → ℕ} (G : (k : ℕ) → MixedGraph (Fin (v k)))
    {ε : ℝ} (hε : 0 < ε) (hβ : ∀ k, ε ≤ dirDensity (G k)) :
    ∃ ρ_max : ℝ,
      IsGreatest
        {ρ : ℝ | limsup (fun k ↦ undirDensity (G k) + ρ * dirDensity (G k)) atTop ≤ 1}
        ρ_max := by
  let S : Set ℝ := {ρ : ℝ | limsup (fun k ↦ undirDensity (G k) + ρ * dirDensity (G k)) atTop ≤ 1}
  have h1 : (1 : ℝ) ∈ S := by
    change limsup (fun k ↦ undirDensity (G k) + (1 : ℝ) * dirDensity (G k)) atTop ≤ 1
    refine limsup_le_of_le (isCoboundedUnder_weightedDensity G 1)
      (Filter.Eventually.of_forall fun k ↦ ?_)
    linarith [undirDensity_add_dirDensity_le_one (G k)]
  have hbdd : BddAbove S := by
    refine ⟨1 / ε, fun ρ hρ ↦ ?_⟩
    by_cases hρ0 : ρ ≤ 0
    · linarith [div_pos zero_lt_one hε]
    · push Not at hρ0
      have hle := (limsup_le_iff' (isCoboundedUnder_weightedDensity G ρ)
        (isBoundedUnder_weightedDensity G ρ)).mp hρ
      refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (hle (1 + ε * δ / 2) (by linarith [mul_pos hε hδ]))
      have hmul : ρ * ε ≤ 1 + ε * δ / 2 :=
        (mul_le_mul_of_nonneg_left (hβ N) hρ0.le).trans
          ((le_add_of_nonneg_left (undirDensity_nonneg (G N))).trans (hN N le_rfl))
      have hdiv : ρ ≤ (1 + ε * δ / 2) / ε := (le_div_iff₀ hε).mpr hmul
      linarith [show (1 + ε * δ / 2) / ε = 1 / ε + δ / 2 by field_simp]
  have hclosed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro ρ hρ
    rw [Metric.mem_closure_iff] at hρ
    change limsup (fun k ↦ undirDensity (G k) + ρ * dirDensity (G k)) atTop ≤ 1
    rw [limsup_le_iff' (isCoboundedUnder_weightedDensity G ρ)
      (isBoundedUnder_weightedDensity G ρ)]
    intro y hy
    let η : ℝ := (y - 1) / 2
    have hη : 0 < η := by dsimp [η]; linarith
    obtain ⟨ρ', hρ', hdist⟩ := hρ η hη
    rw [Real.dist_eq] at hdist
    filter_upwards [(limsup_le_iff' (isCoboundedUnder_weightedDensity G ρ')
      (isBoundedUnder_weightedDensity G ρ')).mp hρ' (1 + η) (by linarith)] with k hk
    have hdiff : (ρ - ρ') * dirDensity (G k) ≤ η * 1 :=
      (mul_le_mul_of_nonneg_right (le_of_lt (abs_lt.mp hdist).2) (dirDensity_nonneg (G k))).trans
        (mul_le_mul_of_nonneg_left (dirDensity_le_one (G k)) hη.le)
    linarith [show 1 + η + η = y by dsimp [η]; ring]
  exact ⟨sSup S, hclosed.csSup_mem ⟨1, h1⟩ hbdd, fun _ hx ↦ le_csSup hbdd hx⟩

private noncomputable def strictSubseq {P : ℕ → Prop}
    (hstep : ∀ m : ℕ, ∃ n > m, P n) : ℕ → ℕ
  | 0 => Classical.choose (hstep 0)
  | k + 1 => Classical.choose (hstep (strictSubseq hstep k))

private lemma strictSubseq_spec {P : ℕ → Prop} (hstep : ∀ m : ℕ, ∃ n > m, P n) :
    StrictMono (strictSubseq hstep) ∧ ∀ k, P (strictSubseq hstep k) := by
  refine ⟨strictMono_nat_of_lt_succ fun k ↦ (Classical.choose_spec (hstep _)).1, fun k ↦ ?_⟩
  cases k <;> exact (Classical.choose_spec (hstep _)).2

/-- **Sequential `limsup` characterization of `IsValidFamilyDensityCoeff`**:
`IsValidFamilyDensityCoeff ℱ ρ` holds if and only if every sequence of `ℱ`-free mixed graphs with
strictly increasing vertex counts satisfies `limsup_{k → ∞} w_ρ(G_k) / ((v k).choose 2) ≤ 1`. -/
theorem isValidFamilyDensityCoeff_iff_limsup_le_one (ℱ : (i : ι) → MixedGraph (U i)) (ρ : ℝ) :
    IsValidFamilyDensityCoeff ℱ ρ ↔
      ∀ (v : ℕ → ℕ), StrictMono v → ∀ G : (k : ℕ) → MixedGraph (Fin (v k)),
        (∀ k, IsFamilyFree ℱ (G k)) →
          limsup (fun k ↦ weightedDensity ρ (G k)) atTop ≤ 1 := by
  constructor
  · intro h v hv G hG
    simp_rw [weightedDensity_eq]
    rw [limsup_le_iff' (isCoboundedUnder_weightedDensity G ρ)
      (isBoundedUnder_weightedDensity G ρ)]
    intro y hy
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h (y - 1) (by linarith))
    filter_upwards [eventually_ge_atTop N] with k hk
    simpa using hN (v k) (le_trans hk (hv.id_le k)) (G k) (hG k)
  · contrapose!
    intro hnot
    rw [isValidFamilyDensityCoeff_def] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    rw [frequently_atTop] at hfreq
    have hstep : ∀ m : ℕ, ∃ n > m, ∃ G : MixedGraph (Fin n),
        IsFamilyFree ℱ G ∧ 1 + ε < undirDensity G + ρ * dirDensity G := by
      intro m
      obtain ⟨n, hnm, G, hfree, hgt⟩ := hfreq (m + 1)
      exact ⟨n, by omega, G, hfree, hgt⟩
    obtain ⟨hv_mono, hvP⟩ := strictSubseq_spec hstep
    let v : ℕ → ℕ := strictSubseq hstep
    let G : (k : ℕ) → MixedGraph (Fin (v k)) := fun k ↦ Classical.choose (hvP k)
    have hG_spec : ∀ k, IsFamilyFree ℱ (G k) ∧
        1 + ε < undirDensity (G k) + ρ * dirDensity (G k) :=
      fun k ↦ Classical.choose_spec (hvP k)
    refine ⟨v, hv_mono, G, fun k ↦ (hG_spec k).1, ?_⟩
    simp_rw [weightedDensity_eq]
    have hfreq' : ∃ᶠ k in atTop, 1 + ε ≤ undirDensity (G k) + ρ * dirDensity (G k) :=
      (Filter.Eventually.of_forall fun k ↦ (hG_spec k).2.le).frequently
    have hge : 1 + ε ≤ limsup (fun k ↦ undirDensity (G k) + ρ * dirDensity (G k)) atTop :=
      le_limsup_of_frequently_le hfreq' (isBoundedUnder_weightedDensity G ρ)
    linarith

/-- **Sequential `limsup` characterization of `IsValidDensityCoeff`**: `IsValidDensityCoeff F ρ`
holds if and only if for every sequence of `F`-free mixed graphs `G_k` on strictly increasing vertex
counts `v k`, `limsup_{k → ∞} w_ρ(G_k) / ((v k).choose 2) ≤ 1`. -/
theorem isValidDensityCoeff_iff_limsup_le_one (F : MixedGraph W) (ρ : ℝ) :
    IsValidDensityCoeff F ρ ↔
      ∀ (v : ℕ → ℕ), StrictMono v → ∀ G : (k : ℕ) → MixedGraph (Fin (v k)),
        (∀ k, F.Free (G k)) →
          limsup (fun k ↦ weightedDensity ρ (G k)) atTop ≤ 1 := by
  simpa using isValidFamilyDensityCoeff_iff_limsup_le_one (fun _ : Unit ↦ F) ρ

/-- Non-vacuity witness (`θ = ∞` case): on `empty (Fin 1)`, no mixed graph on `n ≥ 1` vertices is
`empty (Fin 1)`-free, so `turanDensityCoeff (empty (Fin 1)) = ⊤`. -/
theorem turanDensityCoeff_empty_fin_one : turanDensityCoeff (empty (Fin 1)) = ⊤ := by
  rw [turanDensityCoeff_eq_top_iff_dirDensity]
  intro δ hδ
  filter_upwards [eventually_ge_atTop 1] with n hn G hfree
  exfalso
  apply hfree
  exact isContained_iff_exists_injective.mpr
    ⟨fun _ ↦ ⟨0, hn⟩, fun a b _ ↦ Subsingleton.elim a b,
      fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim⟩

private lemma choose_two_pos_of_two_le' {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < (n.choose 2 : ℝ) :=
  Nat.cast_pos.mpr (Nat.choose_pos hn)

/-- Non-vacuity and non-tautology witness (`θ < ∞` case): `dirPathTwoFinThree` is free in every
`dirCompleteBipartite t t` (`β → 1/2`), so `turanDensityCoeff dirPathTwoFinThree ≠ ⊤`. -/
theorem turanDensityCoeff_dirPathTwoFinThree_ne_top :
    turanDensityCoeff dirPathTwoFinThree ≠ ⊤ := by
  rw [ne_eq, turanDensityCoeff_eq_top_iff_forall]
  push Not
  refine ⟨5, fun h5 ↦ ?_⟩
  obtain ⟨N, hN⟩ := h5.eventually_fintype (ε := 1 / 2) (by norm_num)
  let t : ℕ := max N 2
  have ht2 : 2 ≤ t := le_max_right N 2
  have hcard : N ≤ Fintype.card (Fin t ⊕ Fin t) := by
    rw [Fintype.card_sum, Fintype.card_fin]; have := le_max_left N 2; omega
  have hbound := hN (Fin t ⊕ Fin t) hcard (dirCompleteBipartite t t)
    (not_isContained_dirCompleteBipartite_dirPathTwoFinThree t)
  have hcard_eq : Fintype.card (Fin t ⊕ Fin t) = 2 * t := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have hchoose_pos : (0 : ℝ) < ((2 * t).choose 2 : ℝ) := choose_two_pos_of_two_le' (by omega)
  have hβ : dirDensity (dirCompleteBipartite t t) = (t ^ 2 : ℝ) / ((2 * t).choose 2 : ℝ) := by
    rw [dirDensity_def, dirEdgeCount_dirCompleteBipartite, hcard_eq]; push_cast; ring
  have hα : undirDensity (dirCompleteBipartite t t) = 0 := by
    rw [undirDensity_def, undirEdgeCount_dirCompleteBipartite, Nat.cast_zero, zero_div]
  rw [hα, hβ, zero_add] at hbound
  have hchoose_le : ((2 * t).choose 2 : ℝ) ≤ 2 * (t : ℝ) ^ 2 := by
    have hnat : 2 * (2 * t).choose 2 ≤ 4 * t ^ 2 := by
      rw [Nat.choose_two_right]
      have h1 := Nat.mul_div_le (2 * t * (2 * t - 1)) 2
      have h2 : 2 * t * (2 * t - 1) ≤ 2 * t * (2 * t) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      nlinarith
    have hreal : (2 : ℝ) * ((2 * t).choose 2 : ℝ) ≤ 4 * (t : ℝ) ^ 2 := by exact_mod_cast hnat
    linarith
  have hmul : 5 * (t : ℝ) ^ 2 ≤ (3 / 2) * ((2 * t).choose 2 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right (show 5 * ((t : ℝ) ^ 2 / ((2 * t).choose 2 : ℝ)) ≤ 3 / 2
      by linarith) hchoose_pos.le
    rwa [show 5 * ((t : ℝ) ^ 2 / ((2 * t).choose 2 : ℝ)) * ((2 * t).choose 2 : ℝ) =
      5 * (t : ℝ) ^ 2 by field_simp] at h1
  have htpos : (0 : ℝ) < (t : ℝ) ^ 2 := by
    have : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    positivity
  nlinarith

end ObservationTwoOneAndLimsup

end Papers.arxiv_2210_12888
