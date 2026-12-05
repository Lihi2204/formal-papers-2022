module

/- Source paper attribution (adapted work):
Mark Holmes and Thomas S. Salisbury, "Percolation of terraces, and enhancements for the orthant
model", Transactions of the American Mathematical Society, Series B (2025), arXiv:2208.13115,
https://arxiv.org/abs/2208.13115, https://doi.org/10.1090/btran/220.
Copyright © 2022–2025 Mark Holmes and Thomas S. Salisbury.
Source licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranty (see Section 5
of CC BY 4.0). This Lean 4 file is an AI-generated formalization adapted from the source preprint.
No endorsement by the authors is implied. -/

public import PaperLib.Probability.Percolation.BernoulliProduct
public import PaperLib.Probability.Percolation.InhomogeneousRusso
public import Mathlib.Data.EReal.Operations

import PaperLib.Combinatorics.Grid.IntLattice

/-!
# Orthant and Half-Orthant Degenerate Random Environments on $\mathbb{Z}^d$

This module formalizes the two-environment degenerate random environment model on $\mathbb{Z}^d$
(`Fin d → ℤ`) over the canonical Bernoulli product configuration space
`Papers.«arxiv-2208.13115».SiteConfig d := (Fin d → ℤ) → Bool` equipped with
`ProbabilityTheory.bernoulliHomMeasure` and `ProbabilityTheory.bernoulliProdMeasure`.

## Main declarations

- `Papers.«arxiv-2208.13115».posDirs`, `Papers.«arxiv-2208.13115».negDirs`,
  `Papers.«arxiv-2208.13115».allDirs`: step direction sets $\mathcal{E}_+(d)$, $\mathcal{E}_-(d)$,
  and $\mathcal{E}(d)$.
- `Papers.«arxiv-2208.13115».SiteConfig`, `Papers.«arxiv-2208.13115».omega1`,
  `Papers.«arxiv-2208.13115».omega0`: canonical site configuration space and its
  $\Omega_1 / \Omega_0$ partition.
- `Papers.«arxiv-2208.13115».envStep`, `Papers.«arxiv-2208.13115».envStepIn`,
  `Papers.«arxiv-2208.13115».envCluster`, `Papers.«arxiv-2208.13115».envClusterIn`,
  `Papers.«arxiv-2208.13115».halfOrthantCluster`, `Papers.«arxiv-2208.13115».halfOrthantClusterIn`,
  `Papers.«arxiv-2208.13115».orthantCluster`: directed steps and forward clusters (global and
  region-restricted).
- `Papers.«arxiv-2208.13115».upperClosure_orthantCluster_eq_halfOrthantCluster`:
  deterministic identity $(\mathcal{C}_x^{\mathrm{orthant}})_+ = \mathcal{C}_x^{\mathrm{half}}$.
- `Papers.«arxiv-2208.13115».infLineCoord`: line-infimum coordinate $L_x^{(i)}$ valued in `EReal`.
- `Papers.«arxiv-2208.13115».halfOrthantProb`, `Papers.«arxiv-2208.13115».halfOrthantFullEvent`,
  `Papers.«arxiv-2208.13115».halfOrthantPc`, `Papers.«arxiv-2208.13115».orthantFullUpperEvent`:
  Bernoulli product law, full-cluster event, and critical point $p_c(d)$.
- `Papers.«arxiv-2208.13115».IsPivotalFor`, `Papers.«arxiv-2208.13115».boxFinset`,
  `Papers.«arxiv-2208.13115».isUpperSet_disjoint_halfOrthantClusterIn_Iic`,
  `Papers.«arxiv-2208.13115».dependsOn_disjoint_halfOrthantClusterIn_Iic`:
  box non-connection upper-set/cylinder properties and pivotality.
- `Papers.«arxiv-2208.13115».wnPath`, `Papers.«arxiv-2208.13115».sePath`,
  `Papers.«arxiv-2208.13115».ae_exists_add_axis_mem_orthantCluster`,
  `Papers.«arxiv-2208.13115».ae_exists_add_axis_mem_halfOrthantCluster`:
  Wn/Se paths and almost-sure axis-line reachability for $p \in (0, 1)$.

## Source correspondence

- `Enhancements_Final.tex` (arXiv:2208.13115):
  - `\label{exa:orthant}`: `Papers.«arxiv-2208.13115».orthantStep`,
    `Papers.«arxiv-2208.13115».orthantCluster`.
  - `\label{exa:horthant}`: `Papers.«arxiv-2208.13115».halfOrthantStep`,
    `Papers.«arxiv-2208.13115».halfOrthantCluster`,
    `Papers.«arxiv-2208.13115».halfOrthantClusterIn`,
    `Papers.«arxiv-2208.13115».halfOrthantProb`, `Papers.«arxiv-2208.13115».halfOrthantPc`.
  - `\label{NWpaths}`: `Papers.«arxiv-2208.13115».wnPath`, `Papers.«arxiv-2208.13115».sePath`,
    `Papers.«arxiv-2208.13115».ae_exists_add_axis_mem_orthantCluster`,
    `Papers.«arxiv-2208.13115».ae_exists_add_axis_mem_halfOrthantCluster`.
  - `\label{lem:increasingevent}`:
    `Papers.«arxiv-2208.13115».isUpperSet_disjoint_halfOrthantClusterIn_Iic`,
    `Papers.«arxiv-2208.13115».dependsOn_disjoint_halfOrthantClusterIn_Iic`,
    `Papers.«arxiv-2208.13115».isPivotalFor_iff_mem_pivotalSet`.
-/

@[expose] public section

namespace Papers.arxiv_2208_13115

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

/-! ### Direction sets and site configurations -/

section DirectionSetsAndConfig

/-- Positive canonical basis directions $\mathcal{E}_+(d) = \{+e_i : i \in \mathrm{Fin}\,d\}$. -/
def posDirs (d : ℕ) : Set (Fin d → ℤ) := {v | ∃ i : Fin d, v = Pi.single i 1}
theorem posDirs_def (d : ℕ) : posDirs d = {v | ∃ i : Fin d, v = Pi.single i 1} := rfl
@[simp, grind =] theorem mem_posDirs {d : ℕ} {v : Fin d → ℤ} :
    v ∈ posDirs d ↔ ∃ i : Fin d, v = Pi.single i 1 := Iff.rfl

/-- Negative canonical basis directions $\mathcal{E}_-(d) = \{-e_i : i \in \mathrm{Fin}\,d\}$. -/
def negDirs (d : ℕ) : Set (Fin d → ℤ) := {v | ∃ i : Fin d, v = -Pi.single i 1}
theorem negDirs_def (d : ℕ) : negDirs d = {v | ∃ i : Fin d, v = -Pi.single i 1} := rfl
@[simp, grind =] theorem mem_negDirs {d : ℕ} {v : Fin d → ℤ} :
    v ∈ negDirs d ↔ ∃ i : Fin d, v = -Pi.single i 1 := Iff.rfl

/-- All nearest-neighbor directions $\mathcal{E}(d) = \mathcal{E}_+(d) \cup \mathcal{E}_-(d)$. -/
def allDirs (d : ℕ) : Set (Fin d → ℤ) := posDirs d ∪ negDirs d
theorem allDirs_def (d : ℕ) : allDirs d = posDirs d ∪ negDirs d := rfl
@[simp, grind =] theorem mem_allDirs {d : ℕ} {v : Fin d → ℤ} :
    v ∈ allDirs d ↔ v ∈ posDirs d ∨ v ∈ negDirs d := Iff.rfl

theorem posDirs_subset_allDirs (d : ℕ) : posDirs d ⊆ allDirs d := Set.subset_union_left
theorem negDirs_subset_allDirs (d : ℕ) : negDirs d ⊆ allDirs d := Set.subset_union_right
theorem single_mem_posDirs {d : ℕ} (i : Fin d) : Pi.single i (1 : ℤ) ∈ posDirs d := ⟨i, rfl⟩
theorem neg_single_mem_negDirs {d : ℕ} (i : Fin d) : -Pi.single i (1 : ℤ) ∈ negDirs d := ⟨i, rfl⟩

/-- `posDirs d` and `negDirs d` are disjoint. -/
theorem disjoint_posDirs_negDirs (d : ℕ) : Disjoint (posDirs d) (negDirs d) := by
  rw [Set.disjoint_left]; rintro v ⟨i, rfl⟩ ⟨j, hj⟩
  have h := congr_fun hj i
  by_cases hij : i = j
  · subst hij; simp at h
  · simp [hij] at h

/-- Canonical Boolean site configuration space on $\mathbb{Z}^d$ (`Fin d → ℤ`), where `true`
selects environment $E$ ($\Omega_1$) and `false` selects environment $F$ ($\Omega_0$). -/
abbrev SiteConfig (d : ℕ) : Type := (Fin d → ℤ) → Bool

/-- Set $\Omega_1(\omega) = \{x \in \mathbb{Z}^d : \omega(x) = \mathrm{true}\}$. -/
def omega1 {d : ℕ} (ω : SiteConfig d) : Set (Fin d → ℤ) := {x | ω x = true}
theorem omega1_def {d : ℕ} (ω : SiteConfig d) : omega1 ω = {x | ω x = true} := rfl
@[simp, grind =] theorem mem_omega1 {d : ℕ} {ω : SiteConfig d} {x : Fin d → ℤ} :
    x ∈ omega1 ω ↔ ω x = true := Iff.rfl

/-- Set $\Omega_0(\omega) = \{x \in \mathbb{Z}^d : \omega(x) = \mathrm{false}\}$. -/
def omega0 {d : ℕ} (ω : SiteConfig d) : Set (Fin d → ℤ) := {x | ω x = false}
theorem omega0_def {d : ℕ} (ω : SiteConfig d) : omega0 ω = {x | ω x = false} := rfl
@[simp, grind =] theorem mem_omega0 {d : ℕ} {ω : SiteConfig d} {x : Fin d → ℤ} :
    x ∈ omega0 ω ↔ ω x = false := Iff.rfl

theorem omega0_eq_compl_omega1 {d : ℕ} (ω : SiteConfig d) : omega0 ω = (omega1 ω)ᶜ := by ext x; simp

/-- `omega1` is monotone in the site configuration $\omega$. -/
theorem omega1_mono {d : ℕ} {ω₁ ω₂ : SiteConfig d} (h : ω₁ ≤ ω₂) : omega1 ω₁ ⊆ omega1 ω₂ := by
  intro x hx; have hle := h x
  cases h1 : ω₁ x <;> cases h2 : ω₂ x <;> simp_all [Bool.le_iff_imp]

end DirectionSetsAndConfig

/-! ### Directed steps, forward clusters, and monotonicity -/

section StepsAndClusters

variable {d : ℕ}

/-- Directed one-step transition in the two-environment model $(E, F)$. -/
def envStep (E F : Set (Fin d → ℤ)) (ω : SiteConfig d) (x y : Fin d → ℤ) : Prop :=
  y - x ∈ if ω x then E else F
theorem envStep_def (E F : Set (Fin d → ℤ)) (ω : SiteConfig d) (x y : Fin d → ℤ) :
    envStep E F ω x y ↔ y - x ∈ if ω x then E else F := Iff.rfl

/-- Region-restricted directed one-step transition in $(E, F)$. -/
def envStepIn (E F R : Set (Fin d → ℤ)) (ω : SiteConfig d) (x y : Fin d → ℤ) : Prop :=
  x ∈ R ∧ y ∈ R ∧ envStep E F ω x y
theorem envStepIn_def (E F R : Set (Fin d → ℤ)) (ω : SiteConfig d) (x y : Fin d → ℤ) :
    envStepIn E F R ω x y ↔ x ∈ R ∧ y ∈ R ∧ envStep E F ω x y := Iff.rfl

/-- Forward cluster $\mathcal{C}_x(\omega)$ of $x \in \mathbb{Z}^d$ in $(E, F)$. -/
def envCluster (E F : Set (Fin d → ℤ)) (ω : SiteConfig d) (x : Fin d → ℤ) : Set (Fin d → ℤ) :=
  {y | Relation.ReflTransGen (envStep E F ω) x y}
theorem envCluster_def (E F : Set (Fin d → ℤ)) (ω : SiteConfig d) (x : Fin d → ℤ) :
    envCluster E F ω x = {y | Relation.ReflTransGen (envStep E F ω) x y} := rfl
@[simp, grind =] theorem mem_envCluster {E F : Set (Fin d → ℤ)} {ω : SiteConfig d}
    {x y : Fin d → ℤ} : y ∈ envCluster E F ω x ↔ Relation.ReflTransGen (envStep E F ω) x y :=
  Iff.rfl

/-- Region-restricted forward cluster $\mathcal{C}_x^R(\omega)$ of $x$ in $(E, F)$. -/
def envClusterIn (E F R : Set (Fin d → ℤ)) (ω : SiteConfig d) (x : Fin d → ℤ) : Set (Fin d → ℤ) :=
  {y | Relation.ReflTransGen (envStepIn E F R ω) x y}
theorem envClusterIn_def (E F R : Set (Fin d → ℤ)) (ω : SiteConfig d) (x : Fin d → ℤ) :
    envClusterIn E F R ω x = {y | Relation.ReflTransGen (envStepIn E F R ω) x y} := rfl
@[simp, grind =] theorem mem_envClusterIn {E F R : Set (Fin d → ℤ)} {ω : SiteConfig d}
    {x y : Fin d → ℤ} :
    y ∈ envClusterIn E F R ω x ↔ Relation.ReflTransGen (envStepIn E F R ω) x y := Iff.rfl

theorem self_mem_envCluster (E F : Set (Fin d → ℤ)) (ω : SiteConfig d) (x : Fin d → ℤ) :
    x ∈ envCluster E F ω x := Relation.ReflTransGen.refl
theorem self_mem_envClusterIn (E F R : Set (Fin d → ℤ)) (ω : SiteConfig d) (x : Fin d → ℤ) :
    x ∈ envClusterIn E F R ω x := Relation.ReflTransGen.refl
theorem envCluster_trans {E F : Set (Fin d → ℤ)} {ω : SiteConfig d} {x y z : Fin d → ℤ}
    (hxy : y ∈ envCluster E F ω x) (hyz : z ∈ envCluster E F ω y) :
    z ∈ envCluster E F ω x := hxy.trans hyz
theorem envClusterIn_trans {E F R : Set (Fin d → ℤ)} {ω : SiteConfig d} {x y z : Fin d → ℤ}
    (hxy : y ∈ envClusterIn E F R ω x) (hyz : z ∈ envClusterIn E F R ω y) :
    z ∈ envClusterIn E F R ω x := hxy.trans hyz

/-- Forward clusters are monotone in both direction sets $E$ and $F$. -/
theorem envCluster_mono_dirs {E₁ E₂ F₁ F₂ : Set (Fin d → ℤ)} (hE : E₁ ⊆ E₂) (hF : F₁ ⊆ F₂)
    (ω : SiteConfig d) (x : Fin d → ℤ) : envCluster E₁ F₁ ω x ⊆ envCluster E₂ F₂ ω x :=
  fun y hy ↦ Relation.ReflTransGen.mono (fun u v (huv : envStep E₁ F₁ ω u v) ↦ by
    rw [envStep_def] at huv ⊢; cases h : ω u <;> simp_all [Set.subset_def]) x y hy

/-- Region-restricted forward clusters are monotone in $E$, $F$, and the region $R$. -/
theorem envClusterIn_mono {E₁ E₂ F₁ F₂ R₁ R₂ : Set (Fin d → ℤ)} (hE : E₁ ⊆ E₂) (hF : F₁ ⊆ F₂)
    (hR : R₁ ⊆ R₂) (ω : SiteConfig d) (x : Fin d → ℤ) :
    envClusterIn E₁ F₁ R₁ ω x ⊆ envClusterIn E₂ F₂ R₂ ω x :=
  fun y hy ↦ Relation.ReflTransGen.mono (fun u v (huv : envStepIn E₁ F₁ R₁ ω u v) ↦ by
    refine ⟨hR huv.1, hR huv.2.1, ?_⟩; have hstep := huv.2.2; rw [envStep_def] at hstep ⊢
    cases h : ω u <;> simp_all [Set.subset_def]) x y hy

/-- Region-restricted clusters are contained in the global cluster. -/
theorem envClusterIn_subset_envCluster (E F R : Set (Fin d → ℤ)) (ω : SiteConfig d)
    (x : Fin d → ℤ) : envClusterIn E F R ω x ⊆ envCluster E F ω x :=
  fun y hy ↦ Relation.ReflTransGen.mono (fun _ _ (h : envStepIn E F R ω _ _) ↦ h.2.2) x y hy

/-- When $x \in R$, `envClusterIn E F R ω x` is contained in $R$. -/
theorem envClusterIn_subset_region {E F R : Set (Fin d → ℤ)} {ω : SiteConfig d} {x : Fin d → ℤ}
    (hx : x ∈ R) : envClusterIn E F R ω x ⊆ R := by
  intro y hy; induction hy with | refl => exact hx | tail _ hstep _ => exact hstep.2.1

/-- When $E \subseteq F$, `envCluster E F` is antitone in $\omega$. -/
theorem envCluster_antitone_of_subset {E F : Set (Fin d → ℤ)} (hEF : E ⊆ F)
    {ω₁ ω₂ : SiteConfig d} (h : ω₁ ≤ ω₂) (x : Fin d → ℤ) :
    envCluster E F ω₂ x ⊆ envCluster E F ω₁ x :=
  fun y hy ↦ Relation.ReflTransGen.mono (fun u v (huv : envStep E F ω₂ u v) ↦ by
    rw [envStep_def] at huv ⊢; have hu := h u
    cases h1 : ω₁ u <;> cases h2 : ω₂ u <;> simp_all [Bool.le_iff_imp, Set.subset_def]) x y hy

/-- When $E \subseteq F$, `envClusterIn E F R` is antitone in $\omega$. -/
theorem envClusterIn_antitone_of_subset {E F : Set (Fin d → ℤ)} (hEF : E ⊆ F) (R : Set (Fin d → ℤ))
    {ω₁ ω₂ : SiteConfig d} (h : ω₁ ≤ ω₂) (x : Fin d → ℤ) :
    envClusterIn E F R ω₂ x ⊆ envClusterIn E F R ω₁ x :=
  fun y hy ↦ Relation.ReflTransGen.mono (fun u v (huv : envStepIn E F R ω₂ u v) ↦ by
    refine ⟨huv.1, huv.2.1, ?_⟩; have hstep := huv.2.2; rw [envStep_def] at hstep ⊢; have hle := h u
    cases h1 : ω₁ u <;> cases h2 : ω₂ u <;> simp_all [Bool.le_iff_imp, Set.subset_def]) x y hy

/-- Directed step in the half-orthant model ($E = \mathcal{E}_+$, $F = \mathcal{E}$). -/
def halfOrthantStep (ω : SiteConfig d) (x y : Fin d → ℤ) : Prop :=
  envStep (posDirs d) (allDirs d) ω x y
theorem halfOrthantStep_def (ω : SiteConfig d) (x y : Fin d → ℤ) :
    halfOrthantStep ω x y ↔ envStep (posDirs d) (allDirs d) ω x y := Iff.rfl

/-- Region-restricted directed step in the half-orthant model. -/
def halfOrthantStepIn (R : Set (Fin d → ℤ)) (ω : SiteConfig d) (x y : Fin d → ℤ) : Prop :=
  envStepIn (posDirs d) (allDirs d) R ω x y
theorem halfOrthantStepIn_def (R : Set (Fin d → ℤ)) (ω : SiteConfig d) (x y : Fin d → ℤ) :
    halfOrthantStepIn R ω x y ↔ envStepIn (posDirs d) (allDirs d) R ω x y := Iff.rfl

/-- Forward cluster $\mathcal{C}_x(\omega)$ in the half-orthant model. -/
def halfOrthantCluster (ω : SiteConfig d) (x : Fin d → ℤ) : Set (Fin d → ℤ) :=
  envCluster (posDirs d) (allDirs d) ω x
theorem halfOrthantCluster_def (ω : SiteConfig d) (x : Fin d → ℤ) :
    halfOrthantCluster ω x = envCluster (posDirs d) (allDirs d) ω x := rfl

/-- Region-restricted forward cluster $\mathcal{C}_x^R(\omega)$ in the half-orthant model. -/
def halfOrthantClusterIn (R : Set (Fin d → ℤ)) (ω : SiteConfig d) (x : Fin d → ℤ) :
    Set (Fin d → ℤ) := envClusterIn (posDirs d) (allDirs d) R ω x
theorem halfOrthantClusterIn_def (R : Set (Fin d → ℤ)) (ω : SiteConfig d) (x : Fin d → ℤ) :
    halfOrthantClusterIn R ω x = envClusterIn (posDirs d) (allDirs d) R ω x := rfl

/-- Directed step in the orthant model ($E = \mathcal{E}_+$, $F = \mathcal{E}_-$). -/
def orthantStep (ω : SiteConfig d) (x y : Fin d → ℤ) : Prop :=
  envStep (posDirs d) (negDirs d) ω x y
theorem orthantStep_def (ω : SiteConfig d) (x y : Fin d → ℤ) :
    orthantStep ω x y ↔ envStep (posDirs d) (negDirs d) ω x y := Iff.rfl

/-- Forward cluster $\mathcal{C}_x(\omega)$ in the orthant model. -/
def orthantCluster (ω : SiteConfig d) (x : Fin d → ℤ) : Set (Fin d → ℤ) :=
  envCluster (posDirs d) (negDirs d) ω x
theorem orthantCluster_def (ω : SiteConfig d) (x : Fin d → ℤ) :
    orthantCluster ω x = envCluster (posDirs d) (negDirs d) ω x := rfl

theorem self_mem_halfOrthantCluster (ω : SiteConfig d) (x : Fin d → ℤ) :
    x ∈ halfOrthantCluster ω x := self_mem_envCluster _ _ ω x
theorem self_mem_halfOrthantClusterIn (R : Set (Fin d → ℤ)) (ω : SiteConfig d) (x : Fin d → ℤ) :
    x ∈ halfOrthantClusterIn R ω x := self_mem_envClusterIn _ _ R ω x
theorem self_mem_orthantCluster (ω : SiteConfig d) (x : Fin d → ℤ) :
    x ∈ orthantCluster ω x := self_mem_envCluster _ _ ω x

/-- The orthant forward cluster is contained in the half-orthant forward cluster. -/
theorem orthantCluster_subset_halfOrthantCluster (ω : SiteConfig d) (x : Fin d → ℤ) :
    orthantCluster ω x ⊆ halfOrthantCluster ω x :=
  envCluster_mono_dirs Set.Subset.rfl (negDirs_subset_allDirs d) ω x

/-- The half-orthant forward cluster is antitone in $\omega$. -/
theorem halfOrthantCluster_antitone {ω₁ ω₂ : SiteConfig d} (h : ω₁ ≤ ω₂) (x : Fin d → ℤ) :
    halfOrthantCluster ω₂ x ⊆ halfOrthantCluster ω₁ x :=
  envCluster_antitone_of_subset (posDirs_subset_allDirs d) h x

/-- The region-restricted half-orthant cluster is antitone in $\omega$. -/
theorem halfOrthantClusterIn_antitone (R : Set (Fin d → ℤ)) {ω₁ ω₂ : SiteConfig d} (h : ω₁ ≤ ω₂)
    (x : Fin d → ℤ) : halfOrthantClusterIn R ω₂ x ⊆ halfOrthantClusterIn R ω₁ x :=
  envClusterIn_antitone_of_subset (posDirs_subset_allDirs d) R h x

/-- Every positive unit step $y \to y + e_i$ is allowed in the half-orthant model. -/
theorem halfOrthantStep_add_single (ω : SiteConfig d) (y : Fin d → ℤ) (i : Fin d) :
    halfOrthantStep ω y (y + Pi.single i 1) := by
  rw [halfOrthantStep_def, envStep_def, add_sub_cancel_left]
  cases ω y
  · exact posDirs_subset_allDirs d (single_mem_posDirs i)
  · exact single_mem_posDirs i

/-- Positive unit steps in the orthant model are allowed when $\omega(y) = \mathrm{true}$. -/
theorem orthantStep_add_single {ω : SiteConfig d} {y : Fin d → ℤ} (hy : ω y = true) (i : Fin d) :
    orthantStep ω y (y + Pi.single i 1) := by
  rw [orthantStep_def, envStep_def, add_sub_cancel_left, hy]; exact single_mem_posDirs i

/-- Negative unit steps in the orthant model are allowed when $\omega(y) = \mathrm{false}$. -/
theorem orthantStep_sub_single {ω : SiteConfig d} {y : Fin d → ℤ} (hy : ω y = false) (i : Fin d) :
    orthantStep ω y (y - Pi.single i 1) := by
  rw [orthantStep_def, envStep_def, sub_sub_cancel_left, hy]; exact neg_single_mem_negDirs i

/-- Negative unit steps in the half-orthant model are allowed when $\omega(y) = \mathrm{false}$. -/
theorem halfOrthantStep_sub_single {ω : SiteConfig d} {y : Fin d → ℤ} (hy : ω y = false)
    (i : Fin d) : halfOrthantStep ω y (y - Pi.single i 1) := by
  rw [halfOrthantStep_def, envStep_def, sub_sub_cancel_left, hy]
  exact negDirs_subset_allDirs d (neg_single_mem_negDirs i)

/-- A negative unit step in the half-orthant model forces $\omega(y) = \mathrm{false}$. -/
theorem eq_false_of_halfOrthantStep_sub {ω : SiteConfig d} {y z : Fin d → ℤ}
    (hstep : halfOrthantStep ω y z) (hneg : z - y ∈ negDirs d) : ω y = false := by
  rw [halfOrthantStep_def, envStep_def] at hstep
  cases h : ω y
  · rfl
  · rw [h] at hstep; exact False.elim (Set.disjoint_left.mp (disjoint_posDirs_negDirs d) hstep hneg)

/-- Translation equivariance of `envStep`. -/
theorem envStep_translate (E F : Set (Fin d → ℤ)) (ω : SiteConfig d) (t x y : Fin d → ℤ) :
    envStep E F (fun z ↦ ω (z + t)) x y ↔ envStep E F ω (x + t) (y + t) := by simp [envStep_def]

/-- Translation equivariance of `envCluster`. -/
theorem mem_envCluster_translate (E F : Set (Fin d → ℤ)) (ω : SiteConfig d) (t x y : Fin d → ℤ) :
    y ∈ envCluster E F (fun z ↦ ω (z + t)) x ↔ y + t ∈ envCluster E F ω (x + t) := by
  constructor
  · intro h; induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail ((envStep_translate E F ω t _ _).mp hstep)
  · intro h
    have h' : ∀ u v, Relation.ReflTransGen (envStep E F ω) u v →
        Relation.ReflTransGen (envStep E F (fun z ↦ ω (z + t))) (u - t) (v - t) := by
      intro u v huv; induction huv with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        refine ih.tail ?_; rw [envStep_translate, sub_add_cancel, sub_add_cancel]; exact hstep
    simpa [add_sub_cancel_right] using h' (x + t) (y + t) h

private lemma exists_coord_lt_of_le_ne {y z : Fin d → ℤ} (hle : y ≤ z) (hne : y ≠ z) :
    ∃ i : Fin d, y i < z i := by
  by_contra! hall; apply hne; ext i; exact le_antisymm (hle i) (hall i)

private lemma l1Dist_add_single_lt {y z : Fin d → ℤ} {i : Fin d} (hlt : y i < z i) :
    Combinatorics.Grid.intL1Dist (y + Pi.single i (1 : ℤ)) z <
      Combinatorics.Grid.intL1Dist y z := by
  let e : Fin d → ℤ := Pi.single i 1
  have h1 : ∀ j : Fin d, ((y + e) j - z j).natAbs ≤ (y j - z j).natAbs := fun j ↦ by
    by_cases hji : j = i
    · subst hji; have he : (y + e) j = y j + 1 := by simp [e]
      rw [he]; omega
    · have he : (y + e) j = y j := by simp [e, hji]
      rw [he]
  have hlt_i : ((y + e) i - z i).natAbs < (y i - z i).natAbs := by
    have he : (y + e) i = y i + 1 := by simp [e]
    rw [he]; omega
  change Combinatorics.Grid.intL1Dist (y + e) z < Combinatorics.Grid.intL1Dist y z
  simp only [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def, Pi.sub_apply]
  exact Finset.sum_lt_sum (fun j _ ↦ h1 j) ⟨i, Finset.mem_univ i, hlt_i⟩

private lemma add_single_le_of_le_of_lt {y z : Fin d → ℤ} (hle : y ≤ z) {i : Fin d}
    (hlt : y i < z i) : y + Pi.single i (1 : ℤ) ≤ z := fun j ↦ by
  by_cases hji : j = i
  · subst hji; simp only [Pi.add_apply, Pi.single_eq_same]; omega
  · simp [hji, hle j]

/-- Any two points $y \le z$ in $[a, b]$ are connected by positive unit steps inside $[a, b]$. -/
theorem halfOrthantClusterIn_Icc_of_le {a b y z : Fin d → ℤ} (ω : SiteConfig d)
    (hy : y ∈ Set.Icc a b) (hz : z ∈ Set.Icc a b) (hle : y ≤ z) :
    z ∈ halfOrthantClusterIn (Set.Icc a b) ω y := by
  suffices ∀ n : ℕ, ∀ u : Fin d → ℤ, u ∈ Set.Icc a b → u ≤ z →
      Combinatorics.Grid.intL1Dist u z = n → z ∈ halfOrthantClusterIn (Set.Icc a b) ω u from
    this (Combinatorics.Grid.intL1Dist y z) y hy hle rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu hule hdist
    by_cases huz : u = z
    · subst huz; exact self_mem_halfOrthantClusterIn _ ω u
    · obtain ⟨i, hlt⟩ := exists_coord_lt_of_le_ne hule huz
      let u' : Fin d → ℤ := u + Pi.single i 1
      have hu'_le : u' ≤ z := add_single_le_of_le_of_lt hule hlt
      have hu'_mem : u' ∈ Set.Icc a b :=
        ⟨le_trans hu.1 fun j ↦ by by_cases hji : j = i <;> simp [u', hji], le_trans hu'_le hz.2⟩
      exact Relation.ReflTransGen.head ⟨hu, hu'_mem, halfOrthantStep_add_single ω u i⟩
        (ih _ (hdist ▸ l1Dist_add_single_lt hlt) u' hu'_mem hu'_le rfl)

/-- The box-restricted half-orthant cluster in $[a, b]$ is $[a, b]$-solid above. -/
theorem halfOrthantClusterIn_Icc_solidAbove {a b x y z : Fin d → ℤ} (ω : SiteConfig d)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ halfOrthantClusterIn (Set.Icc a b) ω x)
    (hz : z ∈ Set.Icc a b) (hle : y ≤ z) : z ∈ halfOrthantClusterIn (Set.Icc a b) ω x :=
  envClusterIn_trans hy
    (halfOrthantClusterIn_Icc_of_le ω (envClusterIn_subset_region hx hy) hz hle)

/-- Every half-orthant forward cluster $\mathcal{C}_x(\omega)$ is solid above (upward-closed). -/
theorem halfOrthantCluster_solidAbove (ω : SiteConfig d) {x y z : Fin d → ℤ}
    (hy : y ∈ halfOrthantCluster ω x) (hle : y ≤ z) : z ∈ halfOrthantCluster ω x :=
  envCluster_trans hy (envClusterIn_subset_envCluster _ _ _ ω y
    (halfOrthantClusterIn_Icc_of_le (a := y) (b := z) ω ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle))

/-- Every half-orthant forward cluster contains the positive orthant $x_+$. -/
theorem Ici_subset_halfOrthantCluster (ω : SiteConfig d) (x : Fin d → ℤ) :
    Set.Ici x ⊆ halfOrthantCluster ω x :=
  fun _ hle ↦ halfOrthantCluster_solidAbove ω (self_mem_halfOrthantCluster ω x) hle

/-! ### Infiniteness of clusters and orthant/half-orthant upper-closure identity -/

private def orthantEscPath (hd : 2 ≤ d) (ω : SiteConfig d) (x : Fin d → ℤ) : ℕ → Fin d → ℤ
  | 0 => x
  | n + 1 =>
    let z := orthantEscPath hd ω x n
    if ω z then z + Pi.single ⟨0, by omega⟩ 1 else z - Pi.single ⟨1, by omega⟩ 1

private lemma orthantEscPath_mem (hd : 2 ≤ d) (ω : SiteConfig d) (x : Fin d → ℤ) (n : ℕ) :
    orthantEscPath hd ω x n ∈ orthantCluster ω x := by
  induction n with
  | zero => exact self_mem_orthantCluster ω x
  | succ n ih =>
    dsimp only [orthantEscPath]
    cases h : ω (orthantEscPath hd ω x n)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Relation.ReflTransGen.tail ih (orthantStep_sub_single h ⟨1, by omega⟩)
    · simp only [↓reduceIte]
      exact Relation.ReflTransGen.tail ih (orthantStep_add_single h ⟨0, by omega⟩)

private lemma orthantEscPath_diff_eq (hd : 2 ≤ d) (ω : SiteConfig d) (x : Fin d → ℤ) (n : ℕ) :
    orthantEscPath hd ω x n ⟨0, by omega⟩ - orthantEscPath hd ω x n ⟨1, by omega⟩ =
      x ⟨0, by omega⟩ - x ⟨1, by omega⟩ + (n : ℤ) := by
  induction n with
  | zero => simp [orthantEscPath]
  | succ n ih =>
    have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    dsimp only [orthantEscPath]; cases h : ω (orthantEscPath hd ω x n)
    · simp only [Bool.false_eq_true, ↓reduceIte, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne h01]; push_cast; linarith
    · simp only [↓reduceIte, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01.symm]
      push_cast; linarith

/-- For $d \ge 2$, every forward cluster $\mathcal{C}_x(\omega)$ in the orthant model is
infinite. -/
theorem orthantCluster_infinite (hd : 2 ≤ d) (ω : SiteConfig d) (x : Fin d → ℤ) :
    (orthantCluster ω x).Infinite :=
  Set.infinite_of_injective_forall_mem (f := orthantEscPath hd ω x) (fun m n hmn ↦ by
    have hm := orthantEscPath_diff_eq hd ω x m; have hn := orthantEscPath_diff_eq hd ω x n
    rw [hmn] at hm; omega) (orthantEscPath_mem hd ω x)

/-- For $d \ge 2$, every forward cluster $\mathcal{C}_x(\omega)$ in the half-orthant model is
infinite. -/
theorem halfOrthantCluster_infinite (hd : 2 ≤ d) (ω : SiteConfig d) (x : Fin d → ℤ) :
    (halfOrthantCluster ω x).Infinite :=
  (orthantCluster_infinite hd ω x).mono (orthantCluster_subset_halfOrthantCluster ω x)

private lemma exists_orthantCluster_le_sub_single (ω : SiteConfig d) {x y : Fin d → ℤ}
    (hy : ω y = false) (i : Fin d) :
    ∀ {z : Fin d → ℤ}, z ∈ orthantCluster ω x → z ≤ y →
      ∃ z' ∈ orthantCluster ω x, z' ≤ y - Pi.single i 1 := by
  suffices ∀ n : ℕ, ∀ z : Fin d → ℤ, z ∈ orthantCluster ω x → z ≤ y →
      Combinatorics.Grid.intL1Dist z y = n →
      ∃ z' ∈ orthantCluster ω x, z' ≤ y - Pi.single i 1 from
    fun {z} hz hzy ↦ this (Combinatorics.Grid.intL1Dist z y) z hz hzy rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hz hzy hdist
    by_cases hlt : z i < y i
    · refine ⟨z, hz, fun j ↦ ?_⟩
      by_cases hji : j = i
      · subst hji; simp only [Pi.sub_apply, Pi.single_eq_same]; omega
      · simp [hji, hzy j]
    · have hzi : z i = y i := le_antisymm (hzy i) (not_lt.mp hlt)
      cases hωz : ω z
      · refine ⟨z - Pi.single i 1, Relation.ReflTransGen.tail hz (orthantStep_sub_single hωz i),
          fun j ↦ ?_⟩
        by_cases hji : j = i
        · subst hji; simp [hzi]
        · simp [hji, hzy j]
      · have hne : z ≠ y := fun h ↦ by rw [h, hy] at hωz; exact Bool.false_ne_true hωz
        obtain ⟨j, hlt_j⟩ := exists_coord_lt_of_le_ne hzy hne
        exact ih _ (hdist ▸ l1Dist_add_single_lt hlt_j) (z + Pi.single j 1)
          (Relation.ReflTransGen.tail hz (orthantStep_add_single hωz j))
          (add_single_le_of_le_of_lt hzy hlt_j) rfl

/-- **Deterministic orthant/half-orthant upper-closure identity**: for every dimension $d$,
configuration $\omega : \mathbb{Z}^d \to \mathrm{Bool}$, and $x \in \mathbb{Z}^d$,
$(\mathcal{C}_x^{\mathrm{orthant}}(\omega))_+ = \mathcal{C}_x^{\mathrm{half}}(\omega)$. -/
theorem upperClosure_orthantCluster_eq_halfOrthantCluster (ω : SiteConfig d) (x : Fin d → ℤ) :
    {y : Fin d → ℤ | ∃ z ∈ orthantCluster ω x, z ≤ y} = halfOrthantCluster ω x := by
  ext y; constructor
  · rintro ⟨z, hz, hzy⟩
    exact halfOrthantCluster_solidAbove ω (orthantCluster_subset_halfOrthantCluster ω x hz) hzy
  · intro hy; induction hy with
    | refl => exact ⟨x, self_mem_orthantCluster ω x, le_rfl⟩
    | @tail u v _ hstep ih =>
      rcases ih with ⟨z, hz, hzu⟩
      have hstep' : halfOrthantStep ω u v := hstep
      have hv_all : v - u ∈ allDirs d := by
        rw [halfOrthantStep_def, envStep_def] at hstep'
        cases h : ω u
        · simpa [h] using hstep'
        · exact posDirs_subset_allDirs d (by simpa [h] using hstep')
      rcases hv_all with ⟨i, hi⟩ | ⟨i, hi⟩
      · have hv_eq : v = u + Pi.single i 1 := by rw [← sub_add_cancel v u, hi, add_comm]
        exact ⟨z, hz, hzu.trans fun j ↦ by rw [hv_eq]; by_cases hji : j = i <;> simp [hji]⟩
      · have hωu : ω u = false := eq_false_of_halfOrthantStep_sub hstep' ⟨i, hi⟩
        rw [show v = u - Pi.single i 1 by rw [← sub_add_cancel v u, hi, neg_add_eq_sub]]
        exact exists_orthantCluster_le_sub_single ω hωu i hz hzu

end StepsAndClusters

/-! ### Line-infimum coordinates $L_x^{(i)}$ -/

section LineInfimum

variable {d : ℕ}

/-- Line-infimum coordinate $L_x^{(i)}(C) = \inf \{k \in \mathbb{Z} : x + k e_i \in C\} \in
[-\infty, +\infty]$ (valued in `EReal`). -/
noncomputable def infLineCoord (C : Set (Fin d → ℤ)) (x : Fin d → ℤ) (i : Fin d) : EReal :=
  sInf ((fun k : ℤ ↦ ((k : ℝ) : EReal)) '' {k : ℤ | x + k • Pi.single i 1 ∈ C})

theorem infLineCoord_def (C : Set (Fin d → ℤ)) (x : Fin d → ℤ) (i : Fin d) :
    infLineCoord C x i =
      sInf ((fun k : ℤ ↦ ((k : ℝ) : EReal)) '' {k : ℤ | x + k • Pi.single i 1 ∈ C}) := rfl

/-- `infLineCoord C x i ≠ ⊤` iff the line $x + \mathbb{Z} e_i$ intersects $C$. -/
theorem infLineCoord_ne_top_iff (C : Set (Fin d → ℤ)) (x : Fin d → ℤ) (i : Fin d) :
    infLineCoord C x i ≠ ⊤ ↔ ∃ k : ℤ, x + k • Pi.single i 1 ∈ C := by
  rw [infLineCoord_def]; constructor
  · intro hne; by_contra! hall
    have hempty :
        ((fun k : ℤ ↦ ((k : ℝ) : EReal)) '' {k : ℤ | x + k • Pi.single i 1 ∈ C}) = ∅ := by
      ext a; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_exists, not_and]
      intro k hk; exact False.elim (hall k hk)
    rw [hempty, sInf_empty] at hne; exact hne rfl
  · rintro ⟨k, hk⟩ htop
    have hle : sInf ((fun m : ℤ ↦ ((m : ℝ) : EReal)) '' {m : ℤ | x + m • Pi.single i 1 ∈ C}) ≤
        ((k : ℝ) : EReal) := sInf_le ⟨k, hk, rfl⟩
    rw [htop] at hle; exact EReal.coe_ne_top (k : ℝ) (top_unique hle)

/-- `infLineCoord C x i ≠ ⊥` iff $\{k \in \mathbb{Z} : x + k e_i \in C\}$ is bounded below. -/
theorem infLineCoord_ne_bot_iff (C : Set (Fin d → ℤ)) (x : Fin d → ℤ) (i : Fin d) :
    infLineCoord C x i ≠ ⊥ ↔ BddBelow {k : ℤ | x + k • Pi.single i 1 ∈ C} := by
  rw [infLineCoord_def]; constructor
  · intro hne; by_contra hnot; apply hne; refine le_antisymm ?_ bot_le; rw [sInf_le_iff]
    intro b hb
    induction b using EReal.rec with
    | bot => exact le_rfl
    | top =>
      have hnot' : ¬ ∀ k ∈ {m : ℤ | x + m • Pi.single i 1 ∈ C}, (0 : ℤ) ≤ k :=
        fun hall ↦ hnot ⟨0, hall⟩
      push Not at hnot'; rcases hnot' with ⟨k, hk, _⟩
      exact False.elim (EReal.coe_ne_top (k : ℝ) (top_unique (hb ⟨k, hk, rfl⟩)))
    | coe r =>
      have hnot' : ¬ ∀ k ∈ {m : ℤ | x + m • Pi.single i 1 ∈ C}, ⌊r⌋ ≤ k :=
        fun hall ↦ hnot ⟨⌊r⌋, hall⟩
      push Not at hnot'; rcases hnot' with ⟨k, hk, hklt⟩
      have hrk' : r ≤ (k : ℝ) := EReal.coe_le_coe_iff.mp (hb ⟨k, hk, rfl⟩)
      have hfloor : ⌊r⌋ ≤ k := Int.floor_le_iff.mpr (by linarith [Int.floor_le r])
      omega
  · rintro ⟨m, hm⟩ hbot
    have hge : ((m : ℝ) : EReal) ≤
        sInf ((fun k : ℤ ↦ ((k : ℝ) : EReal)) '' {k : ℤ | x + k • Pi.single i 1 ∈ C}) :=
      le_sInf fun _ ⟨k, hk, hEq⟩ ↦ hEq ▸ EReal.coe_le_coe_iff.mpr (Int.cast_le.mpr (hm hk))
    rw [hbot] at hge; exact EReal.coe_ne_bot (m : ℝ) (bot_unique hge)

/-- `infLineCoord C x i = ((k : ℝ) : EReal)` iff $k$ is the least integer with
$x + k e_i \in C$. -/
theorem infLineCoord_eq_coe_iff (C : Set (Fin d → ℤ)) (x : Fin d → ℤ) (i : Fin d) (k : ℤ) :
    infLineCoord C x i = ((k : ℝ) : EReal) ↔
      x + k • Pi.single i 1 ∈ C ∧ ∀ m : ℤ, x + m • Pi.single i 1 ∈ C → k ≤ m := by
  rw [infLineCoord_def]; constructor
  · intro heq
    have hle : ∀ m : ℤ, x + m • Pi.single i 1 ∈ C → k ≤ m := fun m hm ↦
      Int.cast_le.mp (EReal.coe_le_coe_iff.mp (heq ▸ sInf_le ⟨m, hm, rfl⟩))
    have hk_mem : x + k • Pi.single i 1 ∈ C := by
      by_contra hnot
      have hge : (((k + 1 : ℤ) : ℝ) : EReal) ≤
          sInf ((fun m : ℤ ↦ ((m : ℝ) : EReal)) '' {m : ℤ | x + m • Pi.single i 1 ∈ C}) := by
        refine le_sInf fun _ ⟨m, hm, hEq⟩ ↦ ?_
        have hkm : k ≤ m := hle m hm
        have hne : m ≠ k := fun h ↦ hnot (h ▸ hm)
        exact hEq ▸ EReal.coe_le_coe_iff.mpr (Int.cast_le.mpr (show k + 1 ≤ m by omega))
      rw [heq] at hge; have h1 : k + 1 ≤ k := Int.cast_le.mp (EReal.coe_le_coe_iff.mp hge); omega
    exact ⟨hk_mem, hle⟩
  · rintro ⟨hk, hmin⟩
    exact le_antisymm (sInf_le ⟨k, hk, rfl⟩)
      (le_sInf fun _ ⟨m, hm, hEq⟩ ↦ hEq ▸ EReal.coe_le_coe_iff.mpr (Int.cast_le.mpr (hmin m hm)))

/-- Whenever `infLineCoord C x i` is finite (neither `⊥` nor `⊤`), it equals `((k : ℝ) : EReal)`
for the minimum $k \in \mathbb{Z}$ with $x + k e_i \in C$. -/
theorem exists_eq_coe_of_infLineCoord_finite {C : Set (Fin d → ℤ)} {x : Fin d → ℤ} {i : Fin d}
    (hbot : infLineCoord C x i ≠ ⊥) (htop : infLineCoord C x i ≠ ⊤) :
    ∃ k : ℤ, infLineCoord C x i = ((k : ℝ) : EReal) := by
  obtain ⟨k₀, hk₀⟩ := (infLineCoord_ne_top_iff C x i).mp htop
  obtain ⟨m, hm⟩ := (infLineCoord_ne_bot_iff C x i).mp hbot
  let S : Set ℕ := {n : ℕ | x + (m + (n : ℤ)) • Pi.single i 1 ∈ C}
  have hS : S.Nonempty := by
    have hmk : m ≤ k₀ := hm hk₀
    refine ⟨(k₀ - m).toNat, ?_⟩
    change x + (m + ((k₀ - m).toNat : ℤ)) • Pi.single i 1 ∈ C
    rw [show m + ((k₀ - m).toNat : ℤ) = k₀ by omega]; exact hk₀
  classical
  let n₀ : ℕ := Nat.find hS
  refine ⟨m + (n₀ : ℤ), (infLineCoord_eq_coe_iff C x i (m + (n₀ : ℤ))).mpr
    ⟨Nat.find_spec hS, fun k hk ↦ ?_⟩⟩
  have hmk : m ≤ k := hm hk
  have hk_nat : (k - m).toNat ∈ S := by
    change x + (m + ((k - m).toNat : ℤ)) • Pi.single i 1 ∈ C
    rw [show m + ((k - m).toNat : ℤ) = k by omega]; exact hk
  have hle_nat : n₀ ≤ (k - m).toNat := Nat.find_min' hS hk_nat
  omega

/-- Deterministic equality of `infLineCoord` for the upper closure of the orthant cluster and the
half-orthant cluster. -/
theorem infLineCoord_upperClosure_orthant_eq_halfOrthant (ω : SiteConfig d) (o x : Fin d → ℤ)
    (i : Fin d) :
    infLineCoord {y | ∃ z ∈ orthantCluster ω o, z ≤ y} x i =
      infLineCoord (halfOrthantCluster ω o) x i := by
  rw [upperClosure_orthantCluster_eq_halfOrthantCluster]

end LineInfimum

/-! ### Measurability, probability measures, critical parameter, and pivotality -/

section ProbabilityAndPivotality

/-- Homogeneous Bernoulli probability measure $\mathbb{P}_p$ on `SiteConfig d`. -/
noncomputable def halfOrthantProb (d : ℕ) (p : unitInterval) : Measure (SiteConfig d) :=
  bernoulliHomMeasure (Fin d → ℤ) p
theorem halfOrthantProb_def (d : ℕ) (p : unitInterval) :
    halfOrthantProb d p = bernoulliHomMeasure (Fin d → ℤ) p := rfl
instance instIsProbabilityMeasureHalfOrthantProb (d : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (halfOrthantProb d p) := by rw [halfOrthantProb_def]; infer_instance

/-- The event $\{\mathcal{C}_x(\omega) = \mathbb{Z}^d\}$ for the half-orthant model. -/
def halfOrthantFullEvent (d : ℕ) (x : Fin d → ℤ) : Set (SiteConfig d) :=
  {ω | halfOrthantCluster ω x = Set.univ}
theorem halfOrthantFullEvent_def (d : ℕ) (x : Fin d → ℤ) :
    halfOrthantFullEvent d x = {ω | halfOrthantCluster ω x = Set.univ} := rfl
@[simp, grind =] theorem mem_halfOrthantFullEvent {d : ℕ} {x : Fin d → ℤ} {ω : SiteConfig d} :
    ω ∈ halfOrthantFullEvent d x ↔ halfOrthantCluster ω x = Set.univ := Iff.rfl

/-- The event $\{(\mathcal{C}_x^{\mathrm{orthant}}(\omega))_+ = \mathbb{Z}^d\}$. -/
def orthantFullUpperEvent (d : ℕ) (x : Fin d → ℤ) : Set (SiteConfig d) :=
  {ω | {y | ∃ z ∈ orthantCluster ω x, z ≤ y} = Set.univ}
theorem orthantFullUpperEvent_def (d : ℕ) (x : Fin d → ℤ) :
    orthantFullUpperEvent d x = {ω | {y | ∃ z ∈ orthantCluster ω x, z ≤ y} = Set.univ} := rfl

/-- The orthant full-upper-closure event coincides with `halfOrthantFullEvent`. -/
theorem orthantFullUpperEvent_eq_halfOrthantFullEvent (d : ℕ) (x : Fin d → ℤ) :
    orthantFullUpperEvent d x = halfOrthantFullEvent d x := by
  ext ω
  simp only [orthantFullUpperEvent_def, halfOrthantFullEvent_def, Set.mem_ofPred_eq,
    upperClosure_orthantCluster_eq_halfOrthantCluster]

/-- Critical parameter $p_c(d) = \sup \{p \in [0, 1] : \mathbb{P}_p(\mathcal{C}_o = \mathbb{Z}^d) >
0\}$ of the half-orthant (and orthant) model in dimension $d$. -/
noncomputable def halfOrthantPc (d : ℕ) : ℝ :=
  sSup {p : ℝ | ∃ hp : p ∈ Set.Icc (0 : ℝ) 1,
    0 < (halfOrthantProb d ⟨p, hp⟩).real (halfOrthantFullEvent d 0)}
theorem halfOrthantPc_def (d : ℕ) :
    halfOrthantPc d =
      sSup {p : ℝ | ∃ hp : p ∈ Set.Icc (0 : ℝ) 1,
        0 < (halfOrthantProb d ⟨p, hp⟩).real (halfOrthantFullEvent d 0)} := rfl

/-- Single-step measurability for any two-environment model `(E, F)`. -/
theorem measurableSet_envStep {d : ℕ} (E F : Set (Fin d → ℤ)) (x y : Fin d → ℤ) :
    MeasurableSet {ω : SiteConfig d | envStep E F ω x y} :=
  (Set.to_countable {b : Bool | y - x ∈ if b then E else F}).measurableSet.preimage
    (measurable_pi_apply x)

private def validList {d : ℕ} (E F : Set (Fin d → ℤ)) (ω : SiteConfig d) :
    (Fin d → ℤ) → List (Fin d → ℤ) → (Fin d → ℤ) → Prop
  | x, [], y => x = y
  | x, z :: zs, y => envStep E F ω x z ∧ validList E F ω z zs y

private lemma measurableSet_validList {d : ℕ} (E F : Set (Fin d → ℤ)) :
    ∀ (zs : List (Fin d → ℤ)) (x y : Fin d → ℤ),
      MeasurableSet {ω : SiteConfig d | validList E F ω x zs y}
  | [], x, y => by by_cases h : x = y <;> simp [validList, h]
  | z :: zs, x, y => (measurableSet_envStep E F x z).inter (measurableSet_validList E F zs z y)

private lemma mem_envCluster_iff_exists_list {d : ℕ} (E F : Set (Fin d → ℤ)) (ω : SiteConfig d)
    (x y : Fin d → ℤ) : y ∈ envCluster E F ω x ↔ ∃ zs, validList E F ω x zs y := by
  constructor
  · intro h; induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], rfl⟩
    | head hstep _ ih => rcases ih with ⟨zs, hzs⟩; exact ⟨_ :: zs, hstep, hzs⟩
  · rintro ⟨zs, hzs⟩; induction zs generalizing x with
    | nil => subst hzs; exact Relation.ReflTransGen.refl
    | cons z zs ih => exact Relation.ReflTransGen.head hzs.1 (ih z hzs.2)

/-- For any two-environment model `(E, F)`, reachability is measurable. -/
theorem measurableSet_mem_envCluster {d : ℕ} (E F : Set (Fin d → ℤ)) (x y : Fin d → ℤ) :
    MeasurableSet {ω : SiteConfig d | y ∈ envCluster E F ω x} := by
  have heq : {ω : SiteConfig d | y ∈ envCluster E F ω x} =
      ⋃ zs : List (Fin d → ℤ), {ω : SiteConfig d | validList E F ω x zs y} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact mem_envCluster_iff_exists_list E F ω x y
  rw [heq]; exact MeasurableSet.iUnion fun zs ↦ measurableSet_validList E F zs x y

theorem measurableSet_mem_halfOrthantCluster {d : ℕ} (x y : Fin d → ℤ) :
    MeasurableSet {ω : SiteConfig d | y ∈ halfOrthantCluster ω x} :=
  measurableSet_mem_envCluster (posDirs d) (allDirs d) x y
theorem measurableSet_mem_orthantCluster {d : ℕ} (x y : Fin d → ℤ) :
    MeasurableSet {ω : SiteConfig d | y ∈ orthantCluster ω x} :=
  measurableSet_mem_envCluster (posDirs d) (negDirs d) x y

/-- The full-cluster event `halfOrthantFullEvent d x` is measurable. -/
theorem measurableSet_halfOrthantFullEvent (d : ℕ) (x : Fin d → ℤ) :
    MeasurableSet (halfOrthantFullEvent d x) := by
  have heq : halfOrthantFullEvent d x =
      ⋂ y : Fin d → ℤ, {ω : SiteConfig d | y ∈ halfOrthantCluster ω x} := by
    ext ω; simp [halfOrthantFullEvent_def, Set.eq_univ_iff_forall]
  rw [heq]; exact MeasurableSet.iInter fun y ↦ measurableSet_mem_halfOrthantCluster x y

/-- The full-cluster event `halfOrthantFullEvent d x` is a lower set (decreasing in $\omega$). -/
theorem isLowerSet_halfOrthantFullEvent (d : ℕ) (x : Fin d → ℤ) :
    IsLowerSet (halfOrthantFullEvent d x) := fun _ _ hle hω₁ ↦
  Set.eq_univ_of_univ_subset (hω₁ ▸ halfOrthantCluster_antitone hle x)

/-- **Corollary (`lem:increasingevent`)**: for any region $R \subseteq \mathbb{Z}^d$ and vertices
$x, y \in \mathbb{Z}^d$, the non-connection event
$\{\omega \mid \mathcal{C}_x^R(\omega) \cap y_- = \emptyset\}$ is an upper set in $\omega$. -/
theorem isUpperSet_disjoint_halfOrthantClusterIn_Iic {d : ℕ} (R : Set (Fin d → ℤ))
    (x y : Fin d → ℤ) :
    IsUpperSet {ω : SiteConfig d | Disjoint (halfOrthantClusterIn R ω x) (Set.Iic y)} :=
  fun _ _ hle hω₁ ↦ hω₁.mono_left (halfOrthantClusterIn_antitone R hle x)

/-- Finite box `[a, b]` as a `Finset (Fin d → ℤ)`. -/
def boxFinset {d : ℕ} (a b : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i : Fin d ↦ Finset.Icc (a i) (b i)
theorem boxFinset_def {d : ℕ} (a b : Fin d → ℤ) :
    boxFinset a b = Fintype.piFinset fun i : Fin d ↦ Finset.Icc (a i) (b i) := rfl
@[simp, grind =] theorem mem_boxFinset {d : ℕ} {a b x : Fin d → ℤ} :
    x ∈ boxFinset a b ↔ x ∈ Set.Icc a b := by
  rw [boxFinset_def, Fintype.mem_piFinset, Set.mem_Icc]
  simp only [Finset.mem_Icc, Pi.le_def, forall_and]
@[simp, grind =] theorem coe_boxFinset {d : ℕ} (a b : Fin d → ℤ) :
    (boxFinset a b : Set (Fin d → ℤ)) = Set.Icc a b := by ext x; simp

/-- Two configurations agreeing on a region $R$ have identical $R$-restricted clusters. -/
theorem envClusterIn_congr {d : ℕ} (E F R : Set (Fin d → ℤ)) {ω₁ ω₂ : SiteConfig d}
    (h : ∀ u ∈ R, ω₁ u = ω₂ u) (x : Fin d → ℤ) :
    envClusterIn E F R ω₁ x = envClusterIn E F R ω₂ x := by
  ext y; simp only [mem_envClusterIn]
  have hstep : ∀ u v, envStepIn E F R ω₁ u v ↔ envStepIn E F R ω₂ u v := fun u v ↦ by
    simp only [envStepIn_def, envStep_def]
    exact and_congr_right fun hu ↦ and_congr_right fun _ ↦ by rw [h u hu]
  exact ⟨fun hy ↦ Relation.ReflTransGen.mono (fun u v huv ↦ (hstep u v).mp huv) x y hy,
    fun hy ↦ Relation.ReflTransGen.mono (fun u v huv ↦ (hstep u v).mpr huv) x y hy⟩

/-- For any box $Q = [a, b]$, the non-connection event depends only on `boxFinset a b`. -/
theorem dependsOn_disjoint_halfOrthantClusterIn_Iic {d : ℕ} (a b x y : Fin d → ℤ) :
    DependsOn {ω : SiteConfig d | Disjoint (halfOrthantClusterIn (Set.Icc a b) ω x) (Set.Iic y)}
      (boxFinset a b) := fun ω₁ ω₂ h ↦ by
  have hcl : halfOrthantClusterIn (Set.Icc a b) ω₁ x = halfOrthantClusterIn (Set.Icc a b) ω₂ x :=
    envClusterIn_congr _ _ _ (fun u hu ↦ h u (mem_boxFinset.mpr hu)) x
  simp only [Set.mem_ofPred_eq, hcl]

/-- For any box $Q = [a, b]$, the non-connection event is measurable. -/
theorem measurableSet_disjoint_halfOrthantClusterIn_Iic {d : ℕ} (a b x y : Fin d → ℤ) :
    MeasurableSet
      {ω : SiteConfig d | Disjoint (halfOrthantClusterIn (Set.Icc a b) ω x) (Set.Iic y)} :=
  measurableSet_of_dependsOn (dependsOn_disjoint_halfOrthantClusterIn_Iic a b x y)

/-- Pivotality of $u \in R$ for $x \to y_-$ inside $R$ in the half-orthant model. -/
def IsPivotalFor {d : ℕ} (R : Set (Fin d → ℤ)) (x y u : Fin d → ℤ) (ω : SiteConfig d) : Prop :=
  u ∈ R ∧
    Disjoint (halfOrthantClusterIn R (setCoord ω u true) x) (Set.Iic y) ∧
    ¬ Disjoint (halfOrthantClusterIn R (setCoord ω u false) x) (Set.Iic y)

theorem isPivotalFor_def {d : ℕ} (R : Set (Fin d → ℤ)) (x y u : Fin d → ℤ) (ω : SiteConfig d) :
    IsPivotalFor R x y u ω ↔
      u ∈ R ∧
        Disjoint (halfOrthantClusterIn R (setCoord ω u true) x) (Set.Iic y) ∧
        ¬ Disjoint (halfOrthantClusterIn R (setCoord ω u false) x) (Set.Iic y) := Iff.rfl

/-- `IsPivotalFor R x y u ω` coincides with $u \in R$ and membership in `pivotalSet`. -/
theorem isPivotalFor_iff_mem_pivotalSet {d : ℕ} (R : Set (Fin d → ℤ)) (x y u : Fin d → ℤ)
    (ω : SiteConfig d) :
    IsPivotalFor R x y u ω ↔
      u ∈ R ∧
        ω ∈ pivotalSet
          {ω' : SiteConfig d | Disjoint (halfOrthantClusterIn R ω' x) (Set.Iic y)} u := Iff.rfl

end ProbabilityAndPivotality

/-! ### Wn/Se paths and almost-sure axis-ray reachability (Lemma `NWpaths`) -/

section WnSePaths

variable {d : ℕ}

/-- The Wn path in $\mathbb{Z} e_i \times \mathbb{Z} e_j$ starting from $x$: takes step $-e_i$
when $\omega(z) = \mathrm{false}$ and $+e_j$ when $\omega(z) = \mathrm{true}$. -/
def wnPath (ω : SiteConfig d) (i j : Fin d) (x : Fin d → ℤ) : ℕ → Fin d → ℤ
  | 0 => x
  | n + 1 =>
    let z := wnPath ω i j x n
    if ω z then z + Pi.single j 1 else z - Pi.single i 1

/-- The Se path in $\mathbb{Z} e_i \times \mathbb{Z} e_j$ starting from $x$: takes step $-e_j$
when $\omega(z) = \mathrm{false}$ and $+e_i$ when $\omega(z) = \mathrm{true}$. -/
def sePath (ω : SiteConfig d) (i j : Fin d) (x : Fin d → ℤ) : ℕ → Fin d → ℤ
  | 0 => x
  | n + 1 =>
    let z := sePath ω i j x n
    if ω z then z + Pi.single i 1 else z - Pi.single j 1

/-- Every vertex along `wnPath ω i j x` lies in `orthantCluster ω x`. -/
theorem wnPath_mem_orthantCluster (ω : SiteConfig d) (i j : Fin d) (x : Fin d → ℤ) (n : ℕ) :
    wnPath ω i j x n ∈ orthantCluster ω x := by
  induction n with
  | zero => exact self_mem_orthantCluster ω x
  | succ n ih =>
    dsimp only [wnPath]
    cases h : ω (wnPath ω i j x n)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Relation.ReflTransGen.tail ih (orthantStep_sub_single h i)
    · simp only [↓reduceIte]; exact Relation.ReflTransGen.tail ih (orthantStep_add_single h j)

/-- Every vertex along `sePath ω i j x` lies in `orthantCluster ω x`. -/
theorem sePath_mem_orthantCluster (ω : SiteConfig d) (i j : Fin d) (x : Fin d → ℤ) (n : ℕ) :
    sePath ω i j x n ∈ orthantCluster ω x := by
  induction n with
  | zero => exact self_mem_orthantCluster ω x
  | succ n ih =>
    dsimp only [sePath]
    cases h : ω (sePath ω i j x n)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Relation.ReflTransGen.tail ih (orthantStep_sub_single h j)
    · simp only [↓reduceIte]; exact Relation.ReflTransGen.tail ih (orthantStep_add_single h i)

theorem wnPath_mem_halfOrthantCluster (ω : SiteConfig d) (i j : Fin d) (x : Fin d → ℤ) (n : ℕ) :
    wnPath ω i j x n ∈ halfOrthantCluster ω x :=
  orthantCluster_subset_halfOrthantCluster ω x (wnPath_mem_orthantCluster ω i j x n)

theorem sePath_mem_halfOrthantCluster (ω : SiteConfig d) (i j : Fin d) (x : Fin d → ℤ) (n : ℕ) :
    sePath ω i j x n ∈ halfOrthantCluster ω x :=
  orthantCluster_subset_halfOrthantCluster ω x (sePath_mem_orthantCluster ω i j x n)

/-- Coordinates other than $i$ and $j$ remain constant along `wnPath`. -/
theorem wnPath_apply_of_ne (ω : SiteConfig d) {i j r : Fin d} (hri : r ≠ i) (hrj : r ≠ j)
    (x : Fin d → ℤ) (n : ℕ) : wnPath ω i j x n r = x r := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [wnPath]; cases ω (wnPath ω i j x n) <;> simp [hri, hrj, ih]

/-- Coordinates other than $i$ and $j$ remain constant along `sePath`. -/
theorem sePath_apply_of_ne (ω : SiteConfig d) {i j r : Fin d} (hri : r ≠ i) (hrj : r ≠ j)
    (x : Fin d → ℤ) (n : ℕ) : sePath ω i j x n r = x r := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [sePath]; cases ω (sePath ω i j x n) <;> simp [hri, hrj, ih]

/-- Along `sePath ω i j x` (with $i \ne j$), the $j$-th coordinate is non-increasing. -/
theorem sePath_coord_j_le (ω : SiteConfig d) {i j : Fin d} (hij : i ≠ j) (x : Fin d → ℤ) (n : ℕ) :
    sePath ω i j x n j ≤ x j := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    dsimp only [sePath]; cases ω (sePath ω i j x n)
    · simp only [Bool.false_eq_true, ↓reduceIte, Pi.sub_apply, Pi.single_eq_same]; omega
    · simp only [↓reduceIte, Pi.add_apply, Pi.single_eq_of_ne hij.symm, add_zero]; exact ih

private lemma exists_orthant_ray_hit {ω : SiteConfig d} (b : Bool) (j : Fin d) (x : Fin d → ℤ)
    (hex : ∃ m : ℕ, ω (x + (if b then -(m : ℤ) else (m : ℤ)) • Pi.single j 1) = b) :
    ∃ m₀ : ℕ, x + (if b then -(m₀ : ℤ) else (m₀ : ℤ)) • Pi.single j 1 ∈ orthantCluster ω x ∧
      ω (x + (if b then -(m₀ : ℤ) else (m₀ : ℤ)) • Pi.single j 1) = b := by
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  suffices ∀ m ≤ Nat.find hex,
      x + (if b then -(m : ℤ) else (m : ℤ)) • Pi.single j 1 ∈ orthantCluster ω x from this _ le_rfl
  intro m; induction m with
  | zero => intro _; cases b <;> simpa using self_mem_orthantCluster ω x
  | succ m ih =>
    intro hm; have hlt : m < Nat.find hex := Nat.lt_of_succ_le hm
    have hne := Nat.find_min hex hlt
    cases b
    · have ht : ω (x + (m : ℤ) • Pi.single j 1) = true := by
        cases h : ω (x + (m : ℤ) • Pi.single j 1) <;> simp_all
      have hnext : (x + (m : ℤ) • Pi.single j 1) + Pi.single j 1 =
          x + ((m + 1 : ℕ) : ℤ) • Pi.single j 1 := by
        ext r; by_cases hrj : r = j
        · subst hrj; simp; ring
        · simp [hrj]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hnext]
      exact Relation.ReflTransGen.tail (ih (Nat.le_of_lt hlt)) (orthantStep_add_single ht j)
    · have hf : ω (x + (-(m : ℤ)) • Pi.single j 1) = false := by
        cases h : ω (x + (-(m : ℤ)) • Pi.single j 1) <;> simp_all
      have hnext : (x + (-(m : ℤ)) • Pi.single j 1) - Pi.single j 1 =
          x + (-((m + 1 : ℕ) : ℤ)) • Pi.single j 1 := by
        ext r; by_cases hrj : r = j
        · subst hrj; simp; ring
        · simp [hrj]
      simp only [↓reduceIte]
      rw [← hnext]
      exact Relation.ReflTransGen.tail (ih (Nat.le_of_lt hlt)) (orthantStep_sub_single hf j)

private lemma exists_match_coord_west {ω : SiteConfig d} {i j : Fin d} (hij : i ≠ j)
    (hup : ∀ (y : Fin d → ℤ) (r : Fin d), ∃ m : ℕ, ω (y + (m : ℤ) • Pi.single r 1) = false)
    (n : ℕ) (x : Fin d → ℤ) :
    ∃ z ∈ orthantCluster ω x, z i = x i - (n : ℤ) ∧ (∀ r : Fin d, r ≠ i → r ≠ j → z r = x r) := by
  induction n generalizing x with
  | zero => exact ⟨x, self_mem_orthantCluster ω x, by simp, fun _ _ _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨m₀, hm₀_mem, hm₀_f⟩ := exists_orthant_ray_hit false j x (hup x j)
    simp only [Bool.false_eq_true, ↓reduceIte] at hm₀_mem hm₀_f
    let z₁ := (x + (m₀ : ℤ) • Pi.single j 1) - Pi.single i 1
    have hz₁ : z₁ ∈ orthantCluster ω x :=
      Relation.ReflTransGen.tail hm₀_mem (orthantStep_sub_single hm₀_f i)
    obtain ⟨z₂, hz₂, hi₂, hother₂⟩ := ih z₁
    exact ⟨z₂, envCluster_trans hz₁ hz₂, by simp [z₁, hij] at hi₂; push_cast; linarith,
      fun r hri hrj ↦ (hother₂ r hri hrj).trans (by simp [z₁, hri, hrj])⟩

private lemma exists_match_coord_east {ω : SiteConfig d} {i j : Fin d} (hij : i ≠ j)
    (hdown : ∀ (y : Fin d → ℤ) (r : Fin d), ∃ m : ℕ, ω (y - (m : ℤ) • Pi.single r 1) = true)
    (n : ℕ) (x : Fin d → ℤ) :
    ∃ z ∈ orthantCluster ω x,
      z i = x i + (n : ℤ) ∧ z j ≤ x j ∧ (∀ r : Fin d, r ≠ i → r ≠ j → z r = x r) := by
  induction n generalizing x with
  | zero => exact ⟨x, self_mem_orthantCluster ω x, by simp, le_rfl, fun _ _ _ ↦ rfl⟩
  | succ n ih =>
    have hex : ∃ m : ℕ, ω (x + (-(m : ℤ)) • Pi.single j 1) = true := by
      rcases hdown x j with ⟨m, hm⟩; exact ⟨m, by simpa [neg_smul, sub_eq_add_neg] using hm⟩
    obtain ⟨m₀, hm₀_mem, hm₀_t⟩ := exists_orthant_ray_hit true j x hex
    simp only [↓reduceIte] at hm₀_mem hm₀_t
    let z₁ := (x + (-(m₀ : ℤ)) • Pi.single j 1) + Pi.single i 1
    have hz₁ : z₁ ∈ orthantCluster ω x :=
      Relation.ReflTransGen.tail hm₀_mem (orthantStep_add_single hm₀_t i)
    obtain ⟨z₂, hz₂, hi₂, hj₂, hother₂⟩ := ih z₁
    have hj₁ : z₁ j ≤ x j := by
      simp only [z₁, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm,
        smul_eq_mul, mul_one, add_zero]; omega
    exact ⟨z₂, envCluster_trans hz₁ hz₂, by simp [z₁, hij] at hi₂; push_cast; linarith,
      hj₂.trans hj₁, fun r hri hrj ↦ (hother₂ r hri hrj).trans (by simp [z₁, hri, hrj])⟩

/-- **Deterministic axis-line reachability under non-constant rays**: if every upward axis ray
contains a site in $\Omega_0$ and every downward axis ray contains a site in $\Omega_1$, then for
all $u, v \in \mathbb{Z}^d$ and $j \in \mathrm{Fin}\,d$ there exists $k \in \mathbb{Z}$ with
$v + k e_j \in \mathcal{C}_u^{\mathrm{orthant}}(\omega)$, and when $u \le v$ we may choose $k$
so that $k \le 0$ and $(v + k e_j)_j \le u_j$. -/
theorem exists_add_axis_mem_orthantCluster_of_rays {ω : SiteConfig d}
    (hup : ∀ (y : Fin d → ℤ) (r : Fin d), ∃ m : ℕ, ω (y + (m : ℤ) • Pi.single r 1) = false)
    (hdown : ∀ (y : Fin d → ℤ) (r : Fin d), ∃ m : ℕ, ω (y - (m : ℤ) • Pi.single r 1) = true)
    (u v : Fin d → ℤ) (j : Fin d) :
    ∃ k : ℤ, v + k • Pi.single j (1 : ℤ) ∈ orthantCluster ω u ∧
      (u ≤ v → k ≤ 0 ∧ (v + k • (Pi.single j (1 : ℤ) : Fin d → ℤ)) j ≤ u j) := by
  classical
  have hstep : ∀ S : Finset (Fin d), j ∉ S →
      ∃ z ∈ orthantCluster ω u,
        (∀ r ∈ S, z r = v r) ∧ (∀ r ∉ S, r ≠ j → z r = u r) ∧ (u ≤ v → z j ≤ u j) := by
    intro S; induction S using Finset.induction with
    | empty =>
      intro _; exact ⟨u, self_mem_orthantCluster ω u, by simp, fun _ _ _ ↦ rfl, fun _ ↦ le_rfl⟩
    | insert i S hiS ih =>
      intro hj_notMem
      have hij : i ≠ j := fun h ↦ hj_notMem (h ▸ Finset.mem_insert_self i S)
      have hjS : j ∉ S := fun h ↦ hj_notMem (Finset.mem_insert_of_mem h)
      obtain ⟨z, hz, hmatch, hrest, hj_le⟩ := ih hjS
      have hzi : z i = u i := hrest i hiS hij
      by_cases hlt : v i < u i
      · obtain ⟨z', hz', hi', hother'⟩ :=
          exists_match_coord_west hij hup (u i - v i).toNat z
        refine ⟨z', envCluster_trans hz hz', fun r hr ↦ ?_, fun r hr hrj ↦ ?_,
          fun huv ↦ False.elim (not_lt_of_ge (huv i) hlt)⟩
        · rcases Finset.mem_insert.mp hr with rfl | hrS
          · omega
          · exact (hother' r (fun h ↦ hiS (h ▸ hrS)) (fun h ↦ hjS (h ▸ hrS))).trans (hmatch r hrS)
        · exact (hother' r (fun h ↦ hr (h ▸ Finset.mem_insert_self i S)) hrj).trans
            (hrest r (fun h ↦ hr (Finset.mem_insert_of_mem h)) hrj)
      · obtain ⟨z', hz', hi', hj', hother'⟩ :=
          exists_match_coord_east hij hdown (v i - u i).toNat z
        refine ⟨z', envCluster_trans hz hz', fun r hr ↦ ?_, fun r hr hrj ↦ ?_,
          fun huv ↦ hj'.trans (hj_le huv)⟩
        · rcases Finset.mem_insert.mp hr with rfl | hrS
          · omega
          · exact (hother' r (fun h ↦ hiS (h ▸ hrS)) (fun h ↦ hjS (h ▸ hrS))).trans (hmatch r hrS)
        · exact (hother' r (fun h ↦ hr (h ▸ Finset.mem_insert_self i S)) hrj).trans
            (hrest r (fun h ↦ hr (Finset.mem_insert_of_mem h)) hrj)
  obtain ⟨z, hz, hmatch, _, hj_le⟩ := hstep (Finset.univ.erase j) (Finset.notMem_erase j _)
  refine ⟨z j - v j, ?_, fun huv ↦ ?_⟩
  · have hzeq : v + (z j - v j) • Pi.single j (1 : ℤ) = z := by
      ext r; by_cases hrj : r = j
      · subst hrj; simp
      · simp [hrj, hmatch r (Finset.mem_erase.mpr ⟨hrj, Finset.mem_univ r⟩)]
    rw [hzeq]; exact hz
  · have hzj : z j ≤ u j := hj_le huv; have huj : u j ≤ v j := huv j
    refine ⟨by omega, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]; omega

private lemma bernoulliHomMeasure_all_eq_zero_of_lt_one {p : unitInterval} (hp : (p : ℝ) < 1)
    (f : ℕ → Fin d → ℤ) (hf : Function.Injective f) :
    halfOrthantProb d p {ω : SiteConfig d | ∀ m : ℕ, ω (f m) = true} = 0 := by
  have hle : ∀ N : ℕ,
      (halfOrthantProb d p).real {ω : SiteConfig d | ∀ m : ℕ, ω (f m) = true} ≤ (p : ℝ) ^ N := by
    intro N
    let S : Finset (Fin d → ℤ) := (Finset.range N).image f
    let A_N : Set (SiteConfig d) := {ω | ∀ x ∈ S, ω x = true}
    have hsub : {ω : SiteConfig d | ∀ m : ℕ, ω (f m) = true} ⊆ A_N := fun ω hω x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩; exact hω m
    have hdep : DependsOn A_N S := fun ω₁ ω₂ h ↦ by
      simp only [A_N, Set.mem_ofPred_eq]; exact forall₂_congr fun x hx ↦ by rw [h x hx]
    have hprob_N : (halfOrthantProb d p).real A_N = (p : ℝ) ^ N := by
      rw [halfOrthantProb_def, bernoulliHomMeasure_def,
        bernoulliProdMeasure_real_eq_restrictEvent _ hdep]
      have hrest : restrictEvent A_N S = {fun _ : S ↦ true} := by
        ext ξ
        simp only [mem_restrictEvent, A_N, Set.mem_ofPred_eq, Set.mem_singleton_iff, funext_iff]
        exact ⟨fun h ⟨x, hx⟩ ↦ by simpa [extendByFalse_of_mem S ξ hx] using h x hx,
          fun h x hx ↦ by rw [extendByFalse_of_mem S ξ hx]; exact h ⟨x, hx⟩⟩
      rw [hrest, bernoulliProdMeasure_real_singleton]
      simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      rw [Finset.card_image_of_injective _ hf, Finset.card_range]
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans_eq hprob_N
  have hreal0 : (halfOrthantProb d p).real {ω : SiteConfig d | ∀ m : ℕ, ω (f m) = true} = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one p.2.1 hp) hle) measureReal_nonneg
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal0
  exact hreal0.resolve_right (measure_ne_top _ _)

/-- Almost surely under $\mathbb{P}_p$ with $p < 1$, every upward axis ray
$\{y + m e_r : m \in \mathbb{N}\}$ contains a site in $\Omega_0$. -/
theorem ae_exists_upward_ray_false {p : unitInterval} (hp : (p : ℝ) < 1) :
    ∀ᵐ ω ∂halfOrthantProb d p,
      ∀ (y : Fin d → ℤ) (r : Fin d), ∃ m : ℕ, ω (y + (m : ℤ) • Pi.single r 1) = false := by
  rw [ae_all_iff]; intro y; rw [ae_all_iff]; intro r; rw [ae_iff]
  rw [show {ω : SiteConfig d | ¬ ∃ m : ℕ, ω (y + (m : ℤ) • Pi.single r 1) = false} =
      {ω : SiteConfig d | ∀ m : ℕ, ω (y + (m : ℤ) • Pi.single r 1) = true} by ext ω; simp]
  refine bernoulliHomMeasure_all_eq_zero_of_lt_one hp
    (fun m : ℕ ↦ y + (m : ℤ) • Pi.single r 1) fun m₁ m₂ h ↦ ?_
  have hr := congr_fun h r
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hr; omega

/-- Almost surely under $\mathbb{P}_p$ with $p > 0$, every downward axis ray
$\{y - m e_r : m \in \mathbb{N}\}$ contains a site in $\Omega_1$. -/
theorem ae_exists_downward_ray_true {p : unitInterval} (hp : 0 < (p : ℝ)) :
    ∀ᵐ ω ∂halfOrthantProb d p,
      ∀ (y : Fin d → ℤ) (r : Fin d), ∃ m : ℕ, ω (y - (m : ℤ) • Pi.single r 1) = true := by
  rw [ae_all_iff]; intro y; rw [ae_all_iff]; intro r; rw [ae_iff]
  have hsymm_lt : (unitInterval.symm p : ℝ) < 1 := by rw [unitInterval.coe_symm_eq]; linarith
  let f : ℕ → Fin d → ℤ := fun m ↦ y - (m : ℤ) • Pi.single r 1
  have hmset : MeasurableSet {ω : SiteConfig d | ∀ m : ℕ, ω (f m) = true} := by
    rw [show {ω : SiteConfig d | ∀ m : ℕ, ω (f m) = true} =
        ⋂ m : ℕ, (fun ω : SiteConfig d ↦ ω (f m)) ⁻¹' {true} by ext ω; simp]
    exact MeasurableSet.iInter fun m ↦
      (measurableSet_singleton true).preimage (measurable_pi_apply _)
  have hpre : flipConfig ⁻¹' {ω : SiteConfig d | ∀ m : ℕ, ω (f m) = true} =
      {ω : SiteConfig d | ¬ ∃ m : ℕ, ω (f m) = true} := by ext ω; simp [flipConfig_apply]
  change halfOrthantProb d p {ω : SiteConfig d | ¬ ∃ m : ℕ, ω (f m) = true} = 0
  rw [← hpre, halfOrthantProb_def, ← Measure.map_apply measurable_flipConfig hmset,
    map_flipConfig_bernoulliHomMeasure]
  refine bernoulliHomMeasure_all_eq_zero_of_lt_one hsymm_lt f fun m₁ m₂ h ↦ ?_
  have hr := congr_fun h r
  simp only [f, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hr; omega

/-- **Lemma (`NWpaths`, orthant model)**: for $p \in (0, 1)$, almost surely under $\mathbb{P}_p$,
for all $u, v \in \mathbb{Z}^d$ and $j \in \mathrm{Fin}\,d$ there exists $k \in \mathbb{Z}$ with
$v + k e_j \in \mathcal{C}_u^{\mathrm{orthant}}(\omega)$, and when $u \le v$ we have $k \le 0$ and
$(v + k e_j)_j \le u_j$. -/
theorem ae_exists_add_axis_mem_orthantCluster {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    ∀ᵐ ω ∂halfOrthantProb d p, ∀ (u v : Fin d → ℤ) (j : Fin d),
      ∃ k : ℤ, v + k • Pi.single j (1 : ℤ) ∈ orthantCluster ω u ∧
        (u ≤ v → k ≤ 0 ∧ (v + k • (Pi.single j (1 : ℤ) : Fin d → ℤ)) j ≤ u j) := by
  filter_upwards [ae_exists_upward_ray_false hp1, ae_exists_downward_ray_true hp0] with
    ω hup hdown u v j
  exact exists_add_axis_mem_orthantCluster_of_rays hup hdown u v j

/-- **Lemma (`NWpaths`, half-orthant model)**: for $p \in (0, 1)$, almost surely under
$\mathbb{P}_p$, for all $u, v \in \mathbb{Z}^d$ and $j \in \mathrm{Fin}\,d$ there exists
$k \in \mathbb{Z}$ with $v + k e_j \in \mathcal{C}_u^{\mathrm{half}}(\omega)$, and when $u \le v$
we have $k \le 0$ and $(v + k e_j)_j \le u_j$. -/
theorem ae_exists_add_axis_mem_halfOrthantCluster {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    ∀ᵐ ω ∂halfOrthantProb d p, ∀ (u v : Fin d → ℤ) (j : Fin d),
      ∃ k : ℤ, v + k • Pi.single j (1 : ℤ) ∈ halfOrthantCluster ω u ∧
        (u ≤ v → k ≤ 0 ∧ (v + k • (Pi.single j (1 : ℤ) : Fin d → ℤ)) j ≤ u j) := by
  filter_upwards [ae_exists_add_axis_mem_orthantCluster hp0 hp1] with ω hω u v j
  rcases hω u v j with ⟨k, hk_mem, hk_le⟩
  exact ⟨k, orthantCluster_subset_halfOrthantCluster ω u hk_mem, hk_le⟩

end WnSePaths

/-! ### Intended-domain non-vacuity witnesses on $\mathbb{Z}^2$ -/

section NonVacuityWitnesses

/-- Concrete two-dimensional witness on `Fin 2 → ℤ`: exhibits site configurations $\omega_1,
\omega_2$ and $x, y \in [-1, 1]^2$ with $\mathcal{C}_x^{\mathrm{orthant}}(\omega_1) \subsetneq
\mathcal{C}_x^{\mathrm{half}}(\omega_1)$, $(\mathcal{C}_x^{\mathrm{orthant}}(\omega_1))_+ =
\mathcal{C}_x^{\mathrm{half}}(\omega_1)$, and $x$ pivotal for $x \to y_-$ in $[-1, 1]^2$ under
$\omega_2$. -/
theorem exists_nontrivial_orthant_halfOrthant_and_pivotal_witness :
    ∃ (ω₁ ω₂ : SiteConfig 2) (a b x y u : Fin 2 → ℤ),
      x ∈ Set.Icc a b ∧ y ∈ Set.Icc a b ∧
      orthantCluster ω₁ x ⊂ halfOrthantCluster ω₁ x ∧
      {z | ∃ w ∈ orthantCluster ω₁ x, w ≤ z} = halfOrthantCluster ω₁ x ∧
      IsPivotalFor (Set.Icc a b) x y u ω₂ := by
  let ω₁ : SiteConfig 2 := fun z ↦ decide (0 < z 0)
  let ω₂ : SiteConfig 2 := fun z ↦ decide (z ≠ 0)
  let a : Fin 2 → ℤ := fun _ ↦ -1
  let b : Fin 2 → ℤ := fun _ ↦ 1
  let x : Fin 2 → ℤ := 0
  let y : Fin 2 → ℤ := -Pi.single 0 1
  have hx_mem : x ∈ Set.Icc a b := ⟨fun _ ↦ by simp [a, x], fun _ ↦ by simp [b, x]⟩
  have hy_mem : y ∈ Set.Icc a b :=
    ⟨fun i ↦ by fin_cases i <;> simp [a, y], fun i ↦ by fin_cases i <;> simp [b, y]⟩
  refine ⟨ω₁, ω₂, a, b, x, y, x, hx_mem, hy_mem, ?_,
    upperClosure_orthantCluster_eq_halfOrthantCluster ω₁ x, ?_⟩
  · refine ⟨orthantCluster_subset_halfOrthantCluster ω₁ x, fun hsub ↦ ?_⟩
    have h10_half : Pi.single (0 : Fin 2) (1 : ℤ) ∈ halfOrthantCluster ω₁ x := by
      have hstep : halfOrthantStep ω₁ x (x + Pi.single 0 1) := halfOrthantStep_add_single ω₁ x 0
      rw [show x + Pi.single 0 1 = Pi.single (0 : Fin 2) (1 : ℤ) from zero_add _] at hstep
      exact Relation.ReflTransGen.single hstep
    have hle0 : ∀ z : Fin 2 → ℤ, z ∈ orthantCluster ω₁ x → z 0 ≤ 0 := by
      intro z hz; induction hz with
      | refl => simp [x]
      | @tail v w _ hstep ih =>
        have hωv : ω₁ v = false := by simp [ω₁]; omega
        rw [envStep_def, hωv] at hstep
        simp only [Bool.false_eq_true, ↓reduceIte, mem_negDirs] at hstep
        rcases hstep with ⟨i, hi⟩
        rw [show w = v - Pi.single i 1 by rw [← sub_add_cancel w v, hi, neg_add_eq_sub]]
        by_cases hi0 : i = 0
        · subst hi0; simp only [Pi.sub_apply, Pi.single_eq_same]; omega
        · simp only [Pi.sub_apply, Pi.single_eq_of_ne (Ne.symm hi0), sub_zero]; exact ih
    have hcontra := hle0 _ (hsub h10_half)
    simp at hcontra
  · refine ⟨hx_mem, ?_, ?_⟩
    · rw [Set.disjoint_left]; intro z hz hzy
      have hge0 : ∀ w : Fin 2 → ℤ,
          w ∈ halfOrthantClusterIn (Set.Icc a b) (setCoord ω₂ x true) x → x ≤ w := by
        intro w hw; induction hw with
        | refl => exact le_rfl
        | @tail u v _ hstep ih =>
          have hωu : setCoord ω₂ x true u = true := by
            by_cases hux : u = x
            · subst hux; simp
            · rw [setCoord_of_ne ω₂ true hux]; simp [ω₂, hux, x]
          have hstep' := hstep.2.2; rw [envStep_def, hωu] at hstep'
          simp only [↓reduceIte, mem_posDirs] at hstep'
          rcases hstep' with ⟨i, hi⟩
          rw [show v = u + Pi.single i 1 by rw [← sub_add_cancel v u, hi, add_comm]]
          exact ih.trans fun j ↦ by by_cases hji : j = i <;> simp [hji]
      have hxle : x 0 ≤ z 0 := hge0 z hz 0
      have hzle : z 0 ≤ y 0 := hzy 0
      simp [x, y] at hxle hzle; omega
    · rw [Set.not_disjoint_iff]; refine ⟨y, ?_, Set.mem_Iic.mpr le_rfl⟩
      have hsub : halfOrthantStep (setCoord ω₂ x false) x y := by
        have hstep := halfOrthantStep_sub_single (setCoord_same ω₂ x false) 0
        rwa [show x - Pi.single 0 1 = y from by simp [x, y]] at hstep
      exact Relation.ReflTransGen.single (⟨hx_mem, hy_mem, hsub⟩ :
        halfOrthantStepIn (Set.Icc a b) (setCoord ω₂ x false) x y)

end NonVacuityWitnesses

end Papers.arxiv_2208_13115
