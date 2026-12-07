module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Flint, Nick Golding, Peter Vesk, Yan
   Wang, Aihua Xia, "The saturated pairwise interaction Gibbs point process as a joint species
   distribution model", arXiv:2205.03967 (v2), https://arxiv.org/abs/2205.03967, DOI:
   https://doi.org/10.1111/rssc.12596. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ENat.Basic

/-!
# Potential Functions and Saturated Pairwise Interaction Sums (`arXiv:2205.03967v2`, §2.1–§2.3)

Formalizes the state space, configuration sub-filtering, short- and medium-range potential function
axioms, the five canonical potential families of Table 1 (`tab:potentials`), and the unmarked and
marked saturated interaction functionals (`eq:unMarkedU`, `eq:markedU`, `eq:unMarkedV`,
`eq:markedV`) with saturation parameter $N \in \mathbb{N} \cup \{\infty\}$ (`ℕ∞`) of Flint,
Golding, Vesk, Wang, and Xia (`arXiv:2205.03967v2`).

## Main declarations

- `Papers.«arxiv-2205.03967».Plane`: the Euclidean plane $\mathbb{R}^2$
  (`EuclideanSpace ℝ (Fin 2)`).
- `Papers.«arxiv-2205.03967».Individual`: a marked individual
  $(x, i, m) \in \mathbb{R}^2 \times \{1, \dots, p\} \times \mathbb{R}$.
- `Papers.«arxiv-2205.03967».IsAdmissibleConfig`: finite configuration $\omega \in \mathcal{N}$
  supported in a bounded observation window $W \subset \mathbb{R}^2$.
- `Papers.«arxiv-2205.03967».speciesSubconfig`, `otherSpeciesSubconfig`,
  `exceptTwoSpeciesSubconfig`: species-filtered sub-configurations $\omega_i$, $\omega_{-i_0}$,
  and $\omega_{-\{i_0, i_1\}}$.
- `Papers.«arxiv-2205.03967».IsShortRangePotential`, `IsMediumRangePotential`: axiomatic conditions
  for short-range potentials $\varphi_{R^{\mathrm{S}}}$ and medium-range potentials
  $\psi_{R^{\mathrm{M}} \leftrightarrow R^{\mathrm{L}}}$ (§2.2).
- `Papers.«arxiv-2205.03967».expPotential`, `squareBumpPotential`, `stepPotential`,
  `normalPotential`, `geyerPotential`: the five potential function families in Table 1
  (`tab:potentials`) together with proofs that each satisfies the corresponding short- or
  medium-range specification.
- `Papers.«arxiv-2205.03967».saturatedSubconfigs`, `saturatedSum`: saturated sub-configuration
  family $S(\omega, N) = \{\eta \subseteq \omega : |\eta| \le N\}$ for $N : \mathbb{N}^\infty$ and
  maximum $N$-neighbour sum.
- `Papers.«arxiv-2205.03967».unmarkedU`, `markedU`, `unmarkedV`, `markedV`: unmarked and marked
  short- and medium-range saturated interaction functions (`eq:unMarkedU`–`eq:markedV`).

## Source correspondence

- `main.tex`:
  - §2.1 (lines 170–194): `Plane`, `Individual`, `IsAdmissibleConfig`, `speciesSubconfig`,
    `otherSpeciesSubconfig`, `exceptTwoSpeciesSubconfig`.
  - §2.2, `\label{subsec:potential}`, `\label{tab:potentials}` (lines 195–343):
    `IsShortRangePotential`, `IsMediumRangePotential`, `expPotential`, `squareBumpPotential`,
    `stepPotential`, `normalPotential`, `geyerPotential`,
    `isShortRangePotential_expPotential`, `isShortRangePotential_squareBumpPotential`,
    `isShortRangePotential_stepPotential`, `isMediumRangePotential_normalPotential`,
    `isMediumRangePotential_geyerPotential`.
  - §2.3, `\label{eq:unMarkedU}`, `\label{eq:markedU}`, `\label{eq:unMarkedV}`,
    `\label{eq:markedV}` (lines 372–408): `saturatedSubconfigs`, `saturatedSum`, `unmarkedU`,
    `markedU`, `unmarkedV`, `markedV`.
-/

public section

namespace Papers.arxiv_2205_03967

open Finset Real

/-! ### §2.1 State space and species sub-configurations -/

/-- The spatial domain $\mathbb{R}^2$ modeled as `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- An individual $(x, i, m) \in \mathbb{R}^2 \times \mathrm{Fin}\ p \times \mathbb{R}$ consisting
of a planar location $x$, species label $i$, and real mark $m \in \mathbb{R}$. -/
abbrev Individual (p : ℕ) : Type := Plane × Fin p × ℝ

/-- Spatial location $x \in \mathbb{R}^2$ of a marked individual $z = (x, i, m)$. -/
def indLoc {p : ℕ} (z : Individual p) : Plane := z.1

/-- Species index $i \in \mathrm{Fin}\ p$ of a marked individual $z = (x, i, m)$. -/
def indSpecies {p : ℕ} (z : Individual p) : Fin p := z.2.1

/-- Real mark $m \in \mathbb{R}$ of a marked individual $z = (x, i, m)$. -/
def indMark {p : ℕ} (z : Individual p) : ℝ := z.2.2

theorem indLoc_def {p : ℕ} (z : Individual p) : indLoc z = z.1 := (rfl)

theorem indSpecies_def {p : ℕ} (z : Individual p) : indSpecies z = z.2.1 := (rfl)

theorem indMark_def {p : ℕ} (z : Individual p) : indMark z = z.2.2 := (rfl)

@[simp]
theorem indLoc_mk {p : ℕ} (x : Plane) (i : Fin p) (m : ℝ) :
    indLoc (x, i, m) = x := (rfl)

@[simp]
theorem indSpecies_mk {p : ℕ} (x : Plane) (i : Fin p) (m : ℝ) :
    indSpecies (x, i, m) = i := (rfl)

@[simp]
theorem indMark_mk {p : ℕ} (x : Plane) (i : Fin p) (m : ℝ) :
    indMark (x, i, m) = m := (rfl)

/-- A finite configuration $\omega \in \mathcal{N}$ is admissible on a window $W \subseteq
\mathbb{R}^2$ if every individual in $\omega$ has its location in $W$. -/
def IsAdmissibleConfig {p : ℕ} (W : Set Plane) (ω : Finset (Individual p)) : Prop :=
  ∀ z ∈ ω, indLoc z ∈ W

theorem isAdmissibleConfig_iff {p : ℕ} (W : Set Plane) (ω : Finset (Individual p)) :
    IsAdmissibleConfig W ω ↔ ∀ z ∈ ω, indLoc z ∈ W := Iff.rfl

@[simp]
theorem isAdmissibleConfig_empty {p : ℕ} (W : Set Plane) :
    IsAdmissibleConfig W (∅ : Finset (Individual p)) := by
  intro z hz
  exact False.elim (notMem_empty z hz)

/-- The sub-configuration $\omega_i := \{(x, k, m) \in \omega : k = i\}$ consisting of all
individuals in $\omega$ of species $i$. -/
def speciesSubconfig {p : ℕ} (ω : Finset (Individual p)) (i : Fin p) :
    Finset (Individual p) :=
  ω.filter (fun z ↦ indSpecies z = i)

/-- The sub-configuration $\omega_{-i_0} := \{(x, k, m) \in \omega : k \ne i_0\}$ consisting of all
individuals in $\omega$ of species other than $i_0$. -/
def otherSpeciesSubconfig {p : ℕ} (ω : Finset (Individual p)) (i₀ : Fin p) :
    Finset (Individual p) :=
  ω.filter (fun z ↦ indSpecies z ≠ i₀)

/-- The sub-configuration $\omega_{-\{i_0, i_1\}}$ consisting of all individuals in $\omega$ of
species neither $i_0$ nor $i_1$. -/
def exceptTwoSpeciesSubconfig {p : ℕ} (ω : Finset (Individual p)) (i₀ i₁ : Fin p) :
    Finset (Individual p) :=
  ω.filter (fun z ↦ indSpecies z ≠ i₀ ∧ indSpecies z ≠ i₁)

theorem speciesSubconfig_def {p : ℕ} (ω : Finset (Individual p)) (i : Fin p) :
    speciesSubconfig ω i = ω.filter (fun z ↦ indSpecies z = i) := (rfl)

theorem otherSpeciesSubconfig_def {p : ℕ} (ω : Finset (Individual p)) (i₀ : Fin p) :
    otherSpeciesSubconfig ω i₀ = ω.filter (fun z ↦ indSpecies z ≠ i₀) := (rfl)

theorem exceptTwoSpeciesSubconfig_def {p : ℕ} (ω : Finset (Individual p)) (i₀ i₁ : Fin p) :
    exceptTwoSpeciesSubconfig ω i₀ i₁ =
      ω.filter (fun z ↦ indSpecies z ≠ i₀ ∧ indSpecies z ≠ i₁) := (rfl)

@[simp]
theorem mem_speciesSubconfig {p : ℕ} {ω : Finset (Individual p)} {i : Fin p} {z : Individual p} :
    z ∈ speciesSubconfig ω i ↔ z ∈ ω ∧ indSpecies z = i :=
  mem_filter

@[simp]
theorem mem_otherSpeciesSubconfig {p : ℕ} {ω : Finset (Individual p)} {i₀ : Fin p}
    {z : Individual p} :
    z ∈ otherSpeciesSubconfig ω i₀ ↔ z ∈ ω ∧ indSpecies z ≠ i₀ :=
  mem_filter

@[simp]
theorem mem_exceptTwoSpeciesSubconfig {p : ℕ} {ω : Finset (Individual p)} {i₀ i₁ : Fin p}
    {z : Individual p} :
    z ∈ exceptTwoSpeciesSubconfig ω i₀ i₁ ↔
      z ∈ ω ∧ indSpecies z ≠ i₀ ∧ indSpecies z ≠ i₁ :=
  mem_filter

@[simp]
theorem speciesSubconfig_empty {p : ℕ} (i : Fin p) :
    speciesSubconfig (∅ : Finset (Individual p)) i = ∅ :=
  filter_empty _

@[simp]
theorem otherSpeciesSubconfig_empty {p : ℕ} (i₀ : Fin p) :
    otherSpeciesSubconfig (∅ : Finset (Individual p)) i₀ = ∅ :=
  filter_empty _

@[simp]
theorem exceptTwoSpeciesSubconfig_empty {p : ℕ} (i₀ i₁ : Fin p) :
    exceptTwoSpeciesSubconfig (∅ : Finset (Individual p)) i₀ i₁ = ∅ :=
  filter_empty _

theorem speciesSubconfig_subset {p : ℕ} (ω : Finset (Individual p)) (i : Fin p) :
    speciesSubconfig ω i ⊆ ω :=
  filter_subset _ ω

theorem speciesSubconfig_mono {p : ℕ} {ω η : Finset (Individual p)} (h : ω ⊆ η) (i : Fin p) :
    speciesSubconfig ω i ⊆ speciesSubconfig η i :=
  filter_subset_filter _ h

theorem speciesSubconfig_insert_of_eq {p : ℕ} [DecidableEq (Individual p)]
    (ω : Finset (Individual p)) (z : Individual p) {i : Fin p} (hz : indSpecies z = i) :
    speciesSubconfig (insert z ω) i = insert z (speciesSubconfig ω i) := by
  simp [speciesSubconfig, filter_insert, hz]

theorem speciesSubconfig_insert_of_ne {p : ℕ} [DecidableEq (Individual p)]
    (ω : Finset (Individual p)) (z : Individual p) {i : Fin p} (hz : indSpecies z ≠ i) :
    speciesSubconfig (insert z ω) i = speciesSubconfig ω i := by
  simp [speciesSubconfig, filter_insert, hz]

theorem speciesSubconfig_erase {p : ℕ} [DecidableEq (Individual p)]
    (ω : Finset (Individual p)) (z : Individual p) (i : Fin p) :
    speciesSubconfig (ω.erase z) i = (speciesSubconfig ω i).erase z :=
  filter_erase _ _ _

theorem speciesSubconfig_erase_of_ne {p : ℕ} [DecidableEq (Individual p)]
    (ω : Finset (Individual p)) {z : Individual p} {i : Fin p} (hz : indSpecies z ≠ i) :
    speciesSubconfig (ω.erase z) i = speciesSubconfig ω i := by
  rw [speciesSubconfig_erase, erase_eq_of_notMem]
  simp [hz]

theorem speciesSubconfig_union {p : ℕ} [DecidableEq (Individual p)]
    (ω₁ ω₂ : Finset (Individual p)) (i : Fin p) :
    speciesSubconfig (ω₁ ∪ ω₂) i = speciesSubconfig ω₁ i ∪ speciesSubconfig ω₂ i :=
  filter_union _ _ _

theorem disjoint_speciesSubconfig {p : ℕ} (ω : Finset (Individual p)) {i j : Fin p} (h : i ≠ j) :
    Disjoint (speciesSubconfig ω i) (speciesSubconfig ω j) := by
  rw [disjoint_left]
  intro z hzi hzj
  rw [mem_speciesSubconfig] at hzi hzj
  exact h (hzi.2.symm.trans hzj.2)

theorem disjoint_speciesSubconfig_otherSpeciesSubconfig {p : ℕ} (ω : Finset (Individual p))
    (i₀ : Fin p) :
    Disjoint (speciesSubconfig ω i₀) (otherSpeciesSubconfig ω i₀) := by
  rw [disjoint_left]
  intro z h₁ h₂
  rw [mem_speciesSubconfig] at h₁
  rw [mem_otherSpeciesSubconfig] at h₂
  exact h₂.2 h₁.2

theorem speciesSubconfig_union_otherSpeciesSubconfig {p : ℕ} [DecidableEq (Individual p)]
    (ω : Finset (Individual p)) (i₀ : Fin p) :
    speciesSubconfig ω i₀ ∪ otherSpeciesSubconfig ω i₀ = ω :=
  filter_union_filter_not_eq _ ω

/-- Summing a function over all individuals in $\omega$ equals the double sum over species
$i \in \mathrm{Fin}\ p$ and individuals in $\omega_i$. -/
theorem sum_speciesSubconfig {p : ℕ} {M : Type*} [AddCommMonoid M]
    (ω : Finset (Individual p)) (f : Individual p → M) :
    (∑ i : Fin p, ∑ z ∈ speciesSubconfig ω i, f z) = ∑ z ∈ ω, f z := by
  classical
  rw [← sum_biUnion]
  · congr 1
    ext z
    simp [speciesSubconfig]
  · intro i _ j _ hij
    exact disjoint_speciesSubconfig ω hij

/-- The cardinalities of the species sub-configurations $\omega_i$ sum to $|\omega|$. -/
theorem sum_card_speciesSubconfig {p : ℕ} (ω : Finset (Individual p)) :
    (∑ i : Fin p, (speciesSubconfig ω i).card) = ω.card := by
  simpa using sum_speciesSubconfig ω (fun _ ↦ (1 : ℕ))

/-! ### §2.2 Short- and medium-range potential functions and Table 1 families -/

/-- A short-range potential function $\varphi_{R^{\mathrm{S}}}$ with interaction radius
$R^{\mathrm{S}}$ is a $[0, 1]$-valued weakly decreasing function on $[0, \infty)$ satisfying
$\varphi_{R^{\mathrm{S}}}(0) = 1$, $\varphi_{R^{\mathrm{S}}}(r) \ge 1/2$ for $0 \le r \le
R^{\mathrm{S}}$, and $\varphi_{R^{\mathrm{S}}}(r) < 1/2$ for $r > R^{\mathrm{S}}$
(`main.tex` §2.2, lines 200–201). -/
def IsShortRangePotential (R_S : ℝ) (φ : ℝ → ℝ) : Prop :=
  (∀ r ≥ 0, φ r ∈ Set.Icc (0 : ℝ) 1) ∧
  AntitoneOn φ (Set.Ici 0) ∧
  φ 0 = 1 ∧
  (∀ r ∈ Set.Icc 0 R_S, (1 / 2 : ℝ) ≤ φ r) ∧
  (∀ r > R_S, φ r < 1 / 2)

@[simp]
theorem isShortRangePotential_iff (R_S : ℝ) (φ : ℝ → ℝ) :
    IsShortRangePotential R_S φ ↔
      (∀ r ≥ 0, φ r ∈ Set.Icc (0 : ℝ) 1) ∧
      AntitoneOn φ (Set.Ici 0) ∧
      φ 0 = 1 ∧
      (∀ r ∈ Set.Icc 0 R_S, (1 / 2 : ℝ) ≤ φ r) ∧
      (∀ r > R_S, φ r < 1 / 2) := Iff.rfl

/-- A medium-range potential function $\psi_{R^{\mathrm{M}} \leftrightarrow R^{\mathrm{L}}}$ with
medium-range radius $R^{\mathrm{M}}$ and long-range radius $R^{\mathrm{L}}$ is a $[0, 1]$-valued
function on $[0, \infty)$ satisfying $1/2 \le \psi(r) \le 1$ for $R^{\mathrm{M}} \le r \le
R^{\mathrm{L}}$ and $0 \le \psi(r) < 1/2$ for $r \in [0, \infty) \setminus [R^{\mathrm{M}},
R^{\mathrm{L}}]$ (`main.tex` §2.2, lines 202–203). -/
def IsMediumRangePotential (R_M R_L : ℝ) (ψ : ℝ → ℝ) : Prop :=
  (∀ r ≥ 0, ψ r ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ r ∈ Set.Icc R_M R_L, (1 / 2 : ℝ) ≤ ψ r ∧ ψ r ≤ 1) ∧
  (∀ r ≥ 0, r ∉ Set.Icc R_M R_L → 0 ≤ ψ r ∧ ψ r < 1 / 2)

@[simp]
theorem isMediumRangePotential_iff (R_M R_L : ℝ) (ψ : ℝ → ℝ) :
    IsMediumRangePotential R_M R_L ψ ↔
      (∀ r ≥ 0, ψ r ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ r ∈ Set.Icc R_M R_L, (1 / 2 : ℝ) ≤ ψ r ∧ ψ r ≤ 1) ∧
      (∀ r ≥ 0, r ∉ Set.Icc R_M R_L → 0 ≤ ψ r ∧ ψ r < 1 / 2) := Iff.rfl

/-- Exponential short-range potential
$\varphi_{R^{\mathrm{S}}}(r) = \exp(-r \ln(2) / R^{\mathrm{S}})$ from Table 1
(`tab:potentials`, row 1). -/
noncomputable def expPotential (R_S r : ℝ) : ℝ :=
  Real.exp (-r * Real.log 2 / R_S)

theorem expPotential_def (R_S r : ℝ) :
    expPotential R_S r = Real.exp (-r * Real.log 2 / R_S) := (rfl)

@[simp]
theorem expPotential_zero (R_S : ℝ) : expPotential R_S 0 = 1 := by
  simp [expPotential]

@[simp]
theorem expPotential_self {R_S : ℝ} (hR : R_S ≠ 0) : expPotential R_S R_S = 1 / 2 := by
  unfold expPotential
  have h : -R_S * Real.log 2 / R_S = -Real.log 2 := by
    rw [neg_mul, neg_div, mul_div_cancel_left₀ _ hR]
  rw [h, Real.exp_neg, Real.exp_log (by norm_num), one_div]

/-- Square-bump short-range potential
$\varphi_{R^{\mathrm{S}}}(r) = 1 - \exp(-(R^{\mathrm{S}})^2 \ln(2) / r^2)$ (with continuous value
$1$ at $r = 0$) from Table 1 (`tab:potentials`, row 2). -/
noncomputable def squareBumpPotential (R_S r : ℝ) : ℝ :=
  if r = 0 then 1 else 1 - Real.exp (-(R_S ^ 2) * Real.log 2 / (r ^ 2))

theorem squareBumpPotential_def (R_S r : ℝ) :
    squareBumpPotential R_S r =
      if r = 0 then 1 else 1 - Real.exp (-(R_S ^ 2) * Real.log 2 / (r ^ 2)) := (rfl)

@[simp]
theorem squareBumpPotential_zero (R_S : ℝ) : squareBumpPotential R_S 0 = 1 := by
  simp [squareBumpPotential]

@[simp]
theorem squareBumpPotential_self {R_S : ℝ} (hR : R_S ≠ 0) :
    squareBumpPotential R_S R_S = 1 / 2 := by
  simp only [squareBumpPotential, hR, ↓reduceIte]
  have hsq : R_S ^ 2 ≠ 0 := pow_ne_zero 2 hR
  have h : -(R_S ^ 2) * Real.log 2 / (R_S ^ 2) = -Real.log 2 := by
    rw [neg_mul, neg_div, mul_div_cancel_left₀ _ hsq]
  rw [h, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- Step short-range potential $\varphi_{R^{\mathrm{S}}}(r) = \mathbf{1}_{[0, R^{\mathrm{S}}]}(r)$
from Table 1 (`tab:potentials`, row 3). -/
noncomputable def stepPotential (R_S r : ℝ) : ℝ :=
  by classical exact if r ∈ Set.Icc 0 R_S then 1 else 0

theorem stepPotential_def (R_S r : ℝ) :
    stepPotential R_S r = (by classical exact if r ∈ Set.Icc 0 R_S then 1 else 0) := (rfl)

@[simp]
theorem stepPotential_of_mem {R_S r : ℝ} (hr : r ∈ Set.Icc 0 R_S) :
    stepPotential R_S r = 1 := by
  classical
  simp [stepPotential, hr]

@[simp]
theorem stepPotential_of_notMem {R_S r : ℝ} (hr : r ∉ Set.Icc 0 R_S) :
    stepPotential R_S r = 0 := by
  classical
  simp [stepPotential, hr]

/-- Normal medium-range potential
$\psi_{R^{\mathrm{M}} \leftrightarrow R^{\mathrm{L}}}(r) =
\exp\bigl(-4(r - (R^{\mathrm{M}} + R^{\mathrm{L}})/2)^2 \ln(2) /
(R^{\mathrm{L}} - R^{\mathrm{M}})^2\bigr)$
from Table 1 (`tab:potentials`, row 4). -/
noncomputable def normalPotential (R_M R_L r : ℝ) : ℝ :=
  Real.exp (-4 * (r - (R_M + R_L) / 2) ^ 2 * Real.log 2 / (R_L - R_M) ^ 2)

theorem normalPotential_def (R_M R_L r : ℝ) :
    normalPotential R_M R_L r =
      Real.exp (-4 * (r - (R_M + R_L) / 2) ^ 2 * Real.log 2 / (R_L - R_M) ^ 2) := (rfl)

@[simp]
theorem normalPotential_midpoint (R_M R_L : ℝ) :
    normalPotential R_M R_L ((R_M + R_L) / 2) = 1 := by
  simp [normalPotential]

@[simp]
theorem normalPotential_left {R_M R_L : ℝ} (hR : R_M ≠ R_L) :
    normalPotential R_M R_L R_M = 1 / 2 := by
  unfold normalPotential
  have hsub : R_L - R_M ≠ 0 := sub_ne_zero.mpr hR.symm
  have hsq : (R_L - R_M) ^ 2 ≠ 0 := pow_ne_zero 2 hsub
  have hnum : -4 * (R_M - (R_M + R_L) / 2) ^ 2 = -((R_L - R_M) ^ 2) := by ring
  rw [hnum, neg_mul, neg_div, mul_div_cancel_left₀ _ hsq, Real.exp_neg,
    Real.exp_log (by norm_num), one_div]

@[simp]
theorem normalPotential_right {R_M R_L : ℝ} (hR : R_M ≠ R_L) :
    normalPotential R_M R_L R_L = 1 / 2 := by
  unfold normalPotential
  have hsub : R_L - R_M ≠ 0 := sub_ne_zero.mpr hR.symm
  have hsq : (R_L - R_M) ^ 2 ≠ 0 := pow_ne_zero 2 hsub
  have hnum : -4 * (R_L - (R_M + R_L) / 2) ^ 2 = -((R_L - R_M) ^ 2) := by ring
  rw [hnum, neg_mul, neg_div, mul_div_cancel_left₀ _ hsq, Real.exp_neg,
    Real.exp_log (by norm_num), one_div]

/-- Geyer medium-range potential
$\psi_{R^{\mathrm{M}} \leftrightarrow R^{\mathrm{L}}}(r) =
\mathbf{1}_{[R^{\mathrm{M}}, R^{\mathrm{L}}]}(r)$ from Table 1 (`tab:potentials`, row 5). -/
noncomputable def geyerPotential (R_M R_L r : ℝ) : ℝ :=
  by classical exact if r ∈ Set.Icc R_M R_L then 1 else 0

theorem geyerPotential_def (R_M R_L r : ℝ) :
    geyerPotential R_M R_L r = (by classical exact if r ∈ Set.Icc R_M R_L then 1 else 0) := (rfl)

@[simp]
theorem geyerPotential_of_mem {R_M R_L r : ℝ} (hr : r ∈ Set.Icc R_M R_L) :
    geyerPotential R_M R_L r = 1 := by
  classical
  simp [geyerPotential, hr]

@[simp]
theorem geyerPotential_of_notMem {R_M R_L r : ℝ} (hr : r ∉ Set.Icc R_M R_L) :
    geyerPotential R_M R_L r = 0 := by
  classical
  simp [geyerPotential, hr]

/-- The exponential potential $\exp(-r \ln(2) / R^{\mathrm{S}})$ satisfies all conditions of a
short-range potential for $R^{\mathrm{S}} > 0$ (`tab:potentials`, row 1). -/
theorem isShortRangePotential_expPotential {R_S : ℝ} (hR : 0 < R_S) :
    IsShortRangePotential R_S (expPotential R_S) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, expPotential_zero R_S, ?_, ?_⟩
  · intro r hr
    refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [expPotential, Real.exp_le_one_iff, div_nonpos_iff]
    right
    exact ⟨by nlinarith, hR.le⟩
  · intro r₁ _ r₂ _ hr
    unfold expPotential
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (by nlinarith) hR.le
  · intro r hr
    rcases hr with ⟨_, hrR⟩
    have h1 : -Real.log 2 ≤ -r * Real.log 2 / R_S := by
      rw [le_div_iff₀ hR]
      nlinarith
    have h2 : Real.exp (-Real.log 2) ≤ expPotential R_S r := Real.exp_le_exp.mpr h1
    rw [Real.exp_neg, Real.exp_log (by norm_num), inv_eq_one_div] at h2
    exact h2
  · intro r hr
    have h1 : -r * Real.log 2 / R_S < -Real.log 2 := by
      rw [div_lt_iff₀ hR]
      nlinarith
    have h2 : expPotential R_S r < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr h1
    rw [Real.exp_neg, Real.exp_log (by norm_num), inv_eq_one_div] at h2
    exact h2

/-- The square-bump potential $1 - \exp(-(R^{\mathrm{S}})^2 \ln(2) / r^2)$ satisfies all conditions
of a short-range potential for $R^{\mathrm{S}} > 0$ (`tab:potentials`, row 2). -/
theorem isShortRangePotential_squareBumpPotential {R_S : ℝ} (hR : 0 < R_S) :
    IsShortRangePotential R_S (squareBumpPotential R_S) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR2 : 0 < R_S ^ 2 := sq_pos_of_pos hR
  have hIcc : ∀ r ≥ 0, squareBumpPotential R_S r ∈ Set.Icc (0 : ℝ) 1 := by
    intro r _
    unfold squareBumpPotential
    split_ifs with hr0
    · exact ⟨zero_le_one, le_rfl⟩
    · have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr0
      have hexp_le : Real.exp (-(R_S ^ 2) * Real.log 2 / r ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff, div_nonpos_iff]
        right
        exact ⟨by nlinarith, hr2.le⟩
      have hexp_pos : 0 < Real.exp (-(R_S ^ 2) * Real.log 2 / r ^ 2) := Real.exp_pos _
      exact ⟨by linarith, by linarith⟩
  refine ⟨hIcc, ?_, squareBumpPotential_zero R_S, ?_, ?_⟩
  · intro r₁ hr₁ r₂ hr₂ hr
    rw [Set.mem_Ici] at hr₁ hr₂
    by_cases h₁ : r₁ = 0
    · rw [h₁, squareBumpPotential_zero]
      exact (hIcc r₂ hr₂).2
    · have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁ (Ne.symm h₁)
      have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hr₁_pos hr
      have h₂ : r₂ ≠ 0 := hr₂_pos.ne'
      simp only [squareBumpPotential, h₁, h₂, ↓reduceIte]
      have hr_sq : r₁ ^ 2 ≤ r₂ ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hr₁_pos, abs_of_pos hr₂_pos]; exact hr)
      have hnum : 0 ≤ (R_S ^ 2) * Real.log 2 := by positivity
      have hdiv : (R_S ^ 2) * Real.log 2 / r₂ ^ 2 ≤ (R_S ^ 2) * Real.log 2 / r₁ ^ 2 :=
        div_le_div_of_nonneg_left hnum (sq_pos_of_pos hr₁_pos) hr_sq
      have hneg : -(R_S ^ 2) * Real.log 2 / r₁ ^ 2 ≤ -(R_S ^ 2) * Real.log 2 / r₂ ^ 2 := by
        simp only [neg_mul, neg_div]
        exact neg_le_neg hdiv
      linarith [Real.exp_le_exp.mpr hneg]
  · intro r hr
    rcases hr with ⟨hr0, hrR⟩
    unfold squareBumpPotential
    split_ifs with h0
    · norm_num
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm h0)
      have hr_sq : r ^ 2 ≤ R_S ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hr_pos, abs_of_pos hR]; exact hrR)
      have h1 : -(R_S ^ 2) * Real.log 2 / r ^ 2 ≤ -Real.log 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]
        nlinarith
      have h2 : Real.exp (-(R_S ^ 2) * Real.log 2 / r ^ 2) ≤ 1 / 2 := by
        calc Real.exp (-(R_S ^ 2) * Real.log 2 / r ^ 2)
            ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr h1
          _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      linarith
  · intro r hr
    have hr_pos : 0 < r := lt_trans hR hr
    simp only [squareBumpPotential, hr_pos.ne', ↓reduceIte]
    have hr_sq : R_S ^ 2 < r ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos hR, abs_of_pos hr_pos]; exact hr)
    have h1 : -Real.log 2 < -(R_S ^ 2) * Real.log 2 / r ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hr_pos)]
      nlinarith
    have h2 : 1 / 2 < Real.exp (-(R_S ^ 2) * Real.log 2 / r ^ 2) := by
      calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
            rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
        _ < Real.exp (-(R_S ^ 2) * Real.log 2 / r ^ 2) := Real.exp_lt_exp.mpr h1
    linarith

/-- The step potential $\mathbf{1}_{[0, R^{\mathrm{S}}]}(r)$ satisfies all conditions of a
short-range potential for $R^{\mathrm{S}} \ge 0$ (`tab:potentials`, row 3). -/
theorem isShortRangePotential_stepPotential {R_S : ℝ} (hR : 0 ≤ R_S) :
    IsShortRangePotential R_S (stepPotential R_S) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r _
    unfold stepPotential
    split_ifs <;> constructor <;> norm_num
  · intro r₁ hr₁ r₂ hr₂ hr
    rw [Set.mem_Ici] at hr₁ hr₂
    unfold stepPotential
    split_ifs with h₂ h₁ h₁
    · exact le_rfl
    · exfalso
      exact h₁ ⟨hr₁, le_trans hr h₂.2⟩
    · norm_num
    · exact le_rfl
  · simp [stepPotential, hR]
  · intro r hr
    rw [stepPotential_of_mem hr]
    norm_num
  · intro r hr
    have hnot : r ∉ Set.Icc 0 R_S := fun h ↦ not_lt_of_ge h.2 hr
    rw [stepPotential_of_notMem hnot]
    norm_num

/-- The normal potential satisfies all conditions of a medium-range potential for
$R^{\mathrm{M}} < R^{\mathrm{L}}$ (`tab:potentials`, row 4). -/
theorem isMediumRangePotential_normalPotential {R_M R_L : ℝ} (hR : R_M < R_L) :
    IsMediumRangePotential R_M R_L (normalPotential R_M R_L) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsub : 0 < R_L - R_M := sub_pos.mpr hR
  have hsq : 0 < (R_L - R_M) ^ 2 := sq_pos_of_pos hsub
  have hIcc : ∀ r : ℝ, normalPotential R_M R_L r ∈ Set.Icc (0 : ℝ) 1 := by
    intro r
    refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [normalPotential, Real.exp_le_one_iff, div_nonpos_iff]
    right
    have h0 : 0 ≤ (r - (R_M + R_L) / 2) ^ 2 := sq_nonneg _
    exact ⟨by nlinarith, hsq.le⟩
  refine ⟨fun r _ ↦ hIcc r, ?_, ?_⟩
  · intro r hr
    rcases hr with ⟨hrM, hrL⟩
    refine ⟨?_, (hIcc r).2⟩
    have hquad : 4 * (r - (R_M + R_L) / 2) ^ 2 ≤ (R_L - R_M) ^ 2 := by
      have hprod : 0 ≤ (r - R_M) * (R_L - r) :=
        mul_nonneg (sub_nonneg.mpr hrM) (sub_nonneg.mpr hrL)
      nlinarith
    have h1 : -Real.log 2 ≤ -4 * (r - (R_M + R_L) / 2) ^ 2 * Real.log 2 / (R_L - R_M) ^ 2 := by
      rw [le_div_iff₀ hsq]
      nlinarith
    calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      _ ≤ normalPotential R_M R_L r := Real.exp_le_exp.mpr h1
  · intro r _ hrnot
    refine ⟨(hIcc r).1, ?_⟩
    have hquad : (R_L - R_M) ^ 2 < 4 * (r - (R_M + R_L) / 2) ^ 2 := by
      have hprod : (r - R_M) * (R_L - r) < 0 := by
        by_cases h1 : R_M ≤ r
        · have h2 : R_L < r := lt_of_not_ge (fun hle ↦ hrnot ⟨h1, hle⟩)
          have hpos : 0 < r - R_M := by linarith
          exact mul_neg_of_pos_of_neg hpos (sub_neg.mpr h2)
        · push Not at h1
          exact mul_neg_of_neg_of_pos (sub_neg.mpr h1) (by linarith)
      nlinarith
    have h1 : -4 * (r - (R_M + R_L) / 2) ^ 2 * Real.log 2 / (R_L - R_M) ^ 2 < -Real.log 2 := by
      rw [div_lt_iff₀ hsq]
      nlinarith
    calc normalPotential R_M R_L r
        < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr h1
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]

/-- The Geyer step potential $\mathbf{1}_{[R^{\mathrm{M}}, R^{\mathrm{L}}]}(r)$ satisfies all
conditions of a medium-range potential (`tab:potentials`, row 5). -/
theorem isMediumRangePotential_geyerPotential (R_M R_L : ℝ) :
    IsMediumRangePotential R_M R_L (geyerPotential R_M R_L) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro r _
    unfold geyerPotential
    split_ifs <;> constructor <;> norm_num
  · intro r hr
    rw [geyerPotential_of_mem hr]
    constructor <;> norm_num
  · intro r _ hrnot
    rw [geyerPotential_of_notMem hrnot]
    constructor <;> norm_num

/-! ### §2.3 Saturated sub-configurations and interaction functionals -/

/-- The family of saturated sub-configurations
$S(\omega, N) := \{\eta \subseteq \omega : |\eta| \le N\}$ for $N \in \mathbb{N} \cup \{\infty\}$
(`main.tex` §2.3, line 385). -/
def saturatedSubconfigs {α : Type*} (ω : Finset α) (N : ℕ∞) : Finset (Finset α) :=
  ω.powerset.filter (fun η ↦ (η.card : ℕ∞) ≤ N)

@[simp]
theorem mem_saturatedSubconfigs {α : Type*} {ω η : Finset α} {N : ℕ∞} :
    η ∈ saturatedSubconfigs ω N ↔ η ⊆ ω ∧ (η.card : ℕ∞) ≤ N := by
  simp [saturatedSubconfigs]

@[simp]
theorem saturatedSubconfigs_top {α : Type*} (ω : Finset α) :
    saturatedSubconfigs ω ⊤ = ω.powerset := by
  ext η
  simp

theorem empty_mem_saturatedSubconfigs {α : Type*} (ω : Finset α) (N : ℕ∞) :
    ∅ ∈ saturatedSubconfigs ω N := by
  simp

theorem saturatedSubconfigs_nonempty {α : Type*} (ω : Finset α) (N : ℕ∞) :
    (saturatedSubconfigs ω N).Nonempty :=
  ⟨∅, empty_mem_saturatedSubconfigs ω N⟩

theorem saturatedSubconfigs_mono_set {α : Type*} {ω₁ ω₂ : Finset α} (h : ω₁ ⊆ ω₂) (N : ℕ∞) :
    saturatedSubconfigs ω₁ N ⊆ saturatedSubconfigs ω₂ N := by
  intro η hη
  rw [mem_saturatedSubconfigs] at hη ⊢
  exact ⟨hη.1.trans h, hη.2⟩

theorem saturatedSubconfigs_mono_enat {α : Type*} (ω : Finset α) {N₁ N₂ : ℕ∞} (h : N₁ ≤ N₂) :
    saturatedSubconfigs ω N₁ ⊆ saturatedSubconfigs ω N₂ := by
  intro η hη
  rw [mem_saturatedSubconfigs] at hη ⊢
  exact ⟨hη.1, hη.2.trans h⟩

/-- The saturated maximum sum $\max_{\eta \in S(\omega, N)} \sum_{w \in \eta} f(w)$ over subsets of
$\omega$ of cardinality at most $N : \mathbb{N}^\infty$. -/
noncomputable def saturatedSum {α : Type*} (f : α → ℝ) (ω : Finset α) (N : ℕ∞) : ℝ :=
  by
    classical
    exact ((saturatedSubconfigs ω N).image (fun η ↦ ∑ w ∈ η, f w)).max'
      ((saturatedSubconfigs_nonempty ω N).image _)

theorem saturatedSum_def {α : Type*} (f : α → ℝ) (ω : Finset α) (N : ℕ∞) :
    saturatedSum f ω N =
      (by
        classical
        exact ((saturatedSubconfigs ω N).image (fun η ↦ ∑ w ∈ η, f w)).max'
          ((saturatedSubconfigs_nonempty ω N).image _)) := (rfl)

theorem sum_le_saturatedSum {α : Type*} (f : α → ℝ) {ω η : Finset α} {N : ℕ∞}
    (hη : η ⊆ ω) (hcard : (η.card : ℕ∞) ≤ N) :
    (∑ w ∈ η, f w) ≤ saturatedSum f ω N := by
  classical
  unfold saturatedSum
  apply le_max'
  exact mem_image_of_mem _ (mem_saturatedSubconfigs.mpr ⟨hη, hcard⟩)

theorem exists_subset_saturatedSum_eq {α : Type*} (f : α → ℝ) (ω : Finset α) (N : ℕ∞) :
    ∃ η ⊆ ω, (η.card : ℕ∞) ≤ N ∧ (∑ w ∈ η, f w) = saturatedSum f ω N := by
  classical
  have hmem := max'_mem ((saturatedSubconfigs ω N).image (fun η ↦ ∑ w ∈ η, f w))
    ((saturatedSubconfigs_nonempty ω N).image _)
  rw [mem_image] at hmem
  rcases hmem with ⟨η, hη, hsum⟩
  rw [mem_saturatedSubconfigs] at hη
  exact ⟨η, hη.1, hη.2, hsum⟩

theorem saturatedSum_le_iff {α : Type*} (f : α → ℝ) (ω : Finset α) (N : ℕ∞) (B : ℝ) :
    saturatedSum f ω N ≤ B ↔ ∀ η ⊆ ω, (η.card : ℕ∞) ≤ N → (∑ w ∈ η, f w) ≤ B := by
  classical
  unfold saturatedSum
  rw [max'_le_iff]
  constructor
  · intro h η hη hcard
    exact h _ (mem_image_of_mem _ (mem_saturatedSubconfigs.mpr ⟨hη, hcard⟩))
  · intro h y hy
    rw [mem_image] at hy
    rcases hy with ⟨η, hη, rfl⟩
    rw [mem_saturatedSubconfigs] at hη
    exact h η hη.1 hη.2

theorem saturatedSum_nonneg {α : Type*} (f : α → ℝ) (ω : Finset α) (N : ℕ∞) :
    0 ≤ saturatedSum f ω N := by
  simpa using sum_le_saturatedSum f (empty_subset ω) bot_le

@[simp]
theorem saturatedSum_empty {α : Type*} (f : α → ℝ) (N : ℕ∞) :
    saturatedSum f ∅ N = 0 := by
  apply le_antisymm
  · rw [saturatedSum_le_iff]
    intro η hη _
    rw [subset_empty.mp hη, sum_empty]
  · exact saturatedSum_nonneg f ∅ N

@[simp]
theorem saturatedSum_zero_right {α : Type*} (f : α → ℝ) (ω : Finset α) :
    saturatedSum f ω 0 = 0 := by
  apply le_antisymm
  · rw [saturatedSum_le_iff]
    intro η _ hcard
    have h0 : η.card = 0 := Nat.cast_eq_zero.mp (le_antisymm hcard bot_le)
    rw [card_eq_zero.mp h0, sum_empty]
  · exact saturatedSum_nonneg f ω 0

theorem saturatedSum_mono_set {α : Type*} (f : α → ℝ) {ω₁ ω₂ : Finset α}
    (h : ω₁ ⊆ ω₂) (N : ℕ∞) :
    saturatedSum f ω₁ N ≤ saturatedSum f ω₂ N := by
  rw [saturatedSum_le_iff]
  intro η hη hcard
  exact sum_le_saturatedSum f (hη.trans h) hcard

theorem saturatedSum_mono_enat {α : Type*} (f : α → ℝ) (ω : Finset α) {N₁ N₂ : ℕ∞}
    (h : N₁ ≤ N₂) :
    saturatedSum f ω N₁ ≤ saturatedSum f ω N₂ := by
  rw [saturatedSum_le_iff]
  intro η hη hcard
  exact sum_le_saturatedSum f hη (hcard.trans h)

theorem saturatedSum_le_mul_of_le {α : Type*} (f : α → ℝ) (ω : Finset α) (N : ℕ)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ w ∈ ω, f w ≤ B) :
    saturatedSum f ω (N : ℕ∞) ≤ (N : ℝ) * B := by
  rw [saturatedSum_le_iff]
  intro η hη hcard
  have hcard' : η.card ≤ N := Nat.cast_le.mp hcard
  calc (∑ w ∈ η, f w)
      ≤ ∑ _w ∈ η, B := sum_le_sum (fun w hw ↦ hB w (hη hw))
    _ = (η.card : ℝ) * B := by simp
    _ ≤ (N : ℝ) * B := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard') hB0

theorem saturatedSum_insert_le_add {α : Type*} [DecidableEq α] (f : α → ℝ)
    (ω : Finset α) (z₀ : α) (N : ℕ∞) (hz₀ : 0 ≤ f z₀) :
    saturatedSum f (insert z₀ ω) N ≤ saturatedSum f ω N + f z₀ := by
  rw [saturatedSum_le_iff]
  intro η hη hcard
  by_cases hz : z₀ ∈ η
  · have hsub : η.erase z₀ ⊆ ω := by
      intro w hw
      have hw' := hη (mem_of_mem_erase hw)
      rcases mem_insert.mp hw' with rfl | hwω
      · exact False.elim ((notMem_erase w η) hw)
      · exact hwω
    have hcard' : ((η.erase z₀).card : ℕ∞) ≤ N :=
      (Nat.cast_le.mpr card_erase_le).trans hcard
    have hle := sum_le_saturatedSum f hsub hcard'
    have hsum := sum_erase_add η f hz
    linarith
  · have hsub : η ⊆ ω := by
      intro w hw
      rcases mem_insert.mp (hη hw) with rfl | hwω
      · exact False.elim (hz hw)
      · exact hwω
    linarith [sum_le_saturatedSum f hsub hcard]

/-- When $f \ge 0$ on $\omega$ and $|\omega| \le N$, the saturated sum over $S(\omega, N)$ equals
the full sum $\sum_{w \in \omega} f(w)$. -/
theorem saturatedSum_eq_sum_of_card_le {α : Type*} (f : α → ℝ) (ω : Finset α) {N : ℕ∞}
    (hf : ∀ w ∈ ω, 0 ≤ f w) (hcard : (ω.card : ℕ∞) ≤ N) :
    saturatedSum f ω N = ∑ w ∈ ω, f w := by
  apply le_antisymm
  · rw [saturatedSum_le_iff]
    intro η hη _
    exact sum_le_sum_of_subset_of_nonneg hη (fun w hw _ ↦ hf w hw)
  · exact sum_le_saturatedSum f Subset.rfl hcard

/-- In the unsaturated regime $N = \infty$ (`⊤ : ℕ∞`), when $f \ge 0$ on $\omega$, the saturated
sum over $S(\omega, \infty)$ equals the full sum $\sum_{w \in \omega} f(w)$. -/
theorem saturatedSum_eq_sum_of_top {α : Type*} (f : α → ℝ) (ω : Finset α)
    (hf : ∀ w ∈ ω, 0 ≤ f w) :
    saturatedSum f ω ⊤ = ∑ w ∈ ω, f w :=
  saturatedSum_eq_sum_of_card_le f ω hf le_top

/-- For a $\{0, 1\}$-indicator function $\mathbf{1}_P$ and finite $N : \mathbb{N}$, the saturated
sum over $S(\omega, N)$ equals $\min(N, |\{w \in \omega : P(w)\}|)$ (`main.tex` §2.5.2,
lines 467–471). -/
theorem saturatedSum_boole_eq_min {α : Type*} (P : α → Prop) [DecidablePred P]
    (ω : Finset α) (N : ℕ) :
    saturatedSum (fun w ↦ if P w then (1 : ℝ) else 0) ω (N : ℕ∞) =
      ((min N (ω.filter P).card : ℕ) : ℝ) := by
  classical
  apply le_antisymm
  · rw [saturatedSum_le_iff]
    intro η hη hcard
    have hcard' : η.card ≤ N := Nat.cast_le.mp hcard
    have hsum : (∑ w ∈ η, if P w then (1 : ℝ) else 0) = ((η.filter P).card : ℝ) := by
      simp [sum_boole]
    rw [hsum, Nat.cast_le, le_min_iff]
    exact ⟨(card_filter_le η P).trans hcard', card_le_card (filter_subset_filter P hη)⟩
  · obtain ⟨η, hη_sub, hη_card⟩ :=
      exists_subset_card_eq (s := ω.filter P) (n := min N (ω.filter P).card) (min_le_right _ _)
    have hη_ω : η ⊆ ω := hη_sub.trans (filter_subset P ω)
    have hη_N : (η.card : ℕ∞) ≤ (N : ℕ∞) := Nat.cast_le.mpr (hη_card.le.trans (min_le_left _ _))
    have hsum : (∑ w ∈ η, if P w then (1 : ℝ) else 0) = ((min N (ω.filter P).card : ℕ) : ℝ) := by
      have h1 : ∀ w ∈ η, (if P w then (1 : ℝ) else 0) = 1 := by
        intro w hw
        have hP : P w := (mem_filter.mp (hη_sub hw)).2
        simp [hP]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one, hη_card]
    rw [← hsum]
    exact sum_le_saturatedSum _ hη_ω hη_N

/-- Unmarked short-range interaction functional (`main.tex` eq. (2), `\label{eq:unMarkedU}`):
$$u_{\mathrm{unmarked}}((x_1, i_1, m_1), \omega_{i_2}) :=
\max_{\eta \in S(\omega_{i_2}, N)} \sum_{(x_2, i_2, m_2) \in \eta}
\varphi_{R^{\mathrm{S}}_{i_1, i_2}}(\|x_1 - x_2\|).$$ -/
noncomputable def unmarkedU {p : ℕ} (φ : Fin p → Fin p → ℝ → ℝ) (N : ℕ∞)
    (i₂ : Fin p) (z : Individual p) (η₀ : Finset (Individual p)) : ℝ :=
  saturatedSum (fun w ↦ φ (indSpecies z) i₂ ‖indLoc z - indLoc w‖) η₀ N

theorem unmarkedU_def {p : ℕ} (φ : Fin p → Fin p → ℝ → ℝ) (N : ℕ∞)
    (i₂ : Fin p) (z : Individual p) (η₀ : Finset (Individual p)) :
    unmarkedU φ N i₂ z η₀ =
      saturatedSum (fun w ↦ φ (indSpecies z) i₂ ‖indLoc z - indLoc w‖) η₀ N := (rfl)

/-- Marked short-range interaction functional (`main.tex` eq. (3), `\label{eq:markedU}`):
$$u_{\mathrm{marked}}((x_1, i_1, m_1), \omega_{i_2}) :=
\max_{\eta \in S(\omega_{i_2}, N)} \sum_{(x_2, i_2, m_2) \in \eta}
\varphi_{R^{\mathrm{S}}_{i_1, i_2}}\!\left(\frac{2\|x_1 - x_2\|}{m_1 + m_2}\right).$$ -/
noncomputable def markedU {p : ℕ} (φ : Fin p → Fin p → ℝ → ℝ) (N : ℕ∞)
    (i₂ : Fin p) (z : Individual p) (η₀ : Finset (Individual p)) : ℝ :=
  saturatedSum
    (fun w ↦ φ (indSpecies z) i₂ (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w))) η₀ N

theorem markedU_def {p : ℕ} (φ : Fin p → Fin p → ℝ → ℝ) (N : ℕ∞)
    (i₂ : Fin p) (z : Individual p) (η₀ : Finset (Individual p)) :
    markedU φ N i₂ z η₀ =
      saturatedSum
        (fun w ↦ φ (indSpecies z) i₂ (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w)))
        η₀ N := (rfl)

/-- Unmarked medium-range interaction functional (`main.tex` eq. (4), `\label{eq:unMarkedV}`):
$$v_{\mathrm{unmarked}}((x_1, i_1, m_1), \omega_{i_2}) :=
\max_{\eta \in S(\omega_{i_2}, N)} \sum_{(x_2, i_2, m_2) \in \eta}
\psi_{R^{\mathrm{M}}_{i_1, i_2} \leftrightarrow R^{\mathrm{L}}_{i_1, i_2}}(\|x_1 - x_2\|).$$ -/
noncomputable def unmarkedV {p : ℕ} (ψ : Fin p → Fin p → ℝ → ℝ) (N : ℕ∞)
    (i₂ : Fin p) (z : Individual p) (η₀ : Finset (Individual p)) : ℝ :=
  saturatedSum (fun w ↦ ψ (indSpecies z) i₂ ‖indLoc z - indLoc w‖) η₀ N

theorem unmarkedV_def {p : ℕ} (ψ : Fin p → Fin p → ℝ → ℝ) (N : ℕ∞)
    (i₂ : Fin p) (z : Individual p) (η₀ : Finset (Individual p)) :
    unmarkedV ψ N i₂ z η₀ =
      saturatedSum (fun w ↦ ψ (indSpecies z) i₂ ‖indLoc z - indLoc w‖) η₀ N := (rfl)

/-- Marked medium-range interaction functional (`main.tex` eq. (5), `\label{eq:markedV}`):
$$v_{\mathrm{marked}}((x_1, i_1, m_1), \omega_{i_2}) :=
\max_{\eta \in S(\omega_{i_2}, N)} \sum_{(x_2, i_2, m_2) \in \eta}
\psi_{R^{\mathrm{M}}_{i_1, i_2} \leftrightarrow R^{\mathrm{L}}_{i_1, i_2}}\!
\left(\frac{2\|x_1 - x_2\|}{m_1 + m_2}\right).$$ -/
noncomputable def markedV {p : ℕ} (ψ : Fin p → Fin p → ℝ → ℝ) (N : ℕ∞)
    (i₂ : Fin p) (z : Individual p) (η₀ : Finset (Individual p)) : ℝ :=
  saturatedSum
    (fun w ↦ ψ (indSpecies z) i₂ (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w))) η₀ N

theorem markedV_def {p : ℕ} (ψ : Fin p → Fin p → ℝ → ℝ) (N : ℕ∞)
    (i₂ : Fin p) (z : Individual p) (η₀ : Finset (Individual p)) :
    markedV ψ N i₂ z η₀ =
      saturatedSum
        (fun w ↦ ψ (indSpecies z) i₂ (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w)))
        η₀ N := (rfl)

@[simp]
theorem unmarkedU_empty {p : ℕ} (φ : Fin p → Fin p → ℝ → ℝ) (N : ℕ∞)
    (i₂ : Fin p) (z : Individual p) :
    unmarkedU φ N i₂ z ∅ = 0 :=
  saturatedSum_empty _ N

@[simp]
theorem markedU_empty {p : ℕ} (φ : Fin p → Fin p → ℝ → ℝ) (N : ℕ∞)
    (i₂ : Fin p) (z : Individual p) :
    markedU φ N i₂ z ∅ = 0 :=
  saturatedSum_empty _ N

@[simp]
theorem unmarkedV_empty {p : ℕ} (ψ : Fin p → Fin p → ℝ → ℝ) (N : ℕ∞)
    (i₂ : Fin p) (z : Individual p) :
    unmarkedV ψ N i₂ z ∅ = 0 :=
  saturatedSum_empty _ N

@[simp]
theorem markedV_empty {p : ℕ} (ψ : Fin p → Fin p → ℝ → ℝ) (N : ℕ∞)
    (i₂ : Fin p) (z : Individual p) :
    markedV ψ N i₂ z ∅ = 0 :=
  saturatedSum_empty _ N

theorem unmarkedU_nonneg {p : ℕ} (φ : Fin p → Fin p → ℝ → ℝ) (N : ℕ∞)
    (i₂ : Fin p) (z : Individual p) (η₀ : Finset (Individual p)) :
    0 ≤ unmarkedU φ N i₂ z η₀ :=
  saturatedSum_nonneg _ η₀ N

theorem markedU_nonneg {p : ℕ} (φ : Fin p → Fin p → ℝ → ℝ) (N : ℕ∞)
    (i₂ : Fin p) (z : Individual p) (η₀ : Finset (Individual p)) :
    0 ≤ markedU φ N i₂ z η₀ :=
  saturatedSum_nonneg _ η₀ N

theorem unmarkedV_nonneg {p : ℕ} (ψ : Fin p → Fin p → ℝ → ℝ) (N : ℕ∞)
    (i₂ : Fin p) (z : Individual p) (η₀ : Finset (Individual p)) :
    0 ≤ unmarkedV ψ N i₂ z η₀ :=
  saturatedSum_nonneg _ η₀ N

theorem markedV_nonneg {p : ℕ} (ψ : Fin p → Fin p → ℝ → ℝ) (N : ℕ∞)
    (i₂ : Fin p) (z : Individual p) (η₀ : Finset (Individual p)) :
    0 ≤ markedV ψ N i₂ z η₀ :=
  saturatedSum_nonneg _ η₀ N

/-- All four canonical interaction functions $u_{\mathrm{unmarked}}, u_{\mathrm{marked}},
v_{\mathrm{unmarked}}, v_{\mathrm{marked}}$ are increasing with respect to configuration inclusion
$\omega \subseteq \eta$ (`supplementary_material.tex` §3, line 217). -/
theorem unmarkedU_mono {p : ℕ} (φ : Fin p → Fin p → ℝ → ℝ) (N : ℕ∞)
    (i₂ : Fin p) (z : Individual p) {ω η : Finset (Individual p)} (h : ω ⊆ η) :
    unmarkedU φ N i₂ z ω ≤ unmarkedU φ N i₂ z η :=
  saturatedSum_mono_set _ h N

theorem markedU_mono {p : ℕ} (φ : Fin p → Fin p → ℝ → ℝ) (N : ℕ∞)
    (i₂ : Fin p) (z : Individual p) {ω η : Finset (Individual p)} (h : ω ⊆ η) :
    markedU φ N i₂ z ω ≤ markedU φ N i₂ z η :=
  saturatedSum_mono_set _ h N

theorem unmarkedV_mono {p : ℕ} (ψ : Fin p → Fin p → ℝ → ℝ) (N : ℕ∞)
    (i₂ : Fin p) (z : Individual p) {ω η : Finset (Individual p)} (h : ω ⊆ η) :
    unmarkedV ψ N i₂ z ω ≤ unmarkedV ψ N i₂ z η :=
  saturatedSum_mono_set _ h N

theorem markedV_mono {p : ℕ} (ψ : Fin p → Fin p → ℝ → ℝ) (N : ℕ∞)
    (i₂ : Fin p) (z : Individual p) {ω η : Finset (Individual p)} (h : ω ⊆ η) :
    markedV ψ N i₂ z ω ≤ markedV ψ N i₂ z η :=
  saturatedSum_mono_set _ h N

theorem unmarkedU_top_eq_sum {p : ℕ} (φ : Fin p → Fin p → ℝ → ℝ)
    (i₂ : Fin p) (z : Individual p) (η₀ : Finset (Individual p))
    (hφ : ∀ w ∈ η₀, 0 ≤ φ (indSpecies z) i₂ ‖indLoc z - indLoc w‖) :
    unmarkedU φ ⊤ i₂ z η₀ = ∑ w ∈ η₀, φ (indSpecies z) i₂ ‖indLoc z - indLoc w‖ :=
  saturatedSum_eq_sum_of_top _ η₀ hφ

theorem markedU_top_eq_sum {p : ℕ} (φ : Fin p → Fin p → ℝ → ℝ)
    (i₂ : Fin p) (z : Individual p) (η₀ : Finset (Individual p))
    (hφ : ∀ w ∈ η₀,
      0 ≤ φ (indSpecies z) i₂ (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w))) :
    markedU φ ⊤ i₂ z η₀ =
      ∑ w ∈ η₀, φ (indSpecies z) i₂ (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w)) :=
  saturatedSum_eq_sum_of_top _ η₀ hφ

theorem unmarkedV_top_eq_sum {p : ℕ} (ψ : Fin p → Fin p → ℝ → ℝ)
    (i₂ : Fin p) (z : Individual p) (η₀ : Finset (Individual p))
    (hψ : ∀ w ∈ η₀, 0 ≤ ψ (indSpecies z) i₂ ‖indLoc z - indLoc w‖) :
    unmarkedV ψ ⊤ i₂ z η₀ = ∑ w ∈ η₀, ψ (indSpecies z) i₂ ‖indLoc z - indLoc w‖ :=
  saturatedSum_eq_sum_of_top _ η₀ hψ

theorem markedV_top_eq_sum {p : ℕ} (ψ : Fin p → Fin p → ℝ → ℝ)
    (i₂ : Fin p) (z : Individual p) (η₀ : Finset (Individual p))
    (hψ : ∀ w ∈ η₀,
      0 ≤ ψ (indSpecies z) i₂ (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w))) :
    markedV ψ ⊤ i₂ z η₀ =
      ∑ w ∈ η₀, ψ (indSpecies z) i₂ (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w)) :=
  saturatedSum_eq_sum_of_top _ η₀ hψ

/-- When $\varphi_{i_1, i_2}$ is bounded above by $1$ on $[0, \infty)$ and $N : \mathbb{N}$,
$u_{\mathrm{unmarked}}$ is bounded above by $N$. -/
theorem unmarkedU_le_natCast {p : ℕ} (φ : Fin p → Fin p → ℝ → ℝ) (N : ℕ)
    (i₂ : Fin p) (z : Individual p) (η₀ : Finset (Individual p))
    (hφ : ∀ r ≥ 0, φ (indSpecies z) i₂ r ≤ 1) :
    unmarkedU φ (N : ℕ∞) i₂ z η₀ ≤ (N : ℝ) := by
  rw [unmarkedU_def]
  simpa using saturatedSum_le_mul_of_le (B := 1) _ η₀ N zero_le_one
    (fun w _ ↦ hφ _ (norm_nonneg _))

/-- When the short-range potential is the step potential
$\mathbf{1}_{[0, R^{\mathrm{S}}_{i_1, i_2}]}$, $u_{\mathrm{unmarked}}$ evaluates to the Geyer
truncated neighbour count
$\min(N, |\{w \in \eta_0 : \|x_1 - x_2\| \le R^{\mathrm{S}}_{i_1, i_2}\}|)$ for finite
$N : \mathbb{N}$ (`main.tex` §2.5.2, lines 467–471). -/
theorem unmarkedU_stepPotential_eq_min {p : ℕ} (R_S : Fin p → Fin p → ℝ) (N : ℕ)
    (i₂ : Fin p) (z : Individual p) (η₀ : Finset (Individual p)) :
    unmarkedU (fun i₁ j ↦ stepPotential (R_S i₁ j)) (N : ℕ∞) i₂ z η₀ =
      ((min N
        (η₀.filter (fun w ↦ ‖indLoc z - indLoc w‖ ≤ R_S (indSpecies z) i₂)).card : ℕ) : ℝ) := by
  classical
  have hcongr :
      (fun w : Individual p ↦ stepPotential (R_S (indSpecies z) i₂) ‖indLoc z - indLoc w‖) =
      (fun w : Individual p ↦
        if ‖indLoc z - indLoc w‖ ≤ R_S (indSpecies z) i₂ then (1 : ℝ) else 0) := by
    funext w
    rw [stepPotential_def]
    simp [Set.mem_Icc, norm_nonneg]
  rw [unmarkedU_def, hcongr, saturatedSum_boole_eq_min]

/-- In the unsaturated regime $N = \infty$ (`⊤ : ℕ∞`), the step potential evaluates to the full
neighbour count. -/
theorem unmarkedU_stepPotential_top_eq_card {p : ℕ} (R_S : Fin p → Fin p → ℝ)
    (i₂ : Fin p) (z : Individual p) (η₀ : Finset (Individual p)) :
    unmarkedU (fun i₁ j ↦ stepPotential (R_S i₁ j)) ⊤ i₂ z η₀ =
      ((η₀.filter (fun w ↦ ‖indLoc z - indLoc w‖ ≤ R_S (indSpecies z) i₂)).card : ℝ) := by
  classical
  rw [unmarkedU_top_eq_sum]
  · have hcongr :
        (fun w : Individual p ↦ stepPotential (R_S (indSpecies z) i₂) ‖indLoc z - indLoc w‖) =
        (fun w : Individual p ↦
          if ‖indLoc z - indLoc w‖ ≤ R_S (indSpecies z) i₂ then (1 : ℝ) else 0) := by
      funext w
      rw [stepPotential_def]
      simp [Set.mem_Icc, norm_nonneg]
    simp [hcongr, sum_boole]
  · intro w _
    rw [stepPotential_def]
    split_ifs <;> norm_num

end Papers.arxiv_2205_03967

