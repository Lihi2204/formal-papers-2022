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


public import PaperLib.Probability.Percolation.CorrelationInequality
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Papers.arxiv_2208_13115.OrthantModel
public import Papers.arxiv_2208_13115.Sublattice
public import Papers.arxiv_2208_13115.TerraceBasic

import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Disturbed Model, Two-Layer Slab Model, Ergodicity, and Zero–One Laws

Formalizes the disturbed half-orthant model, the two-layer slab model, lattice site-shift
ergodicity, and the almost-sure unboundedness characterization and zero–one law (`lem:01`)
from Holmes and Salisbury, *Percolation of terraces, and enhancements for the orthant
model* (`arXiv:2208.13115`).

## Main declarations

- `Papers.«arxiv-2208.13115».disturbedProfile`, `Papers.«arxiv-2208.13115».disturbedProb`,
  `Papers.«arxiv-2208.13115».disturbedTheta`, `Papers.«arxiv-2208.13115».disturbedBeta`,
  `Papers.«arxiv-2208.13115».disturbedPc`: two-parameter disturbed model on $\mathbb{Z}^d$.
- `Papers.«arxiv-2208.13115».slabLayer`, `Papers.«arxiv-2208.13115».slabSet`,
  `Papers.«arxiv-2208.13115».slabCluster`, `Papers.«arxiv-2208.13115».slabLayerCluster`,
  `Papers.«arxiv-2208.13115».slabFullEvent`, `Papers.«arxiv-2208.13115».slabOrigin`,
  `Papers.«arxiv-2208.13115».slabPc`: two-layer slab $S^{\{1, 2\}} \subset \mathbb{Z}^{d+1}$ and
  its critical point $p_c^{\{1, 2\}}(d)$.
- `Papers.«arxiv-2208.13115».siteShift`, `Papers.«arxiv-2208.13115».measurePreserving_siteShift`,
  `Papers.«arxiv-2208.13115».ergodic_siteShift`,
  `Papers.«arxiv-2208.13115».bernoulliProdMeasure_eq_zero_or_one_of_siteShift_invariant`:
  site-shift ergodicity and zero–one law for periodic Bernoulli product measures on `SiteConfig d`.
- `Papers.«arxiv-2208.13115».ae_halfOrthantCluster_eq_univ_iff_not_isBddBelowZ`,
  `Papers.«arxiv-2208.13115».ae_slabCluster_eq_slabSet_iff_not_isBddBelowZ`,
  `Papers.«arxiv-2208.13115».disturbedProb_halfOrthantFullEvent_eq_zero_or_one`,
  `Papers.«arxiv-2208.13115».halfOrthantProb_slabFullEvent_eq_zero_or_one`: Lemma `lem:01` parts
  (1)–(3).

## Source correspondence

- `Enhancements_Final.tex` (`arXiv:2208.13115`):
  - `\label{cpp}`, `\label{pc2d}`: `disturbedProfile`, `disturbedProb`, `disturbedTheta`,
    `disturbedBeta`, `disturbedPc`, `slabLayer`, `slabSet`, `slabCluster`, `slabLayerCluster`,
    `slabFullEvent`, `slabOrigin`, `slabPc`.
  - `\label{lem:01}`: `ae_halfOrthantCluster_eq_univ_iff_not_isBddBelowZ`,
    `ae_slabCluster_eq_slabSet_iff_not_isBddBelowZ`,
    `disturbedProb_halfOrthantFullEvent_eq_zero_or_one`,
    `halfOrthantProb_slabFullEvent_eq_zero_or_one`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_13115

open Combinatorics.Grid MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal symmDiff

/-! ### Disturbed and Slab Model Definitions -/

section DisturbedAndSlabDefs

/-- Parameter profile of the disturbed half-orthant model: $q$ on $V_d$ and $p$ off $V_d$. -/
noncomputable def disturbedProfile (d : ℕ) (p q : unitInterval) : (Fin d → ℤ) → unitInterval := by
  classical exact fun x ↦ if x ∈ sublatticeVd d then q else p

theorem disturbedProfile_def (d : ℕ) (p q : unitInterval) (x : Fin d → ℤ) :
    disturbedProfile d p q x =
      @ite unitInterval (x ∈ sublatticeVd d) (Classical.propDecidable _) q p := rfl

@[simp, grind =] theorem disturbedProfile_of_mem (d : ℕ) (p q : unitInterval) {x : Fin d → ℤ}
    (hx : x ∈ sublatticeVd d) : disturbedProfile d p q x = q := by
  classical simp [disturbedProfile_def, hx]

@[simp, grind =] theorem disturbedProfile_of_notMem (d : ℕ) (p q : unitInterval) {x : Fin d → ℤ}
    (hx : x ∉ sublatticeVd d) : disturbedProfile d p q x = p := by
  classical simp [disturbedProfile_def, hx]

@[simp] theorem disturbedProfile_diag (d : ℕ) (p : unitInterval) :
    disturbedProfile d p p = fun _ ↦ p := by
  ext x; by_cases hx : x ∈ sublatticeVd d <;> simp [hx]

theorem disturbedProfile_mono {d : ℕ} {p₁ p₂ q₁ q₂ : unitInterval} (hp : p₁ ≤ p₂)
    (hq : q₁ ≤ q₂) : disturbedProfile d p₁ q₁ ≤ disturbedProfile d p₂ q₂ := fun x ↦ by
  by_cases hx : x ∈ sublatticeVd d <;> simp [hx, hp, hq]

theorem disturbedProfile_add_of_mem_sublatticeVd (d : ℕ) (p q : unitInterval)
    {v : Fin d → ℤ} (hv : v ∈ sublatticeVd d) (z : Fin d → ℤ) :
    disturbedProfile d p q (z + v) = disturbedProfile d p q z := by
  by_cases hz : z ∈ sublatticeVd d
  · simp [hz, (add_mem_sublatticeVd_iff_left hv).mpr hz]
  · simp [hz, show z + v ∉ sublatticeVd d from fun h ↦ hz ((add_mem_sublatticeVd_iff_left hv).mp h)]

/-- Law $\mathbb{P}_{p, q}$ of the disturbed half-orthant model on `SiteConfig d`. -/
noncomputable def disturbedProb (d : ℕ) (p q : unitInterval) : Measure (SiteConfig d) :=
  bernoulliProdMeasure (disturbedProfile d p q)

theorem disturbedProb_def (d : ℕ) (p q : unitInterval) :
    disturbedProb d p q = bernoulliProdMeasure (disturbedProfile d p q) := rfl

instance instIsProbabilityMeasureDisturbedProb (d : ℕ) (p q : unitInterval) :
    IsProbabilityMeasure (disturbedProb d p q) := by rw [disturbedProb_def]; infer_instance

@[simp] theorem disturbedProb_diag (d : ℕ) (p : unitInterval) :
    disturbedProb d p p = halfOrthantProb d p := by
  rw [disturbedProb_def, disturbedProfile_diag, halfOrthantProb_def, bernoulliHomMeasure_def]

/-- Full-cluster probability $\theta(p, q) = \mathbb{P}_{p, q}(\mathcal{C}_o = \mathbb{Z}^d)$. -/
noncomputable def disturbedTheta (d : ℕ) (p q : unitInterval) : ℝ :=
  (disturbedProb d p q).real (halfOrthantFullEvent d 0)

theorem disturbedTheta_def (d : ℕ) (p q : unitInterval) :
    disturbedTheta d p q = (disturbedProb d p q).real (halfOrthantFullEvent d 0) := rfl

/-- Complementary probability $\beta(p, q) = 1 - \theta(p, q)$. -/
noncomputable def disturbedBeta (d : ℕ) (p q : unitInterval) : ℝ := 1 - disturbedTheta d p q

theorem disturbedBeta_def (d : ℕ) (p q : unitInterval) :
    disturbedBeta d p q = 1 - disturbedTheta d p q := rfl

/-- Critical parameter $p_c(f, d) = \sup \{p \in [0, 1] : \theta(p, f(p)) > 0\}$. -/
noncomputable def disturbedPc (d : ℕ) (f : unitInterval → unitInterval) : ℝ :=
  sSup {p : ℝ | ∃ hp : p ∈ Set.Icc (0 : ℝ) 1, 0 < disturbedTheta d ⟨p, hp⟩ (f ⟨p, hp⟩)}

theorem disturbedPc_def (d : ℕ) (f : unitInterval → unitInterval) :
    disturbedPc d f =
      sSup {p : ℝ | ∃ hp : p ∈ Set.Icc (0 : ℝ) 1, 0 < disturbedTheta d ⟨p, hp⟩ (f ⟨p, hp⟩)} := rfl

/-- `disturbedTheta d p q` is antitone in both $p$ and $q$. -/
theorem disturbedTheta_anti {d : ℕ} {p₁ p₂ q₁ q₂ : unitInterval} (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) :
    disturbedTheta d p₂ q₂ ≤ disturbedTheta d p₁ q₁ :=
  bernoulliProdMeasure_real_anti_of_isLowerSet (disturbedProfile_mono hp hq)
    (isLowerSet_halfOrthantFullEvent d 0) (measurableSet_halfOrthantFullEvent d 0)

/-- `disturbedBeta d p q` is monotone in both $p$ and $q$. -/
theorem disturbedBeta_mono {d : ℕ} {p₁ p₂ q₁ q₂ : unitInterval} (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) :
    disturbedBeta d p₁ q₁ ≤ disturbedBeta d p₂ q₂ := by
  simp only [disturbedBeta_def]; linarith [disturbedTheta_anti (d := d) hp hq]

/-- The homogeneous full-cluster probability is antitone in $p$. -/
theorem halfOrthantProb_real_fullEvent_anti {d : ℕ} (x : Fin d → ℤ) {p q : unitInterval}
    (hpq : p ≤ q) :
    (halfOrthantProb d q).real (halfOrthantFullEvent d x) ≤
      (halfOrthantProb d p).real (halfOrthantFullEvent d x) :=
  bernoulliProdMeasure_real_anti_of_isLowerSet (fun _ ↦ hpq)
    (isLowerSet_halfOrthantFullEvent d x) (measurableSet_halfOrthantFullEvent d x)

/-- The $i$-th layer $S^{\{i\}} = \mathbb{Z}^d \times \{i\} \subset \mathbb{Z}^{d+1}$. -/
def slabLayer (d : ℕ) (i : ℤ) : Set (Fin (d + 1) → ℤ) := {x | x (Fin.last d) = i}

theorem slabLayer_def (d : ℕ) (i : ℤ) : slabLayer d i = {x | x (Fin.last d) = i} := rfl

@[simp, grind =] theorem mem_slabLayer {d : ℕ} {i : ℤ} {x : Fin (d + 1) → ℤ} :
    x ∈ slabLayer d i ↔ x (Fin.last d) = i := Iff.rfl

/-- The two-layer slab $S^{\{1, 2\}} = S^{\{1\}} \cup S^{\{2\}} \subset \mathbb{Z}^{d+1}$. -/
def slabSet (d : ℕ) : Set (Fin (d + 1) → ℤ) := slabLayer d 1 ∪ slabLayer d 2

theorem slabSet_def (d : ℕ) : slabSet d = slabLayer d 1 ∪ slabLayer d 2 := rfl

@[simp, grind =] theorem mem_slabSet {d : ℕ} {x : Fin (d + 1) → ℤ} :
    x ∈ slabSet d ↔ x (Fin.last d) = 1 ∨ x (Fin.last d) = 2 := Iff.rfl

/-- Forward cluster $\mathcal{C}_x^{\{1, 2\}}(\omega)$ restricted to $S^{\{1, 2\}}$. -/
def slabCluster (d : ℕ) (ω : SiteConfig (d + 1)) (x : Fin (d + 1) → ℤ) :
    Set (Fin (d + 1) → ℤ) := halfOrthantClusterIn (slabSet d) ω x

theorem slabCluster_def (d : ℕ) (ω : SiteConfig (d + 1)) (x : Fin (d + 1) → ℤ) :
    slabCluster d ω x = halfOrthantClusterIn (slabSet d) ω x := rfl

/-- Forward cluster $\mathcal{C}_x^{\{i\}}(\omega)$ restricted to the single layer $S^{\{i\}}$. -/
def slabLayerCluster (d : ℕ) (i : ℤ) (ω : SiteConfig (d + 1)) (x : Fin (d + 1) → ℤ) :
    Set (Fin (d + 1) → ℤ) := halfOrthantClusterIn (slabLayer d i) ω x

theorem slabLayerCluster_def (d : ℕ) (i : ℤ) (ω : SiteConfig (d + 1)) (x : Fin (d + 1) → ℤ) :
    slabLayerCluster d i ω x = halfOrthantClusterIn (slabLayer d i) ω x := rfl

/-- Full-slab event $\{\mathcal{C}_x^{\{1, 2\}}(\omega) = S^{\{1, 2\}}\}$. -/
def slabFullEvent (d : ℕ) (x : Fin (d + 1) → ℤ) : Set (SiteConfig (d + 1)) :=
  {ω | slabCluster d ω x = slabSet d}

theorem slabFullEvent_def (d : ℕ) (x : Fin (d + 1) → ℤ) :
    slabFullEvent d x = {ω | slabCluster d ω x = slabSet d} := rfl

@[simp, grind =] theorem mem_slabFullEvent {d : ℕ} {x : Fin (d + 1) → ℤ} {ω : SiteConfig (d + 1)} :
    ω ∈ slabFullEvent d x ↔ slabCluster d ω x = slabSet d := Iff.rfl

/-- Base point $o_{\mathrm{slab}} = (0, \dots, 0, 1) \in S^{\{1\}} \subset \mathbb{Z}^{d+1}$. -/
def slabOrigin (d : ℕ) : Fin (d + 1) → ℤ := Pi.single (Fin.last d) 1

theorem slabOrigin_def (d : ℕ) : slabOrigin d = Pi.single (Fin.last d) 1 := rfl

theorem slabOrigin_mem_slabLayer_one (d : ℕ) : slabOrigin d ∈ slabLayer d 1 := by
  simp [slabOrigin_def]

theorem slabOrigin_mem_slabSet (d : ℕ) : slabOrigin d ∈ slabSet d :=
  Or.inl (slabOrigin_mem_slabLayer_one d)

/-- Critical parameter $p_c^{\{1, 2\}}(d)$ of the two-layer slab model. -/
noncomputable def slabPc (d : ℕ) : ℝ :=
  sSup {p : ℝ | ∃ hp : p ∈ Set.Icc (0 : ℝ) 1,
    0 < (halfOrthantProb (d + 1) ⟨p, hp⟩).real (slabFullEvent d (slabOrigin d))}

theorem slabPc_def (d : ℕ) :
    slabPc d =
      sSup {p : ℝ | ∃ hp : p ∈ Set.Icc (0 : ℝ) 1,
        0 < (halfOrthantProb (d + 1) ⟨p, hp⟩).real (slabFullEvent d (slabOrigin d))} := rfl

private def validListIn {d : ℕ} (E F R : Set (Fin d → ℤ)) (ω : SiteConfig d) :
    (Fin d → ℤ) → List (Fin d → ℤ) → (Fin d → ℤ) → Prop
  | x, [], y => x = y
  | x, z :: zs, y => envStepIn E F R ω x z ∧ validListIn E F R ω z zs y

private lemma measurableSet_validListIn {d : ℕ} (E F R : Set (Fin d → ℤ)) :
    ∀ (zs : List (Fin d → ℤ)) (x y : Fin d → ℤ),
      MeasurableSet {ω : SiteConfig d | validListIn E F R ω x zs y}
  | [], x, y => by by_cases h : x = y <;> simp [validListIn, h]
  | z :: zs, x, y => by
    have hstep : MeasurableSet {ω : SiteConfig d | envStepIn E F R ω x z} := by
      by_cases hR : x ∈ R ∧ z ∈ R
      · convert measurableSet_envStep E F x z using 1; ext ω; simp [envStepIn_def, hR.1, hR.2]
      · convert MeasurableSet.empty using 1; ext ω; simp [envStepIn_def]; tauto
    exact hstep.inter (measurableSet_validListIn E F R zs z y)

/-- Region-restricted reachability is measurable for any region $R \subseteq \mathbb{Z}^d$. -/
theorem measurableSet_mem_envClusterIn {d : ℕ} (E F R : Set (Fin d → ℤ)) (x y : Fin d → ℤ) :
    MeasurableSet {ω : SiteConfig d | y ∈ envClusterIn E F R ω x} := by
  have hiff : ∀ ω : SiteConfig d,
      y ∈ envClusterIn E F R ω x ↔ ∃ zs, validListIn E F R ω x zs y := fun ω ↦ by
    refine ⟨fun h ↦ ?_, ?_⟩
    · induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨[], rfl⟩
      | head hstep _ ih => rcases ih with ⟨zs, hzs⟩; exact ⟨_ :: zs, hstep, hzs⟩
    · rintro ⟨zs, hzs⟩; induction zs generalizing x with
      | nil => subst hzs; exact Relation.ReflTransGen.refl
      | cons z zs ih => exact Relation.ReflTransGen.head hzs.1 (ih z hzs.2)
  rw [show {ω : SiteConfig d | y ∈ envClusterIn E F R ω x} =
      ⋃ zs : List (Fin d → ℤ), {ω : SiteConfig d | validListIn E F R ω x zs y} by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; exact hiff ω]
  exact MeasurableSet.iUnion fun zs ↦ measurableSet_validListIn E F R zs x y

/-- The full-slab event `slabFullEvent d x` is measurable for every $x \in \mathbb{Z}^{d+1}$. -/
theorem measurableSet_slabFullEvent (d : ℕ) (x : Fin (d + 1) → ℤ) :
    MeasurableSet (slabFullEvent d x) := by
  by_cases hx : x ∈ slabSet d
  · rw [show slabFullEvent d x =
        ⋂ y : slabSet d, {ω : SiteConfig (d + 1) | y.1 ∈ slabCluster d ω x} by
      ext ω; simp only [mem_slabFullEvent, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h y ↦ by rw [h]; exact y.2,
        fun h ↦ Set.Subset.antisymm (envClusterIn_subset_region hx) fun y hy ↦ h ⟨y, hy⟩⟩]
    exact MeasurableSet.iInter fun y ↦ measurableSet_mem_envClusterIn _ _ _ x y.1
  · rw [show slabFullEvent d x = ∅ by
      ext ω; simp only [mem_slabFullEvent, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hx (h ▸ self_mem_halfOrthantClusterIn (slabSet d) ω x)]
    exact MeasurableSet.empty

/-- For $x \in S^{\{1, 2\}}$, `slabFullEvent d x` is a lower set in $\omega$. -/
theorem isLowerSet_slabFullEvent (d : ℕ) {x : Fin (d + 1) → ℤ} (hx : x ∈ slabSet d) :
    IsLowerSet (slabFullEvent d x) := fun _ _ hle hω₁ ↦
  Set.Subset.antisymm (envClusterIn_subset_region hx)
    (hω₁ ▸ halfOrthantClusterIn_antitone (slabSet d) hle x)

/-- For $x \in S^{\{1, 2\}}$, `slabCluster d ω x` is $S^{\{1, 2\}}$-solid above. -/
theorem slabCluster_solidAbove {d : ℕ} (ω : SiteConfig (d + 1)) {x y z : Fin (d + 1) → ℤ}
    (hx : x ∈ slabSet d) (hy : y ∈ slabCluster d ω x) (hz : z ∈ slabSet d) (hle : y ≤ z) :
    z ∈ slabCluster d ω x := by
  have hyS : y ∈ slabSet d := envClusterIn_subset_region hx hy
  have hsub : Set.Icc y z ⊆ slabSet d := fun w ⟨hyw, hwz⟩ ↦ by
    have h1 : y (Fin.last d) ≤ w (Fin.last d) := hyw (Fin.last d)
    have h2 : w (Fin.last d) ≤ z (Fin.last d) := hwz (Fin.last d)
    rcases mem_slabSet.mp hyS with hy1 | hy2 <;> rcases mem_slabSet.mp hz with hz1 | hz2 <;>
      rw [mem_slabSet] <;> omega
  exact envClusterIn_trans hy (envClusterIn_mono Set.Subset.rfl Set.Subset.rfl hsub ω y
    (halfOrthantClusterIn_Icc_of_le ω ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle))

end DisturbedAndSlabDefs

/-! ### Site-Shift Ergodicity and Zero–One Law -/

section SiteShiftErgodicity

/-- Lattice translation shift action on `SiteConfig d`, sending $\omega$ to
$z \mapsto \omega(z + v)$. -/
def siteShift {d : ℕ} (v : Fin d → ℤ) (ω : SiteConfig d) : SiteConfig d := fun z ↦ ω (z + v)

theorem siteShift_def {d : ℕ} (v : Fin d → ℤ) (ω : SiteConfig d) :
    siteShift v ω = fun z ↦ ω (z + v) := rfl

@[simp, grind =] theorem siteShift_apply {d : ℕ} (v : Fin d → ℤ) (ω : SiteConfig d)
    (z : Fin d → ℤ) : siteShift v ω z = ω (z + v) := rfl

@[simp, grind =] theorem siteShift_zero {d : ℕ} (ω : SiteConfig d) :
    siteShift (0 : Fin d → ℤ) ω = ω := by ext z; simp

@[simp, grind =] theorem siteShift_add {d : ℕ} (u v : Fin d → ℤ) (ω : SiteConfig d) :
    siteShift (u + v) ω = siteShift u (siteShift v ω) := by ext z; simp [add_assoc]

theorem siteShift_iterate {d : ℕ} (v : Fin d → ℤ) (n : ℕ) (ω : SiteConfig d) :
    (siteShift v)^[n] ω = siteShift (n • v) ω := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, ← siteShift_add, succ_nsmul']

theorem measurable_siteShift {d : ℕ} (v : Fin d → ℤ) : Measurable (siteShift v) :=
  Measurable.of_eval fun z ↦ measurable_pi_apply (z + v)

/-- Lattice shift `siteShift v` preserves any $v$-periodic Bernoulli product measure. -/
theorem measurePreserving_siteShift {d : ℕ} {profile : (Fin d → ℤ) → unitInterval}
    {v : Fin d → ℤ} (hper : ∀ z, profile (z + v) = profile z) :
    MeasurePreserving (siteShift v) (bernoulliProdMeasure profile)
      (bernoulliProdMeasure profile) := by
  refine ⟨measurable_siteShift v, ?_⟩
  let e : (Fin d → ℤ) ≃ (Fin d → ℤ) := Equiv.addRight (-v)
  have he_symm : ∀ z : Fin d → ℤ, e.symm z = z + v := fun z ↦ by
    rw [Equiv.symm_apply_eq]; simp [e, add_assoc]
  have hcomp : siteShift v = MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e := by
    ext ω z; simp only [siteShift_apply, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_eq_cast, cast_eq, he_symm]
  have hprof : profile = fun a ↦ profile (e a) := funext fun a ↦ by
    have h := hper (a - v); rw [sub_add_cancel] at h
    have he : e a = a - v := (sub_eq_add_neg a v).symm
    rw [he]; exact h
  rw [hcomp]; conv_lhs => rw [hprof]
  exact map_piCongrLeft_bernoulliProdMeasure profile e

private def siteCylinderRing (ι : Type*) : Set (Set (ι → Bool)) :=
  {A | ∃ (F : Finset ι) (B : Set (↥(F : Set ι) → Bool)), A = (F : Set ι).domRestrict ⁻¹' B}

private lemma isSetRing_siteCylinderRing (ι : Type*) : IsSetRing (siteCylinderRing ι) := by
  classical
  refine ⟨⟨∅, ∅, by ext; simp⟩, ?_, ?_⟩ <;> rintro _ _ ⟨F₁, B₁, rfl⟩ ⟨F₂, B₂, rfl⟩
  · exact ⟨F₁ ∪ F₂, {η | (fun e : ↥(F₁ : Set ι) ↦ η ⟨e.1, Finset.mem_union_left F₂ e.2⟩) ∈ B₁ ∨
      (fun e : ↥(F₂ : Set ι) ↦ η ⟨e.1, Finset.mem_union_right F₁ e.2⟩) ∈ B₂}, rfl⟩
  · exact ⟨F₁ ∪ F₂, {η | (fun e : ↥(F₁ : Set ι) ↦ η ⟨e.1, Finset.mem_union_left F₂ e.2⟩) ∈ B₁ ∧
      (fun e : ↥(F₂ : Set ι) ↦ η ⟨e.1, Finset.mem_union_right F₁ e.2⟩) ∉ B₂}, rfl⟩

private lemma measurableSpace_pi_eq_generateFrom_siteCylinderRing (ι : Type*) :
    (MeasurableSpace.pi : MeasurableSpace (ι → Bool)) =
      MeasurableSpace.generateFrom (siteCylinderRing ι) :=
  le_antisymm (iSup_le fun i _ ⟨B, _, hB⟩ ↦ hB ▸
      MeasurableSpace.measurableSet_generateFrom ⟨{i}, {η | η ⟨i, by simp⟩ ∈ B}, rfl⟩)
    (MeasurableSpace.generateFrom_le fun _ ⟨F, B, h⟩ ↦ h ▸
      (Measurable.of_eval fun e : ↥(F : Set ι) ↦ measurable_pi_apply e.1)
        (Set.to_countable B).measurableSet)

private lemma exists_disjoint_translate_finset {d : ℕ} {v : Fin d → ℤ} (hv : v ≠ 0)
    (F : Finset (Fin d → ℤ)) :
    ∃ n : ℕ, Disjoint (F : Set (Fin d → ℤ)) ((fun z ↦ z + n • v) '' (F : Set (Fin d → ℤ))) := by
  obtain ⟨i, hi⟩ : ∃ i : Fin d, v i ≠ 0 := by by_contra! h; exact hv (funext h)
  let M : ℕ := F.sup fun u ↦ (u i).natAbs
  have hle : ∀ u ∈ F, |u i| ≤ (M : ℤ) := fun u hu ↦ by
    simpa [Int.natCast_natAbs] using
      Int.ofNat_le.mpr (Finset.le_sup (f := fun z : Fin d → ℤ ↦ (z i).natAbs) hu)
  refine ⟨2 * M + 1, Set.disjoint_left.mpr fun u huF ⟨u', hu'F, hEq⟩ ↦ ?_⟩
  have huM := abs_le.mp (hle u huF); have hu'M := abs_le.mp (hle u' hu'F)
  have hcoord : u' i + (2 * (M : ℤ) + 1) * v i = u i := by
    have := congrFun hEq i; simpa [Pi.add_apply, nsmul_eq_mul] using this
  rcases lt_or_gt_of_ne hi with h | h <;> nlinarith

private lemma bernoulliProdMeasure_inter_siteShift_eq_mul {d : ℕ}
    {profile : (Fin d → ℤ) → unitInterval} {v : Fin d → ℤ} (hv : v ≠ 0)
    (hper : ∀ z, profile (z + v) = profile z) {C : Set (SiteConfig d)}
    (hC : C ∈ siteCylinderRing (Fin d → ℤ)) :
    ∃ n : ℕ, bernoulliProdMeasure profile (C ∩ ((siteShift v)^[n]) ⁻¹' C) =
      bernoulliProdMeasure profile C * bernoulliProdMeasure profile C := by
  obtain ⟨F, B, rfl⟩ := hC; obtain ⟨n, hdisj⟩ := exists_disjoint_translate_finset hv F
  let S : Set (Fin d → ℤ) := F; let T : Set (Fin d → ℤ) := (fun z ↦ z + n • v) '' S
  let g : (T → Bool) → (S → Bool) := fun η z ↦ η ⟨z.1 + n • v, ⟨z.1, z.2, rfl⟩⟩
  have hpre : ((siteShift v)^[n]) ⁻¹' (S.domRestrict ⁻¹' B) = T.domRestrict ⁻¹' (g ⁻¹' B) := by
    ext ω; simp [siteShift_iterate]; rfl
  have : Finite T := ((Finset.finite_toSet F).image _).to_subtype
  refine ⟨n, ?_⟩
  rw [hpre, (indepFun_domRestrict_bernoulliProdMeasure profile hdisj).measure_inter_preimage_eq_mul
    B (g ⁻¹' B) (Set.to_countable B).measurableSet (Set.to_countable _).measurableSet]
  congr 1; rw [← hpre]
  exact ((measurePreserving_siteShift hper).iterate n).measure_preimage
    ((Measurable.of_eval fun e : S ↦ measurable_pi_apply e.1)
      (Set.to_countable B).measurableSet).nullMeasurableSet

/-- **Ergodicity of nonzero periodic lattice site shifts** on `SiteConfig d`. -/
theorem ergodic_siteShift {d : ℕ} {profile : (Fin d → ℤ) → unitInterval} {v : Fin d → ℤ}
    (hv : v ≠ 0) (hper : ∀ z, profile (z + v) = profile z) :
    Ergodic (siteShift v) (bernoulliProdMeasure profile) := by
  let μ := bernoulliProdMeasure profile; let T := siteShift v
  have hmp : MeasurePreserving T μ μ := measurePreserving_siteShift hper
  refine Ergodic.of_preimage_eq hmp fun A hA hinv ↦ ?_
  have hdiff : ∀ X Y : Set (SiteConfig d), |μ.real X - μ.real Y| ≤ μ.real (X ∆ Y) := fun X Y ↦
    abs_sub_le_iff.mpr
      ⟨by linarith [measureReal_mono (μ := μ) (show X ⊆ Y ∪ (X ∆ Y) from fun ω h ↦ by
            by_cases hY : ω ∈ Y <;> simp_all), measureReal_union_le (μ := μ) Y (X ∆ Y)],
       by linarith [measureReal_mono (μ := μ) (show Y ⊆ X ∪ (X ∆ Y) from fun ω h ↦ by
            by_cases hX : ω ∈ X <;> simp_all), measureReal_union_le (μ := μ) X (X ∆ Y)]⟩
  have hprob_eq : μ.real A = μ.real A * μ.real A := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨C, hC_ring, hC_dist⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ)
      (isSetRing_siteCylinderRing (Fin d → ℤ))
      ⟨{Set.univ}, Set.countable_singleton _,
        Set.singleton_subset_iff.mpr ⟨∅, Set.univ, by ext; simp⟩, by simp⟩
      (measurableSpace_pi_eq_generateFrom_siteCylinderRing _) hA
      (ENNReal.ofReal_pos.mpr (by linarith : 0 < ε / 4))
    obtain ⟨n, hmix⟩ := bernoulliProdMeasure_inter_siteShift_eq_mul hv hper hC_ring
    have hinv_n : (T^[n]) ⁻¹' A = A := by
      clear hmix; induction n with
      | zero => rfl | succ _ ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hinv]
    have hmC : MeasurableSet C := (measurableSpace_pi_eq_generateFrom_siteCylinderRing _).symm ▸
      MeasurableSpace.measurableSet_generateFrom hC_ring
    have hsym_n : μ (((T^[n]) ⁻¹' C) ∆ A) = μ (C ∆ A) := by
      rw [show ((T^[n]) ⁻¹' C) ∆ A = (T^[n]) ⁻¹' (C ∆ A) by
        ext ω; simp only [Set.mem_symmDiff, Set.mem_preimage]
        have : (T^[n]) ω ∈ A ↔ ω ∈ A := by change ω ∈ (T^[n]) ⁻¹' A ↔ ω ∈ A; rw [hinv_n]
        tauto]
      exact (hmp.iterate n).measure_preimage (hmC.symmDiff hA).nullMeasurableSet
    have hC_real : μ.real (C ∆ A) < ε / 4 :=
      (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hC_dist).trans_eq
        (ENNReal.toReal_ofReal (by linarith))
    have hinter_abs : |μ.real A - μ.real C * μ.real C| ≤ 2 * μ.real (C ∆ A) := by
      rw [show μ.real C * μ.real C = μ.real (C ∩ (T^[n]) ⁻¹' C) by
        change _ = (μ _).toReal; rw [hmix, ENNReal.toReal_mul]; rfl]
      refine (hdiff _ _).trans <| (measureReal_mono (show (A ∆ (C ∩ (T^[n]) ⁻¹' C)) ⊆
        (C ∆ A) ∪ (((T^[n]) ⁻¹' C) ∆ A) from fun ω hω ↦ by
          simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at hω ⊢; tauto)).trans
        ((measureReal_union_le _ _).trans ?_)
      rw [measureReal_def (s := ((T^[n]) ⁻¹' C) ∆ A), hsym_n, ← measureReal_def]; linarith
    have hsq : |μ.real C * μ.real C - μ.real A * μ.real A| ≤ 2 * |μ.real A - μ.real C| := by
      have hle2 : |μ.real C + μ.real A| ≤ 2 := by
        rw [abs_of_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)]
        linarith [show μ.real C ≤ 1 by simp, show μ.real A ≤ 1 by simp]
      rw [show μ.real C * μ.real C - μ.real A * μ.real A =
          (μ.real C - μ.real A) * (μ.real C + μ.real A) by ring, abs_mul, abs_sub_comm]
      nlinarith [abs_nonneg (μ.real A - μ.real C)]
    rw [Real.dist_eq]
    have hAC : |μ.real A - μ.real C| ≤ μ.real (C ∆ A) := abs_sub_comm (μ.real C) _ ▸ hdiff C A
    linarith [abs_sub_le (μ.real A) (μ.real C * μ.real C) (μ.real A * μ.real A)]
  rw [Filter.eventuallyEmptyOrUniv_iff']
  rcases mul_eq_zero.mp (by linarith : μ.real A * (1 - μ.real A) = 0) with h0 | h1
  · left; rw [ae_eq_empty]
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
  · right; rw [ae_eq_univ, prob_compl_eq_zero_iff hA]
    exact (ENNReal.toReal_eq_one_iff (μ A)).mp (by rw [measureReal_def] at h1; linarith)

/-- **Zero–one law for sub-invariant measurable events** under a nonzero periodic lattice shift. -/
theorem bernoulliProdMeasure_eq_zero_or_one_of_siteShift_sub_invariant {d : ℕ}
    {profile : (Fin d → ℤ) → unitInterval} {v : Fin d → ℤ} (hv : v ≠ 0)
    (hper : ∀ z, profile (z + v) = profile z) {A : Set (SiteConfig d)} (hA : MeasurableSet A)
    (hsub : siteShift v ⁻¹' A ⊆ A) :
    bernoulliProdMeasure profile A = 0 ∨ bernoulliProdMeasure profile A = 1 := by
  have hmp := measurePreserving_siteShift hper
  have hdiff0 : bernoulliProdMeasure profile (A \ siteShift v ⁻¹' A) = 0 := by
    rw [measure_sdiff hsub (hA.preimage (measurable_siteShift v)).nullMeasurableSet
      (measure_ne_top _ _), hmp.measure_preimage hA.nullMeasurableSet, tsub_self]
  exact (ergodic_siteShift hv hper).prob_eq_zero_or_one hA.nullMeasurableSet
    (ae_eq_set.mpr ⟨measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset (by simp), hdiff0⟩)

/-- **Zero–one law for shift-invariant measurable events** under a nonzero periodic lattice shift.
-/
theorem bernoulliProdMeasure_eq_zero_or_one_of_siteShift_invariant {d : ℕ}
    {profile : (Fin d → ℤ) → unitInterval} {v : Fin d → ℤ} (hv : v ≠ 0)
    (hper : ∀ z, profile (z + v) = profile z) {A : Set (SiteConfig d)} (hA : MeasurableSet A)
    (hinv : siteShift v ⁻¹' A = A) :
    bernoulliProdMeasure profile A = 0 ∨ bernoulliProdMeasure profile A = 1 :=
  bernoulliProdMeasure_eq_zero_or_one_of_siteShift_sub_invariant hv hper hA hinv.subset

end SiteShiftErgodicity

/-! ### Almost-Sure Unboundedness Characterization and Zero–One Law (`lem:01`) -/

section Lemma01

/-- Unit $\ell_1$ decrease along a $-e_j$ step toward $y$. -/
theorem intL1Dist_sub_stdBasis_step {d : ℕ} {y z : Fin d → ℤ} {j : Fin d}
    (hlt : y j < z j) : intL1Dist y (z - stdBasis j) + 1 = intL1Dist y z := by
  have h1 : (y j - (z j - stdBasis j j)).natAbs + 1 = (y j - z j).natAbs := by simp; omega
  have hrest : ∑ r ∈ Finset.univ.erase j, (y r - (z - stdBasis j) r).natAbs =
      ∑ r ∈ Finset.univ.erase j, (y r - z r).natAbs :=
    Finset.sum_congr rfl fun r hr ↦ by simp [(Finset.mem_erase.mp hr).1]
  simp only [intL1Dist_def, intL1Norm_def, Pi.sub_apply] at hrest ⊢
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hrest]; omega

/-- Unit $\ell_1$ decrease along a $+e_j$ step toward $y$. -/
theorem intL1Dist_add_stdBasis_step {d : ℕ} {y z : Fin d → ℤ} {j : Fin d}
    (hgt : z j < y j) : intL1Dist y (z + stdBasis j) + 1 = intL1Dist y z := by
  have h1 : (y j - (z j + stdBasis j j)).natAbs + 1 = (y j - z j).natAbs := by simp; omega
  have hrest : ∑ r ∈ Finset.univ.erase j, (y r - (z + stdBasis j) r).natAbs =
      ∑ r ∈ Finset.univ.erase j, (y r - z r).natAbs :=
    Finset.sum_congr rfl fun r hr ↦ by simp [(Finset.mem_erase.mp hr).1]
  simp only [intL1Dist_def, intL1Norm_def, Pi.sub_apply, Pi.add_apply] at hrest ⊢
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hrest]; omega

/-- Probability of a finite cylinder of `true` sites under `bernoulliProdMeasure`. -/
theorem bernoulliProdMeasure_all_true_fin {d : ℕ} (profile : (Fin d → ℤ) → unitInterval)
    {n : ℕ} (f : Fin n → Fin d → ℤ) (hf : Function.Injective f) :
    (bernoulliProdMeasure profile).real {ω : SiteConfig d | ∀ j : Fin n, ω (f j) = true} =
      ∏ j : Fin n, (profile (f j) : ℝ) := by
  let S : Finset (Fin d → ℤ) := Finset.univ.image f
  let A : Set (SiteConfig d) := {ω | ∀ j : Fin n, ω (f j) = true}
  have hdep : DependsOn A S := fun ω₁ ω₂ h ↦ by
    simp only [A, Set.mem_ofPred_eq]
    exact forall_congr' fun j ↦ by rw [h (f j) (Finset.mem_image_of_mem f (Finset.mem_univ j))]
  rw [bernoulliProdMeasure_real_eq_restrictEvent _ hdep]
  have hrest : restrictEvent A S = {fun _ : S ↦ true} := by
    ext ξ; simp only [mem_restrictEvent, A, Set.mem_ofPred_eq, Set.mem_singleton_iff, funext_iff]
    refine ⟨fun h ⟨x, hx⟩ ↦ ?_, fun h j ↦ ?_⟩
    · rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      simpa [extendByFalse_of_mem S ξ hx] using h j
    · have hx : f j ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ j)
      rw [extendByFalse_of_mem S ξ hx]; exact h ⟨f j, hx⟩
  rw [hrest, bernoulliProdMeasure_real_singleton]
  simp only [↓reduceIte]
  exact (Finset.prod_coe_sort S (fun x ↦ (profile x : ℝ))).trans
    (Finset.prod_image (fun a _ b _ h ↦ hf h))

/-- Probability of a finite cylinder of `true` sites under `halfOrthantProb`. -/
theorem bernoulliHomMeasure_all_true_fin {d : ℕ} (p : unitInterval) {n : ℕ}
    (f : Fin n → Fin d → ℤ) (hf : Function.Injective f) :
    halfOrthantProb d p {ω : SiteConfig d | ∀ j : Fin n, ω (f j) = true} =
      ((toNNReal p : ℝ≥0∞) ^ n) := by
  have hreal : (halfOrthantProb d p).real {ω : SiteConfig d | ∀ j : Fin n, ω (f j) = true} =
      (p : ℝ) ^ n := by
    rw [halfOrthantProb_def, bernoulliHomMeasure_def, bernoulliProdMeasure_all_true_fin _ f hf]
    simp
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.pow_ne_top ENNReal.coe_ne_top),
    ← measureReal_def, hreal, ENNReal.toReal_pow, ENNReal.coe_toReal, coe_toNNReal]

/-- Probability of a finite cylinder of `false` sites under `halfOrthantProb`. -/
theorem bernoulliHomMeasure_all_false_fin {d : ℕ} (p : unitInterval) {n : ℕ}
    (f : Fin n → Fin d → ℤ) (hf : Function.Injective f) :
    halfOrthantProb d p {ω : SiteConfig d | ∀ j : Fin n, ω (f j) = false} =
      ((toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ n) := by
  have hm : MeasurableSet {ω : SiteConfig d | ∀ j : Fin n, ω (f j) = true} := by
    rw [show {ω : SiteConfig d | ∀ j : Fin n, ω (f j) = true} =
        ⋂ j : Fin n, (fun ω : SiteConfig d ↦ ω (f j)) ⁻¹' {true} by ext ω; simp]
    exact MeasurableSet.iInter fun j ↦
      (measurableSet_singleton true).preimage (measurable_pi_apply _)
  have hpre : flipConfig ⁻¹' {ω : SiteConfig d | ∀ j : Fin n, ω (f j) = true} =
      {ω : SiteConfig d | ∀ j : Fin n, ω (f j) = false} := by ext ω; simp [flipConfig_apply]
  rw [← hpre, halfOrthantProb_def, ← Measure.map_apply measurable_flipConfig hm,
    map_flipConfig_bernoulliHomMeasure, ← halfOrthantProb_def]
  exact bernoulliHomMeasure_all_true_fin (unitInterval.symm p) f hf

/-- Almost surely under any Bernoulli product measure bounded uniformly below $1$, every downward
axis ray $\{y - m e_i : m \in \mathbb{N}\}$ contains a site in $\Omega_0$. -/
theorem ae_exists_downward_ray_false_of_bdd {d : ℕ} {profile : (Fin d → ℤ) → unitInterval}
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hprof : ∀ z, (profile z : ℝ) ≤ r) :
    ∀ᵐ ω ∂bernoulliProdMeasure profile,
      ∀ (y : Fin d → ℤ) (i : Fin d), ∃ m : ℕ, ω (y - (m : ℤ) • stdBasis i) = false := by
  rw [ae_all_iff]; intro y; rw [ae_all_iff]; intro i; rw [ae_iff]
  rw [show {ω : SiteConfig d | ¬ ∃ m : ℕ, ω (y - (m : ℤ) • stdBasis i) = false} =
      {ω : SiteConfig d | ∀ m : ℕ, ω (y - (m : ℤ) • stdBasis i) = true} by ext ω; simp]
  let f : ℕ → Fin d → ℤ := fun m ↦ y - (m : ℤ) • stdBasis i
  have hf : Function.Injective f := fun m₁ m₂ h ↦ by
    have hi := congr_fun h i
    simp only [f, Pi.sub_apply, Pi.smul_apply, stdBasis_apply, ↓reduceIte, smul_eq_mul,
      mul_one] at hi; omega
  have hle : ∀ N : ℕ,
      (bernoulliProdMeasure profile).real {ω : SiteConfig d | ∀ m : ℕ, ω (f m) = true} ≤
        r ^ N := fun N ↦ by
    have hsub : {ω : SiteConfig d | ∀ m : ℕ, ω (f m) = true} ⊆
        {ω : SiteConfig d | ∀ j : Fin N, ω (f j.1) = true} := fun ω hω j ↦ hω j.1
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    rw [bernoulliProdMeasure_all_true_fin profile (fun j : Fin N ↦ f j.1)
      (hf.comp Fin.val_injective)]
    exact (Finset.prod_le_prod₀ (fun j _ ↦ (profile _).2.1) (fun j _ ↦ hprof _)).trans_eq (by simp)
  have hreal0 : (bernoulliProdMeasure profile).real
      {ω : SiteConfig d | ∀ m : ℕ, ω (f m) = true} = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1) hle) measureReal_nonneg
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal0
  exact hreal0.resolve_right (measure_ne_top _ _)

private lemma clusterIn_eq_region_of_ray {d : ℕ} {ω : SiteConfig d}
    {R : Set (Fin d → ℤ)} {x y : Fin d → ℤ} {i : Fin d}
    (hray : ∀ (z : Fin d → ℤ), ∃ m : ℕ, ω (z - (m : ℤ) • stdBasis i) = false)
    (hx : x ∈ R) (hy : y ∈ R) (hR_shift : ∀ z ∈ R, ∀ k : ℤ, z + k • stdBasis i ∈ R)
    (hR_solid : ∀ {u v : Fin d → ℤ}, u ∈ halfOrthantClusterIn R ω x → v ∈ R → u ≤ v →
      v ∈ halfOrthantClusterIn R ω x)
    (hR_geo : ∀ z ∈ R, ∀ j : Fin d,
      (y j < z j → z - stdBasis j ∈ R) ∧ (z j < y j → z + stdBasis j ∈ R))
    (hnotbdd : ¬ BddBelow {k : ℤ | y + k • stdBasis i ∈ halfOrthantClusterIn R ω x}) :
    halfOrthantClusterIn R ω x = R := by
  have hray_y : ∀ k : ℕ, y - (k : ℤ) • stdBasis i ∈ halfOrthantClusterIn R ω x := fun k ↦ by
    have hnot : ¬ ∀ m ∈ {t : ℤ | y + t • stdBasis i ∈ halfOrthantClusterIn R ω x}, -(k : ℤ) ≤ m :=
      fun h ↦ hnotbdd ⟨-(k : ℤ), h⟩
    push Not at hnot; obtain ⟨m, hm_mem, hm_lt⟩ := hnot
    exact hR_solid hm_mem (by simpa [neg_smul, sub_eq_add_neg] using hR_shift y hy (-(k : ℤ)))
      (by simpa [neg_smul, sub_eq_add_neg] using add_smul_stdBasis_le_of_le y i (le_of_lt hm_lt))
  let G : Set (Fin d → ℤ) :=
    {z | z ∈ R ∧ ∀ k : ℕ, z - (k : ℤ) • stdBasis i ∈ halfOrthantClusterIn R ω x}
  have hG_add : ∀ z ∈ G, ∀ j : Fin d, z + stdBasis j ∈ R → z + stdBasis j ∈ G :=
    fun z ⟨_, hz⟩ j hR ↦ ⟨hR, fun k ↦ hR_solid (hz k)
      (by simpa [neg_smul, sub_eq_add_neg] using hR_shift (z + stdBasis j) hR (-(k : ℤ)))
      fun r ↦ by by_cases hrj : r = j <;> simp [hrj]⟩
  have hG_sub : ∀ z ∈ G, ∀ j : Fin d, z - stdBasis j ∈ R → z - stdBasis j ∈ G :=
    fun z ⟨hzR, hz⟩ j hR ↦ ⟨hR, fun k ↦ by
      obtain ⟨m, hm⟩ := hray (z - (k : ℤ) • stdBasis i)
      have hpt : (z - (k : ℤ) • stdBasis i) - (m : ℤ) • stdBasis i =
          z - ((k + m : ℕ) : ℤ) • stdBasis i := by
        ext r; by_cases hri : r = i
        · subst hri; simp; ring
        · simp [hri]
      rw [hpt] at hm
      have hkmR : z - ((k + m : ℕ) : ℤ) • stdBasis i ∈ R := by
        rw [show z - ((k + m : ℕ) : ℤ) • stdBasis i =
            z + (-((k + m : ℕ) : ℤ)) • stdBasis i by rw [neg_smul, sub_eq_add_neg]]
        exact hR_shift z hzR (-((k + m : ℕ) : ℤ))
      have hkmSubR : z - ((k + m : ℕ) : ℤ) • stdBasis i - stdBasis j ∈ R := by
        rw [show z - ((k + m : ℕ) : ℤ) • stdBasis i - stdBasis j =
            (z - stdBasis j) + (-((k + m : ℕ) : ℤ)) • stdBasis i by rw [neg_smul]; abel]
        exact hR_shift (z - stdBasis j) hR _
      exact hR_solid
        (Relation.ReflTransGen.tail (hz (k + m)) ⟨hkmR, hkmSubR, halfOrthantStep_sub_single hm j⟩)
        (by simpa [neg_smul, sub_eq_add_neg] using hR_shift (z - stdBasis j) hR (-(k : ℤ)))
        fun r ↦ by by_cases hri : r = i <;> by_cases hrj : r = j <;> simp [hri, hrj] <;> omega⟩
  have hG_all : ∀ z ∈ R, z ∈ G := by
    suffices ∀ n : ℕ, ∀ z ∈ R, intL1Dist y z = n → z ∈ G from
      fun z hz ↦ this (intL1Dist y z) z hz rfl
    intro n; induction n with
    | zero => intro z _ hz; rw [intL1Dist_eq_zero_iff] at hz; subst hz; exact ⟨hy, hray_y⟩
    | succ n ih =>
      intro z hzR hz
      have hne : y ≠ z := fun h ↦ by rw [h, intL1Dist_self] at hz; omega
      obtain ⟨j, hj⟩ : ∃ j : Fin d, y j ≠ z j := by by_contra! h; exact hne (funext h)
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · simpa [sub_add_cancel] using hG_add (z - stdBasis j)
          (ih _ ((hR_geo z hzR j).1 hlt) (by have := intL1Dist_sub_stdBasis_step hlt; omega)) j
          (by simpa [sub_add_cancel] using hzR)
      · simpa [add_sub_cancel_right] using hG_sub (z + stdBasis j)
          (ih _ ((hR_geo z hzR j).2 hgt) (by have := intL1Dist_add_stdBasis_step hgt; omega)) j
          (by simpa [add_sub_cancel_right] using hzR)
  exact Set.Subset.antisymm (envClusterIn_subset_region hx) fun z hz ↦ by
    simpa using (hG_all z hz).2 0

private lemma halfOrthantClusterIn_univ {d : ℕ} (ω : SiteConfig d) (x : Fin d → ℤ) :
    halfOrthantClusterIn Set.univ ω x = halfOrthantCluster ω x := by
  ext y; simp only [halfOrthantClusterIn_def, halfOrthantCluster_def, mem_envClusterIn,
    mem_envCluster]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact Relation.ReflTransGen.mono (fun _ _ hs ↦ hs.2.2) x y h
  · exact Relation.ReflTransGen.mono (fun _ _ hs ↦ ⟨trivial, trivial, hs⟩) x y h

/-- **Lemma `lem:01` part (1)**: in dimension $d \ge 1$, for $p, q < 1$ and any
$x \in \mathbb{Z}^d$, almost surely under $\mathbb{P}_{p, q}$, $\mathcal{C}_x = \mathbb{Z}^d$
if and only if $\mathcal{C}_x$ is not bounded below. -/
theorem ae_halfOrthantCluster_eq_univ_iff_not_isBddBelowZ {d : ℕ} (hd : 1 ≤ d)
    {p q : unitInterval} (hp1 : (p : ℝ) < 1) (hq1 : (q : ℝ) < 1) (x : Fin d → ℤ) :
    ∀ᵐ ω ∂disturbedProb d p q,
      halfOrthantCluster ω x = Set.univ ↔ ¬ IsBddBelowZ (halfOrthantCluster ω x) := by
  let r : ℝ := max (p : ℝ) (q : ℝ)
  have hprof : ∀ z, (disturbedProfile d p q z : ℝ) ≤ r := fun z ↦ by
    by_cases hz : z ∈ sublatticeVd d <;> simp [hz, r]
  filter_upwards [ae_exists_downward_ray_false_of_bdd (le_trans p.2.1 (le_max_left _ _))
    (max_lt hp1 hq1) hprof] with ω hray
  refine ⟨fun huniv hbdd ↦ ?_, fun hunbdd ↦ ?_⟩
  · obtain ⟨b, hb⟩ := hbdd ⟨0, by omega⟩ 0
    have hlt : b - 1 ∈ {k : ℤ | (0 : Fin d → ℤ) + k • stdBasis ⟨0, by omega⟩ ∈
        halfOrthantCluster ω x} := by rw [huniv]; trivial
    have := hb hlt; omega
  · simp only [isBddBelowZ_def, isCoordBddBelow_def, not_forall] at hunbdd
    obtain ⟨i, y, hnotbdd⟩ := hunbdd
    rw [← halfOrthantClusterIn_univ] at hnotbdd ⊢
    exact clusterIn_eq_region_of_ray (fun z ↦ hray z i) trivial trivial (fun _ _ _ ↦ trivial)
      (fun hu _ hle ↦ by
        rw [halfOrthantClusterIn_univ] at hu ⊢; exact halfOrthantCluster_solidAbove ω hu hle)
      (fun _ _ _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩) hnotbdd

/-- **Lemma `lem:01` part (2)**: for $d \ge 1$, $p < 1$, and $x \in S^{\{1, 2\}}$, almost surely
under $\mathbb{P}_p$ on $\mathbb{Z}^{d+1}$, $\mathcal{C}_x^{\{1, 2\}} = S^{\{1, 2\}}$ if and only
if $\mathcal{C}_x^{\{1, 2\}}$ is not bounded below. -/
theorem ae_slabCluster_eq_slabSet_iff_not_isBddBelowZ {d : ℕ} (hd : 1 ≤ d) {p : unitInterval}
    (hp1 : (p : ℝ) < 1) {x : Fin (d + 1) → ℤ} (hx : x ∈ slabSet d) :
    ∀ᵐ ω ∂halfOrthantProb (d + 1) p,
      slabCluster d ω x = slabSet d ↔ ¬ IsBddBelowZ (slabCluster d ω x) := by
  have hray : ∀ᵐ ω ∂halfOrthantProb (d + 1) p,
      ∀ (y : Fin (d + 1) → ℤ) (i : Fin (d + 1)),
        ∃ m : ℕ, ω (y - (m : ℤ) • stdBasis i) = false :=
    ae_exists_downward_ray_false_of_bdd p.2.1 hp1 (fun _ ↦ le_rfl)
  filter_upwards [hray] with ω hray
  refine ⟨fun hfull hbdd ↦ ?_, fun hunbdd ↦ ?_⟩
  · let i₀ : Fin (d + 1) := ⟨0, by omega⟩
    have hi₀_ne : i₀ ≠ Fin.last d := fun h ↦ by
      have := congrArg Fin.val h; simp [i₀] at this; omega
    obtain ⟨b, hb⟩ := hbdd i₀ x
    have hmem : x + (b - 1) • stdBasis i₀ ∈ slabSet d := by
      simpa [mem_slabSet, Pi.add_apply, Pi.smul_apply, stdBasis_apply, hi₀_ne.symm] using hx
    have := hb (show b - 1 ∈ {k : ℤ | x + k • stdBasis i₀ ∈ slabCluster d ω x} from by
      rw [hfull]; exact hmem); omega
  · simp only [isBddBelowZ_def, isCoordBddBelow_def, not_forall] at hunbdd
    obtain ⟨i, y, hnotbdd⟩ := hunbdd
    have hi_ne : i ≠ Fin.last d := fun hi ↦ by
      subst hi; refine hnotbdd ⟨1 - y (Fin.last d), fun k hk ↦ ?_⟩
      have hmem : y + k • stdBasis (Fin.last d) ∈ slabSet d := envClusterIn_subset_region hx hk
      simp only [mem_slabSet, Pi.add_apply, Pi.smul_apply, stdBasis_apply, ↓reduceIte,
        smul_eq_mul, mul_one] at hmem; omega
    have hy_mem : y ∈ slabSet d := by
      have hnot : ¬ ∀ m ∈ {t : ℤ | y + t • stdBasis i ∈ slabCluster d ω x}, (0 : ℤ) ≤ m :=
        fun h ↦ hnotbdd ⟨0, h⟩
      push Not at hnot; obtain ⟨m, hm_mem, _⟩ := hnot
      have hS : y + m • stdBasis i ∈ slabSet d := envClusterIn_subset_region hx hm_mem
      simpa [mem_slabSet, Pi.add_apply, Pi.smul_apply, stdBasis_apply, hi_ne.symm] using hS
    refine clusterIn_eq_region_of_ray (fun z ↦ hray z i) hx hy_mem
      (fun z hz k ↦ by
        simpa [mem_slabSet, Pi.add_apply, Pi.smul_apply, stdBasis_apply, hi_ne.symm] using hz)
      (fun hu hv hle ↦ slabCluster_solidAbove ω hx hu hv hle)
      (fun z hz j ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩) hnotbdd
    · by_cases hjL : j = Fin.last d
      · subst hjL
        rcases mem_slabSet.mp hy_mem with hy1 | hy2 <;> rcases mem_slabSet.mp hz with hz1 | hz2 <;>
          simp only [mem_slabSet, Pi.sub_apply, stdBasis_apply, ↓reduceIte] <;> omega
      · simpa [mem_slabSet, Pi.sub_apply, stdBasis_apply, Ne.symm hjL] using hz
    · by_cases hjL : j = Fin.last d
      · subst hjL
        rcases mem_slabSet.mp hy_mem with hy1 | hy2 <;> rcases mem_slabSet.mp hz with hz1 | hz2 <;>
          simp only [mem_slabSet, Pi.add_apply, stdBasis_apply, ↓reduceIte] <;> omega
      · simpa [mem_slabSet, Pi.add_apply, stdBasis_apply, Ne.symm hjL] using hz

/-- **Lemma `lem:01` part (3a)**: in dimension $d \ge 1$, for any $p, q \in [0, 1]$ and
$x \in \mathbb{Z}^d$, $\mathbb{P}_{p, q}(\mathcal{C}_x = \mathbb{Z}^d) \in \{0, 1\}$. -/
theorem disturbedProb_halfOrthantFullEvent_eq_zero_or_one {d : ℕ} (hd : 1 ≤ d)
    (p q : unitInterval) (x : Fin d → ℤ) :
    disturbedProb d p q (halfOrthantFullEvent d x) = 0 ∨
      disturbedProb d p q (halfOrthantFullEvent d x) = 1 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let v : Fin d → ℤ := (sublatticePrime d : ℤ) • stdBasis i₀
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h0 := congrFun h i₀
    simp only [v, Pi.smul_apply, stdBasis_apply, ↓reduceIte, smul_eq_mul, mul_one,
      Pi.zero_apply] at h0
    have := sublatticePrime_pos d; omega
  have hv_nonneg : 0 ≤ v := fun j ↦ by by_cases hji : j = i₀ <;> simp [v, hji]
  refine bernoulliProdMeasure_eq_zero_or_one_of_siteShift_sub_invariant hv_ne
    (disturbedProfile_add_of_mem_sublatticeVd d p q (prime_smul_mem_sublatticeVd (stdBasis i₀)))
    (measurableSet_halfOrthantFullEvent d x) fun ω hω ↦ ?_
  rw [Set.mem_preimage, mem_halfOrthantFullEvent] at hω
  rw [mem_halfOrthantFullEvent, Set.eq_univ_iff_forall]; intro y
  have hy_shift : y - v ∈ envCluster (posDirs d) (allDirs d) (siteShift v ω) x := by
    rw [← halfOrthantCluster_def, hω]; trivial
  have hy_from_xv : y ∈ halfOrthantCluster ω (x + v) := by
    have htr := (mem_envCluster_translate (posDirs d) (allDirs d) ω v x (y - v)).mp hy_shift
    rw [sub_add_cancel] at htr; exact htr
  exact envCluster_trans (halfOrthantCluster_solidAbove ω (self_mem_halfOrthantCluster ω x)
    (le_add_of_nonneg_right hv_nonneg)) hy_from_xv

/-- **Lemma `lem:01` part (3a)** for the homogeneous half-orthant model. -/
theorem halfOrthantProb_fullEvent_eq_zero_or_one {d : ℕ} (hd : 1 ≤ d)
    (p : unitInterval) (x : Fin d → ℤ) :
    halfOrthantProb d p (halfOrthantFullEvent d x) = 0 ∨
      halfOrthantProb d p (halfOrthantFullEvent d x) = 1 := by
  rw [← disturbedProb_diag]; exact disturbedProb_halfOrthantFullEvent_eq_zero_or_one hd p p x

/-- **Lemma `lem:01` part (3b)**: for $d \ge 1$, any $p \in [0, 1]$, and $x \in S^{\{1, 2\}}$,
$\mathbb{P}_p(\mathcal{C}_x^{\{1, 2\}} = S^{\{1, 2\}}) \in \{0, 1\}$. -/
theorem halfOrthantProb_slabFullEvent_eq_zero_or_one {d : ℕ} (hd : 1 ≤ d) (p : unitInterval)
    {x : Fin (d + 1) → ℤ} (hx : x ∈ slabSet d) :
    halfOrthantProb (d + 1) p (slabFullEvent d x) = 0 ∨
      halfOrthantProb (d + 1) p (slabFullEvent d x) = 1 := by
  let i₀ : Fin (d + 1) := ⟨0, by omega⟩
  have hi₀_ne : i₀ ≠ Fin.last d := fun h ↦ by
    have := congrArg Fin.val h; simp [i₀] at this; omega
  let v : Fin (d + 1) → ℤ := stdBasis i₀
  have hv_ne : v ≠ 0 := fun h ↦ by have h0 := congrFun h i₀; simp [v] at h0
  have hv_slab : ∀ z, z + v ∈ slabSet d ↔ z ∈ slabSet d := fun z ↦ by
    simp [mem_slabSet, v, hi₀_ne.symm]
  have hshift_fwd : ∀ (ω : SiteConfig (d + 1)) (u w : Fin (d + 1) → ℤ),
      w ∈ slabCluster d (siteShift v ω) u → w + v ∈ slabCluster d ω (u + v) := by
    intro ω u w h; induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact ih.tail ⟨(hv_slab _).mpr hstep.1, (hv_slab _).mpr hstep.2.1,
        (envStep_translate _ _ ω v _ _).mp hstep.2.2⟩
  rw [halfOrthantProb_def, bernoulliHomMeasure_def]
  refine bernoulliProdMeasure_eq_zero_or_one_of_siteShift_sub_invariant hv_ne (fun _ ↦ rfl)
    (measurableSet_slabFullEvent d x) fun ω hω ↦ ?_
  rw [Set.mem_preimage, mem_slabFullEvent] at hω; rw [mem_slabFullEvent]
  refine Set.Subset.antisymm (envClusterIn_subset_region hx) fun y hy ↦ ?_
  have hy_subS : y - v ∈ slabSet d := (hv_slab (y - v)).mp (by simpa [sub_add_cancel] using hy)
  have hy_from_xv : y ∈ slabCluster d ω (x + v) := by
    have htr := hshift_fwd ω x (y - v) (by rw [hω]; exact hy_subS)
    rw [sub_add_cancel] at htr; exact htr
  exact envClusterIn_trans (slabCluster_solidAbove ω hx (self_mem_halfOrthantClusterIn _ ω x)
    ((hv_slab x).mpr hx) (le_add_stdBasis x i₀)) hy_from_xv

/-- Translation invariance of `halfOrthantFullEvent` under `halfOrthantProb`. -/
theorem halfOrthantProb_fullEvent_eq_origin {d : ℕ} (p : unitInterval) (x : Fin d → ℤ) :
    halfOrthantProb d p (halfOrthantFullEvent d x) =
      halfOrthantProb d p (halfOrthantFullEvent d 0) := by
  have hpre : siteShift x ⁻¹' halfOrthantFullEvent d 0 = halfOrthantFullEvent d x := by
    ext ω; simp only [Set.mem_preimage, mem_halfOrthantFullEvent, Set.eq_univ_iff_forall]
    refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
    · have htr := (mem_envCluster_translate (posDirs d) (allDirs d) ω x 0 (y - x)).mp (h (y - x))
      rw [zero_add, sub_add_cancel] at htr; exact htr
    · refine (mem_envCluster_translate (posDirs d) (allDirs d) ω x 0 y).mpr ?_
      rw [zero_add]; exact h (y + x)
  rw [← hpre, halfOrthantProb_def, bernoulliHomMeasure_def]
  exact (measurePreserving_siteShift (v := x) (fun _ ↦ rfl)).measure_preimage
    (measurableSet_halfOrthantFullEvent d 0).nullMeasurableSet

end Lemma01

end Papers.arxiv_2208_13115
