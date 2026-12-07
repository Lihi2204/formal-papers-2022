module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Noonan, Anatoly Zhigljavsky,
   "Improving exploration strategies in large dimensions and rate of convergence of global
   random search algorithms", arXiv:2208.11542 (v2), https://arxiv.org/abs/2208.11542. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.SubspaceBall
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.Probability.StochasticGeometry.EuclideanTour.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.Distributions.UniformSphere

/-!
# Shared Carriers and Covering Definitions for Global Random Search

This module defines the Euclidean, measure-theoretic, and probabilistic objects used throughout the
formalization of Noonan and Zhigljavsky, *Improving exploration strategies in large dimensions and
rate of convergence of global random search algorithms*, `arXiv:2208.11542v2`, under standard Lean
axioms, reusing canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `Papers.«arxiv-2208.11542».constVec`, `Papers.«arxiv-2208.11542».deltaCube`,
  `Papers.«arxiv-2208.11542».upperHalfCube`, `Papers.«arxiv-2208.11542».quarterCubeVertices`:
  constant diagonal vectors, centered `δ`-cube `[1/2 - δ/2, 1/2 + δ/2]^d` (with `δ = 1` equal to
  `EuclideanSpace.unitCube d`), upper half-cube `[1/2, 1]^d`, and vertex set `{1/4, 3/4}^d` in
  `EuclideanSpace ℝ (Fin d)`.
* `Papers.«arxiv-2208.11542».restrictedBall`, `Papers.«arxiv-2208.11542».ballUnion`,
  `Papers.«arxiv-2208.11542».coveredRegion`, `Papers.«arxiv-2208.11542».IsWeakCovering`:
  restricted Euclidean balls, unions of balls, covered feasible subsets, and weak
  `(1 - γ)`-coverings, using `EuclideanSpace.unitBallVolume` for `V_d`.
* `Papers.«arxiv-2208.11542».designDist`, `Papers.«arxiv-2208.11542».coveringRadius`: distance from
  a point to a finite `n`-point design (bridged to `Metric.infDist`) and covering radius
  (instantiating `Metric.fillDistance`).
* `Papers.«arxiv-2208.11542».lebesgueUniformOn`, `Papers.«arxiv-2208.11542».coordUniformMeasure`
  (instantiating `TauCeti.Probability.uniformMeasure`), `Papers.«arxiv-2208.11542».deltaCubeMeasure`
  (with `δ = 1` equal to `EuclideanSpace.unitCubeMeasure d`),
  `Papers.«arxiv-2208.11542».expectedCoverage`, `Papers.«arxiv-2208.11542».ballCubeProb`:
  conditional Lebesgue uniform laws, product-measure coordinate representation on `C_δ`, expected
  coverage CDF `F_d(r, X_n)`, and single-ball `δ`-cube intersection probability `P_{U, δ, r}`.

## Source correspondence

Corresponds to `global_random_search.tex` (`arXiv:2208.11542v2`):
* Section 1 (`\label{eq:covering}`, lines 234–243): `restrictedBall`, `ballUnion`, `coveredRegion`,
  `IsWeakCovering`.
* Section 2.1 (`\label{eq:CR}`, `\label{eq:CR5}`, lines 283–303): `designDist`, `coveringRadius`.
* Section 2.3 (`\label{eq:ball}`, lines 530–537): `volume_closedBall_eq`,
  `volumeReal_closedBall_eq` via `EuclideanSpace.unitBallVolume`.
* Section 3.1 (`\label{eq:cdf_1}`, lines 626–631) and Section 3.2 (lines 711–715): `constVec`,
  `upperHalfCube`, `lebesgueUniformOn`, `lebesgueUniformOn_unitCube`, `expectedCoverage`.
* Section 4.1 (lines 855–859), Section 5 (`\label{eq:prob_u}`, `\label{Beta_density}`, lines
  1138–1148), and Section 6 (lines 1318–1320): `deltaCube`, `coordUniformMeasure`,
  `deltaCubeMeasure`, `ballCubeProb`, `quarterCubeVertices`.

See `README.md#formalization-notes` for downstream statement repairs.
-/

public section

namespace Papers.arxiv_2208_11542

open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal

/-! ### Ambient Euclidean cubes and constant diagonal vectors -/

/-- Constant vector `(a, ..., a)` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def constVec (d : ℕ) (a : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ : Fin d ↦ a)

theorem constVec_def (d : ℕ) (a : ℝ) :
    constVec d a = WithLp.toLp 2 (fun _ : Fin d ↦ a) := by rfl

@[simp]
theorem constVec_apply (d : ℕ) (a : ℝ) (i : Fin d) : constVec d a i = a := by rfl

@[simp]
theorem ofLp_constVec (d : ℕ) (a : ℝ) : (constVec d a).ofLp = fun _ : Fin d ↦ a := by rfl

/-- Norm squared of `x - constVec d a` as the sum of coordinatewise squared deviations. -/
theorem norm_sub_constVec_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (a : ℝ) :
    ‖x - constVec d a‖ ^ 2 = ∑ i : Fin d, (x i - a) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Norm squared of `x - y` in `EuclideanSpace ℝ (Fin d)` as a coordinate sum. -/
theorem norm_sub_sq_eq_sum {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ‖x - y‖ ^ 2 = ∑ i : Fin d, (x i - y i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- The centered `δ`-cube `C_δ = [1/2 - δ/2, 1/2 + δ/2]^d` inside `EuclideanSpace ℝ (Fin d)`. -/
def deltaCube (d : ℕ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Icc (1 / 2 - δ / 2) (1 / 2 + δ / 2)}

theorem deltaCube_def (d : ℕ) (δ : ℝ) :
    deltaCube d δ = {x | ∀ i : Fin d, x i ∈ Icc (1 / 2 - δ / 2) (1 / 2 + δ / 2)} := by rfl

@[simp]
theorem mem_deltaCube {d : ℕ} {δ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ deltaCube d δ ↔ ∀ i : Fin d, x i ∈ Icc (1 / 2 - δ / 2) (1 / 2 + δ / 2) := by rfl

/-- The upper half-cube `[1/2, 1]^d` inside `EuclideanSpace ℝ (Fin d)`. -/
def upperHalfCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Icc (1 / 2 : ℝ) 1}

theorem upperHalfCube_def (d : ℕ) :
    upperHalfCube d = {x | ∀ i : Fin d, x i ∈ Icc (1 / 2 : ℝ) 1} := by rfl

@[simp]
theorem mem_upperHalfCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ upperHalfCube d ↔ ∀ i : Fin d, x i ∈ Icc (1 / 2 : ℝ) 1 := by rfl

/-- The vertex set `{1/4, 3/4}^d` of the centered half-side cube `C_{1/2} = [1/4, 3/4]^d`. -/
def quarterCubeVertices (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i = 1 / 4 ∨ x i = 3 / 4}

theorem quarterCubeVertices_def (d : ℕ) :
    quarterCubeVertices d = {x | ∀ i : Fin d, x i = 1 / 4 ∨ x i = 3 / 4} := by rfl

@[simp]
theorem mem_quarterCubeVertices {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ quarterCubeVertices d ↔ ∀ i : Fin d, x i = 1 / 4 ∨ x i = 3 / 4 := by rfl

@[simp]
theorem deltaCube_one (d : ℕ) : deltaCube d 1 = EuclideanSpace.unitCube d := by
  ext x
  simp only [mem_deltaCube, EuclideanSpace.mem_unitCube_iff]
  norm_num

@[simp]
theorem deltaCube_zero (d : ℕ) : deltaCube d 0 = {constVec d (1 / 2)} := by
  ext x
  simp only [mem_deltaCube, mem_singleton_iff]
  constructor
  · intro hx
    ext i
    have hi := hx i
    simp only [constVec_apply]
    linarith [hi.1, hi.2]
  · rintro rfl i
    rw [constVec_apply]
    norm_num

theorem deltaCube_mono {d : ℕ} {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    deltaCube d δ₁ ⊆ deltaCube d δ₂ := fun _ hx i ↦
  ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

theorem deltaCube_subset_unitCube {d : ℕ} {δ : ℝ} (hδ : δ ≤ 1) :
    deltaCube d δ ⊆ EuclideanSpace.unitCube d :=
  (deltaCube_mono hδ).trans_eq (deltaCube_one d)

theorem constVec_mem_unitCube (d : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    constVec d a ∈ EuclideanSpace.unitCube d := by
  rw [EuclideanSpace.mem_unitCube_iff]
  intro i
  rw [constVec_apply]
  exact ⟨ha0, ha1⟩

theorem constVec_half_mem_deltaCube (d : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    constVec d (1 / 2) ∈ deltaCube d δ := by
  intro i
  rw [constVec_apply]
  exact ⟨by linarith, by linarith⟩

theorem quarterCubeVertices_subset_deltaCube_half (d : ℕ) :
    quarterCubeVertices d ⊆ deltaCube d (1 / 2) := by
  intro x hx i
  rcases hx i with h | h <;> rw [h] <;> norm_num

/-! ### Topological, convexity, and Lebesgue volume properties of axis-aligned boxes -/

private lemma preimage_ofLp_pi_Icc (d : ℕ) (a b : Fin d → ℝ) :
    (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' (Set.pi univ fun i ↦ Icc (a i) (b i)) =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Icc (a i) (b i)} := by
  ext x
  simp only [mem_preimage, mem_pi, mem_univ, forall_true_left, mem_ofPred_eq]

private lemma image_toLp_pi_Icc (d : ℕ) (a b : Fin d → ℝ) :
    (@WithLp.toLp 2 (Fin d → ℝ)) '' (Set.pi univ fun i ↦ Icc (a i) (b i)) =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Icc (a i) (b i)} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    exact hy i (mem_univ i)
  · intro hx
    exact ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩

/-- Any axis-aligned closed box in `EuclideanSpace ℝ (Fin d)` is compact. -/
theorem isCompact_axisBox (d : ℕ) (a b : Fin d → ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Icc (a i) (b i)} := by
  rw [← image_toLp_pi_Icc]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

theorem isClosed_axisBox (d : ℕ) (a b : Fin d → ℝ) :
    IsClosed {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Icc (a i) (b i)} :=
  (isCompact_axisBox d a b).isClosed

theorem measurableSet_axisBox (d : ℕ) (a b : Fin d → ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Icc (a i) (b i)} :=
  (isClosed_axisBox d a b).measurableSet

theorem convex_axisBox (d : ℕ) (a b : Fin d → ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Icc (a i) (b i)} := by
  intro x hx y hy u v hu hv huv i
  exact convex_Icc (a i) (b i) (hx i) (hy i) hu hv huv

/-- Lebesgue volume of an axis-aligned closed box in `EuclideanSpace ℝ (Fin d)`. -/
theorem volume_axisBox (d : ℕ) (a b : Fin d → ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Icc (a i) (b i)} =
      ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
  rw [← preimage_ofLp_pi_Icc]
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (ι := Fin d)
  rw [hmp.measure_preimage ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet)]
  have hpi : (Set.pi univ fun i : Fin d ↦ Icc (a i) (b i)) = Icc a b := by
    ext y
    simp only [mem_pi, mem_univ, forall_true_left, mem_Icc, Pi.le_def]
    exact forall_and
  rw [hpi, Real.volume_Icc_pi]

theorem convex_unitCube (d : ℕ) : Convex ℝ (EuclideanSpace.unitCube d) := by
  simp_rw [EuclideanSpace.unitCube_def]
  exact convex_axisBox d _ _

theorem nonempty_unitCube (d : ℕ) : (EuclideanSpace.unitCube d).Nonempty :=
  ⟨0, EuclideanSpace.zero_mem_unitCube d⟩

theorem isCompact_deltaCube (d : ℕ) (δ : ℝ) : IsCompact (deltaCube d δ) :=
  isCompact_axisBox d _ _

theorem isClosed_deltaCube (d : ℕ) (δ : ℝ) : IsClosed (deltaCube d δ) :=
  isClosed_axisBox d _ _

theorem measurableSet_deltaCube (d : ℕ) (δ : ℝ) : MeasurableSet (deltaCube d δ) :=
  measurableSet_axisBox d _ _

theorem convex_deltaCube (d : ℕ) (δ : ℝ) : Convex ℝ (deltaCube d δ) :=
  convex_axisBox d _ _

theorem nonempty_deltaCube (d : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : (deltaCube d δ).Nonempty :=
  ⟨constVec d (1 / 2), constVec_half_mem_deltaCube d hδ⟩

theorem measurableSet_upperHalfCube (d : ℕ) : MeasurableSet (upperHalfCube d) :=
  measurableSet_axisBox d _ _

@[simp]
theorem volumeReal_unitCube (d : ℕ) : volume.real (EuclideanSpace.unitCube d) = 1 := by
  simp [Measure.real, EuclideanSpace.volume_unitCube]

theorem volume_deltaCube (d : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume (deltaCube d δ) = ENNReal.ofReal (δ ^ d) := by
  rw [deltaCube_def, volume_axisBox, Finset.prod_const, Finset.card_fin]
  have hsub : (1 / 2 + δ / 2 : ℝ) - (1 / 2 - δ / 2) = δ := by ring
  rw [hsub, ENNReal.ofReal_pow hδ]

theorem volumeReal_deltaCube (d : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume.real (deltaCube d δ) = δ ^ d := by
  rw [Measure.real, volume_deltaCube d hδ, ENNReal.toReal_ofReal (pow_nonneg hδ d)]

theorem volume_upperHalfCube (d : ℕ) :
    volume (upperHalfCube d) = ENNReal.ofReal ((1 / 2 : ℝ) ^ d) := by
  rw [upperHalfCube_def, volume_axisBox, Finset.prod_const, Finset.card_fin]
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  rw [hsub, ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 1 / 2)]

theorem volumeReal_upperHalfCube (d : ℕ) :
    volume.real (upperHalfCube d) = (1 / 2 : ℝ) ^ d := by
  rw [Measure.real, volume_upperHalfCube d, ENNReal.toReal_ofReal (by positivity)]

/-! ### Balls, weak coverings, covering radius, and unit ball volume -/

/-- Intersection `B(x, r) = X ∩ closedBall(x, r)` of a closed Euclidean ball with `X`. -/
noncomputable def restrictedBall {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  X ∩ closedBall x r

theorem restrictedBall_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    restrictedBall X x r = X ∩ closedBall x r := by rfl

@[simp]
theorem mem_restrictedBall {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {x z : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    z ∈ restrictedBall X x r ↔ z ∈ X ∧ dist z x ≤ r := by rfl

/-- Union `𝓑(X_n, r) = ⋃ i, closedBall (pts i) r` of `n` closed Euclidean balls of radius `r`. -/
noncomputable def ballUnion {d n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ i : Fin n, closedBall (pts i) r

theorem ballUnion_def {d n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ballUnion pts r = ⋃ i : Fin n, closedBall (pts i) r := by rfl

@[simp]
theorem mem_ballUnion {d n : ℕ} {pts : Fin n → EuclideanSpace ℝ (Fin d)}
    {z : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    z ∈ ballUnion pts r ↔ ∃ i : Fin n, dist z (pts i) ≤ r := by
  simp [ballUnion]

/-- Covered feasible subset `B(X_n, r) = ⋃ i, restrictedBall X (pts i) r`. -/
noncomputable def coveredRegion {d n : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ i : Fin n, restrictedBall X (pts i) r

theorem coveredRegion_def {d n : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    coveredRegion X pts r = ⋃ i : Fin n, restrictedBall X (pts i) r := by rfl

theorem coveredRegion_eq_inter_ballUnion {d n : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    coveredRegion X pts r = X ∩ ballUnion pts r := by
  ext z
  simp [coveredRegion, restrictedBall, ballUnion]

@[simp]
theorem coveredRegion_subset {d n : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    coveredRegion X pts r ⊆ X := by
  rw [coveredRegion_eq_inter_ballUnion]
  exact inter_subset_left

/-- `pts` forms a weak `(1 - γ)`-covering of `X` at radius `r` if the covered subset has volume at
least `(1 - γ) * vol(X)`. -/
def IsWeakCovering {d n : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (r γ : ℝ) : Prop :=
  (1 - γ) * volume.real X ≤ volume.real (coveredRegion X pts r)

theorem isWeakCovering_def {d n : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (r γ : ℝ) :
    IsWeakCovering X pts r γ =
      ((1 - γ) * volume.real X ≤ volume.real (coveredRegion X pts r)) := by rfl

@[simp]
theorem isWeakCovering_iff {d n : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {pts : Fin n → EuclideanSpace ℝ (Fin d)} {r γ : ℝ} :
    IsWeakCovering X pts r γ ↔
      (1 - γ) * volume.real X ≤ volume.real (coveredRegion X pts r) := by rfl

theorem isWeakCovering_iff_div {d n : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : 0 < volume.real X) {pts : Fin n → EuclideanSpace ℝ (Fin d)} {r γ : ℝ} :
    IsWeakCovering X pts r γ ↔
      1 - γ ≤ volume.real (coveredRegion X pts r) / volume.real X :=
  (le_div_iff₀ hX).symm

/-- Lebesgue volume of a closed Euclidean ball of nonnegative radius `r` in `ℝ^d` equals
`ENNReal.ofReal (EuclideanSpace.unitBallVolume d * r ^ d)`. -/
theorem volume_closedBall_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) = ENNReal.ofReal (EuclideanSpace.unitBallVolume d * r ^ d) := by
  rw [Measure.addHaar_closedBall_center volume x r, EuclideanSpace.volume_closedBall_eq_ofReal d hr]

/-- Real-valued Lebesgue volume of a closed Euclidean ball of nonnegative radius `r` in `ℝ^d`. -/
theorem volumeReal_closedBall_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall x r) = EuclideanSpace.unitBallVolume d * r ^ d := by
  rw [Measure.real, Measure.addHaar_closedBall_center volume x r,
    EuclideanSpace.volume_closedBall_toReal_eq d hr]

/-- Distance `ρ(x, X_n) = min_{j : Fin n} dist x (pts j)` from `x` to a nonempty `n`-point
design. -/
noncomputable def designDist {d n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin d))
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j : Fin n ↦ dist x (pts j))

theorem designDist_def {d n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin d))
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) :
    designDist x pts =
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin n ↦ dist x (pts j)) := by rfl

theorem designDist_nonneg {d n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin d))
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) : 0 ≤ designDist x pts := by
  rw [designDist_def, Finset.le_inf'_iff]
  intro j _
  exact dist_nonneg

theorem designDist_le {d n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin d))
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    designDist x pts ≤ dist x (pts j) :=
  Finset.inf'_le _ (Finset.mem_univ j)

@[simp]
theorem designDist_le_iff {d n : ℕ} [NeZero n] {x : EuclideanSpace ℝ (Fin d)}
    {pts : Fin n → EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    designDist x pts ≤ r ↔ ∃ j : Fin n, dist x (pts j) ≤ r := by
  rw [designDist_def, Finset.inf'_le_iff]
  simp

theorem designDist_le_iff_mem_ballUnion {d n : ℕ} [NeZero n] {x : EuclideanSpace ℝ (Fin d)}
    {pts : Fin n → EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    designDist x pts ≤ r ↔ x ∈ ballUnion pts r := by
  rw [designDist_le_iff, mem_ballUnion]

theorem continuous_designDist {d n : ℕ} [NeZero n]
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x ↦ designDist x pts) := by
  simp_rw [designDist_def]
  exact Continuous.finset_inf'_apply Finset.univ_nonempty fun j _ ↦
    continuous_id.dist (continuous_const (y := pts j))

/-- For `n ≥ 1`, `designDist x pts` agrees with `Metric.infDist x (Set.range pts)`. -/
theorem designDist_eq_infDist {d n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin d))
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) :
    designDist x pts = Metric.infDist x (Set.range pts) := by
  refine le_antisymm ?_ ?_
  · exact (Metric.le_infDist (Set.range_nonempty pts)).mpr fun _ ⟨j, hj⟩ ↦
      hj ▸ designDist_le x pts j
  · rw [designDist_def, Finset.le_inf'_iff]
    intro j _
    exact Metric.infDist_le_dist_of_mem (Set.mem_range_self j)

/-- Covering radius `CR(X_n) = Metric.fillDistance (Set.range pts) X` of `X` with respect to
`pts`. -/
noncomputable abbrev coveringRadius {d n : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Metric.fillDistance (Set.range pts) X

/-- For `n ≥ 1`, `coveringRadius X pts` equals `sSup ((fun x ↦ designDist x pts) '' X)`. -/
theorem coveringRadius_eq_sSup_designDist {d n : ℕ} [NeZero n]
    (X : Set (EuclideanSpace ℝ (Fin d))) (pts : Fin n → EuclideanSpace ℝ (Fin d)) :
    coveringRadius X pts = sSup ((fun x ↦ designDist x pts) '' X) := by
  rw [coveringRadius, Metric.fillDistance_def]
  congr 1; ext _
  simp_rw [designDist_eq_infDist]

/-! ### Conditional Lebesgue uniform measures, coordinate product law, and coverage CDF -/

/-- Continuous Lebesgue uniform probability distribution `volume[|X]` concentrated on `X ⊆ ℝ^d`. -/
noncomputable def lebesgueUniformOn {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume[|X]

theorem lebesgueUniformOn_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) :
    lebesgueUniformOn X = volume[|X] := by rfl

instance instIsZeroOrProbabilityMeasureLebesgueUniformOn {d : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d))) :
    IsZeroOrProbabilityMeasure (lebesgueUniformOn X) := by
  rw [lebesgueUniformOn_def]
  infer_instance

theorem isProbabilityMeasure_lebesgueUniformOn {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : volume X ≠ 0) (htop : volume X ≠ ∞) :
    IsProbabilityMeasure (lebesgueUniformOn X) :=
  cond_isProbabilityMeasure_of_finite h0 htop

theorem lebesgueUniformOn_real_apply {d : ℕ} {X B : Set (EuclideanSpace ℝ (Fin d))}
    (hX : MeasurableSet X) :
    (lebesgueUniformOn X).real B = volume.real (X ∩ B) / volume.real X := by
  rw [lebesgueUniformOn_def, Measure.real, Measure.real, Measure.real,
    ProbabilityTheory.cond_apply hX volume B, ENNReal.toReal_mul, ENNReal.toReal_inv,
    inv_mul_eq_div]

theorem lebesgueUniformOn_real_of_subset {d : ℕ} {X B : Set (EuclideanSpace ℝ (Fin d))}
    (hX : MeasurableSet X) (hsub : B ⊆ X) :
    (lebesgueUniformOn X).real B = volume.real B / volume.real X := by
  rw [lebesgueUniformOn_real_apply hX, inter_eq_self_of_subset_right hsub]

/-- `lebesgueUniformOn (EuclideanSpace.unitCube d)` agrees with
`EuclideanSpace.unitCubeMeasure d`. -/
theorem lebesgueUniformOn_unitCube (d : ℕ) :
    lebesgueUniformOn (EuclideanSpace.unitCube d) = EuclideanSpace.unitCubeMeasure d := by
  ext s hs
  rw [lebesgueUniformOn_def,
    ProbabilityTheory.cond_apply (EuclideanSpace.measurableSet_unitCube d) volume s,
    EuclideanSpace.volume_unitCube, inv_one, one_mul, EuclideanSpace.unitCubeMeasure_def,
    Measure.restrict_apply hs, Set.inter_comm]

/-- One-dimensional uniform probability measure on `[1/2 - δ/2, 1/2 + δ/2]`, specializing
`TauCeti.Probability.uniformMeasure`. -/
noncomputable abbrev coordUniformMeasure (δ : ℝ) : Measure ℝ :=
  TauCeti.Probability.uniformMeasure (1 / 2 - δ / 2) (1 / 2 + δ / 2)

/-- Uniform probability measure on `C_δ = [1/2 - δ/2, 1/2 + δ/2]^d`. -/
noncomputable def deltaCubeMeasure (d : ℕ) (δ : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  lebesgueUniformOn (deltaCube d δ)

theorem deltaCubeMeasure_def (d : ℕ) (δ : ℝ) :
    deltaCubeMeasure d δ = lebesgueUniformOn (deltaCube d δ) := by rfl

instance instIsZeroOrProbabilityMeasureDeltaCubeMeasure (d : ℕ) (δ : ℝ) :
    IsZeroOrProbabilityMeasure (deltaCubeMeasure d δ) := by
  rw [deltaCubeMeasure_def]
  infer_instance

@[simp]
theorem deltaCubeMeasure_one (d : ℕ) :
    deltaCubeMeasure d 1 = EuclideanSpace.unitCubeMeasure d := by
  rw [deltaCubeMeasure_def, deltaCube_one, lebesgueUniformOn_unitCube]

theorem isProbabilityMeasure_deltaCubeMeasure (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    IsProbabilityMeasure (deltaCubeMeasure d δ) := by
  rw [deltaCubeMeasure_def]
  refine isProbabilityMeasure_lebesgueUniformOn ?_ ?_
  · rw [volume_deltaCube d hδ.le]
    exact (ENNReal.ofReal_pos.mpr (pow_pos hδ d)).ne'
  · rw [volume_deltaCube d hδ.le]
    exact ENNReal.ofReal_ne_top

/-- Coordinate projection `WithLp.ofLp` pushes `deltaCubeMeasure d δ` (`δ > 0`) forward to the
`d`-fold product of `coordUniformMeasure δ`. -/
theorem measurePreserving_ofLp_deltaCubeMeasure (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) (deltaCubeMeasure d δ)
      (Measure.pi fun _ : Fin d ↦ coordUniformMeasure δ) := by
  have hprob : IsProbabilityMeasure (coordUniformMeasure δ) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hmeas_ofLp : Measurable (@WithLp.ofLp 2 (Fin d → ℝ)) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  refine ⟨hmeas_ofLp, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas_ofLp (MeasurableSet.univ_pi hs),
    deltaCubeMeasure_def, lebesgueUniformOn_def,
    ProbabilityTheory.cond_apply (measurableSet_deltaCube d δ) volume]
  have hpre : deltaCube d δ ∩ (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.pi univ s =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
        Set.pi univ (fun i : Fin d ↦ Icc (1 / 2 - δ / 2) (1 / 2 + δ / 2) ∩ s i) := by
    ext x
    simp only [mem_inter_iff, mem_deltaCube, mem_preimage, mem_pi, mem_univ, forall_true_left]
    exact forall_and.symm
  rw [hpre]
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (ι := Fin d)
  have hms : MeasurableSet (Set.pi univ fun i : Fin d ↦
      Icc (1 / 2 - δ / 2) (1 / 2 + δ / 2) ∩ s i) :=
    MeasurableSet.univ_pi fun i ↦ measurableSet_Icc.inter (hs i)
  rw [hmp.measure_preimage hms.nullMeasurableSet, volume_pi_pi, volume_deltaCube d hδ.le]
  have hpow : (ENNReal.ofReal (δ ^ d))⁻¹ = ∏ _i : Fin d, (ENNReal.ofReal δ)⁻¹ := by
    rw [Finset.prod_const, Finset.card_fin, ENNReal.ofReal_pow hδ.le, ENNReal.inv_pow]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [show coordUniformMeasure δ = volume[|Icc (1 / 2 - δ / 2) (1 / 2 + δ / 2)] from
      ProbabilityTheory.uniformMeasure_eq_cond_Icc (1 / 2 - δ / 2) (1 / 2 + δ / 2),
    ProbabilityTheory.cond_apply measurableSet_Icc volume (s i), Real.volume_Icc]
  congr 2; ring

/-- Under `deltaCubeMeasure d δ` (`δ > 0`), the coordinates `x ↦ x i` (`i : Fin d`) are mutually
independent. -/
theorem iIndepFun_coords_deltaCubeMeasure (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    iIndepFun (fun i (x : EuclideanSpace ℝ (Fin d)) ↦ x i) (deltaCubeMeasure d δ) := by
  have hprob : IsProbabilityMeasure (coordUniformMeasure δ) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hpi : iIndepFun (fun i (y : Fin d → ℝ) ↦ y i)
      (Measure.pi fun _ : Fin d ↦ coordUniformMeasure δ) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hmp := measurePreserving_ofLp_deltaCubeMeasure d hδ
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hpi ⊢
  intro S sets hsets
  have hinter : (⋂ i ∈ S, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' sets i) =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' (⋂ i ∈ S, (fun y : Fin d → ℝ ↦ y i) ⁻¹' sets i) := by
    ext x; simp
  have hms_inter : MeasurableSet (⋂ i ∈ S, (fun y : Fin d → ℝ ↦ y i) ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ measurable_pi_apply i (hsets i hi)
  rw [hinter, hmp.measure_preimage hms_inter.nullMeasurableSet, hpi S hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  symm
  exact hmp.measure_preimage ((measurable_pi_apply i (hsets i hi)).nullMeasurableSet)

/-- Each coordinate `x ↦ x i` under `deltaCubeMeasure d δ` (`δ > 0`) has law
`coordUniformMeasure δ`. -/
theorem hasLaw_coord_deltaCubeMeasure (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (i : Fin d) :
    HasLaw (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) (coordUniformMeasure δ)
      (deltaCubeMeasure d δ) := by
  have hprob : IsProbabilityMeasure (coordUniformMeasure δ) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hmp := measurePreserving_ofLp_deltaCubeMeasure d hδ
  have hproj : MeasurePreserving (Function.eval i)
      (Measure.pi fun _ : Fin d ↦ coordUniformMeasure δ) (coordUniformMeasure δ) :=
    measurePreserving_eval (fun _ : Fin d ↦ coordUniformMeasure δ) i
  exact ⟨((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).aemeasurable,
    (hproj.comp hmp).map_eq⟩

/-- Expected covered proportion / distance CDF `F_d(r, X_n) = Pr(ρ(U, X_n) ≤ r)` for target law
`P_target` and `n` independent sample points drawn from `P_sample`. -/
noncomputable def expectedCoverage {d : ℕ}
    (P_target P_sample : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) [NeZero n] (r : ℝ) : ℝ :=
  (P_target.prod (Measure.pi fun _ : Fin n ↦ P_sample)).real {p | designDist p.1 p.2 ≤ r}

theorem expectedCoverage_def {d : ℕ}
    (P_target P_sample : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) [NeZero n] (r : ℝ) :
    expectedCoverage P_target P_sample n r =
      (P_target.prod (Measure.pi fun _ : Fin n ↦ P_sample)).real
        {p | designDist p.1 p.2 ≤ r} := by rfl

/-- Single-ball `δ`-cube intersection probability `P_{U, δ, r} = P_{X ~ Unif(C_δ)}(‖U - X‖ ≤ r)`. -/
noncomputable def ballCubeProb (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  (deltaCubeMeasure d δ).real (closedBall U r)

theorem ballCubeProb_def (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ballCubeProb d δ U r = (deltaCubeMeasure d δ).real (closedBall U r) := by rfl

theorem ballCubeProb_nonneg (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    0 ≤ ballCubeProb d δ U r :=
  measureReal_nonneg

theorem ballCubeProb_le_one (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ballCubeProb d δ U r ≤ 1 := by
  rw [ballCubeProb_def]
  exact measureReal_le_one

theorem ballCubeProb_of_neg (d : ℕ) (δ : ℝ) (U : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : r < 0) :
    ballCubeProb d δ U r = 0 := by
  rw [ballCubeProb_def, closedBall_eq_empty.mpr hr, measureReal_empty]

end Papers.arxiv_2208_11542
