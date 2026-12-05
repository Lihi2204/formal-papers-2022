module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tirthankar Bhattacharyya, Sushil Singla,
   "Sequences of operator algebras converging to odd spheres in the quantum Gromov-Hausdorff
   distance", arXiv:2211.04321, https://arxiv.org/abs/2211.04321. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density

/-!
# Weighted Bergman Probability Measures, Monomial Norms, and Orthogonality

This module constructs the normalized weighted Bergman probability measures $dV_\alpha$ on the
open unit ball $B^{2d} \subset \mathbb{C}^d$ (`EuclideanSpace ℂ (Fin d)`) for $d \ge 1$ and real
weight parameter $\alpha > d - 1$ (specializing to integer weights $\alpha = n \ge d$ and real
weights $\alpha \ge d$), computes the exact $L^2(dV_\alpha)$ norms and mutual orthogonality of
holomorphic coordinate monomials $z^k = \prod_{i=1}^d z_i^{k_i}$, and bridges Bochner integrals
and $L^2$ membership between $dV_\alpha$ and Lebesgue `volume` on compact subballs.

## Main declarations

* `Papers.«arxiv-2211.04321».unitBall`, `Papers.«arxiv-2211.04321».closedUnitBall`,
  `Papers.«arxiv-2211.04321».unitSphere`: $B^{2d}$, $\overline{B}^{2d}$, and $S^{2d-1}$ in
  `EuclideanSpace ℂ (Fin d)`.
* `Papers.«arxiv-2211.04321».bergmanConst`, `Papers.«arxiv-2211.04321».bergmanRealWeight`,
  `Papers.«arxiv-2211.04321».weightedBergmanMeasure`,
  `Papers.«arxiv-2211.04321».isProbabilityMeasure_weightedBergmanMeasure`: the normalized
  weighted Bergman probability measure
  $dV_\alpha = c_\alpha (1 - \lVert z \rVert^2)^{\alpha - d}\,dV$.
* `Papers.«arxiv-2211.04321».monomial`, `Papers.«arxiv-2211.04321».monomialNormSq`,
  `Papers.«arxiv-2211.04321».monomialNorm`,
  `Papers.«arxiv-2211.04321».integral_norm_monomial_sq_weightedBergmanMeasure`,
  `Papers.«arxiv-2211.04321».integral_conj_monomial_mul_monomial_eq_zero`: coordinate monomials,
  their exact $L^2(dV_\alpha)$ norms, and pairwise orthogonality.

## Source correspondence

Formalizes `arXiv:2211.04321v2` (`main.tex`):
* `\label{section2}` (`main.tex:113`): $B^{2d}$, $\overline{B}^{2d}$, $S^{2d-1}$, $c_n$, $dV_n$,
  probability normalization, and monomial norm constants.
* `\label{remarks}` (`main.tex:178`, Remark 4.3): continuous-weight family $dV_\alpha$ for
  $\alpha \in [d, \infty)$.

## Formalization notes

In `main.tex:178` (Remark 4.3), the displayed density prints $(1 - |z|)^{n - \alpha}\,dV$ in
place of $(1 - |z|^2)^{\alpha - d}\,dV$; using $(1 - \lVert z \rVert^2)^{\alpha - d}$ matches
Section 2 at integer $\alpha = n \ge d$ and preserves probability normalization for all
$\alpha > d - 1$ (disproofs of the literal formula are recorded in `Convergence.lean` and
`Papers/arxiv-2211.04321/README.md` under `## Formalization Notes`).

All declarations in this module depend only on standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04321

open Complex Filter Finset MeasureTheory Metric Set
open scoped BigOperators ENNReal InnerProductSpace Nat Topology

/-! ### Domains in $\mathbb{C}^d$ -/

/-- The open unit ball $B^{2d} = \{z \in \mathbb{C}^d : \lVert z \rVert < 1\}$ in
`EuclideanSpace ℂ (Fin d)`. -/
def unitBall (d : ℕ) : Set (EuclideanSpace ℂ (Fin d)) :=
  Metric.ball 0 1

theorem unitBall_def (d : ℕ) :
    unitBall d = Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 := by
  rfl

@[simp, grind =]
theorem mem_unitBall_iff {d : ℕ} {z : EuclideanSpace ℂ (Fin d)} :
    z ∈ unitBall d ↔ ‖z‖ < 1 := by
  simp [unitBall_def]

theorem isOpen_unitBall (d : ℕ) : IsOpen (unitBall d) := by
  rw [unitBall_def]
  exact Metric.isOpen_ball

theorem measurableSet_unitBall (d : ℕ) : MeasurableSet (unitBall d) :=
  (isOpen_unitBall d).measurableSet

theorem zero_mem_unitBall (d : ℕ) : (0 : EuclideanSpace ℂ (Fin d)) ∈ unitBall d := by
  simp [mem_unitBall_iff]

/-- The closed unit ball $\overline{B}^{2d} = \{z \in \mathbb{C}^d : \lVert z \rVert \le 1\}$ in
`EuclideanSpace ℂ (Fin d)`. -/
def closedUnitBall (d : ℕ) : Set (EuclideanSpace ℂ (Fin d)) :=
  Metric.closedBall 0 1

theorem closedUnitBall_def (d : ℕ) :
    closedUnitBall d = Metric.closedBall (0 : EuclideanSpace ℂ (Fin d)) 1 := by
  rfl

@[simp, grind =]
theorem mem_closedUnitBall_iff {d : ℕ} {z : EuclideanSpace ℂ (Fin d)} :
    z ∈ closedUnitBall d ↔ ‖z‖ ≤ 1 := by
  simp [closedUnitBall_def]

theorem isCompact_closedUnitBall (d : ℕ) : IsCompact (closedUnitBall d) := by
  rw [closedUnitBall_def]
  exact isCompact_closedBall 0 1

theorem isClosed_closedUnitBall (d : ℕ) : IsClosed (closedUnitBall d) :=
  (isCompact_closedUnitBall d).isClosed

theorem measurableSet_closedUnitBall (d : ℕ) : MeasurableSet (closedUnitBall d) :=
  (isClosed_closedUnitBall d).measurableSet

theorem unitBall_subset_closedUnitBall (d : ℕ) : unitBall d ⊆ closedUnitBall d := by
  rw [unitBall_def, closedUnitBall_def]
  exact Metric.ball_subset_closedBall

/-- The odd-dimensional unit sphere $S^{2d-1} = \{z \in \mathbb{C}^d : \lVert z \rVert = 1\}$ in
`EuclideanSpace ℂ (Fin d)`. -/
def unitSphere (d : ℕ) : Set (EuclideanSpace ℂ (Fin d)) :=
  Metric.sphere 0 1

theorem unitSphere_def (d : ℕ) :
    unitSphere d = Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 := by
  rfl

@[simp, grind =]
theorem mem_unitSphere_iff {d : ℕ} {z : EuclideanSpace ℂ (Fin d)} :
    z ∈ unitSphere d ↔ ‖z‖ = 1 := by
  simp [unitSphere_def]

theorem isCompact_unitSphere (d : ℕ) : IsCompact (unitSphere d) := by
  rw [unitSphere_def]
  exact isCompact_sphere 0 1

theorem isClosed_unitSphere (d : ℕ) : IsClosed (unitSphere d) :=
  (isCompact_unitSphere d).isClosed

theorem measurableSet_unitSphere (d : ℕ) : MeasurableSet (unitSphere d) :=
  (isClosed_unitSphere d).measurableSet

theorem unitSphere_subset_closedUnitBall (d : ℕ) : unitSphere d ⊆ closedUnitBall d := by
  rw [unitSphere_def, closedUnitBall_def]
  exact Metric.sphere_subset_closedBall

/-! ### Normalization Constant and Weighted Bergman Density -/

/-- The Bergman probability normalization constant
$c_\alpha = \frac{\Gamma(\alpha + 1)}{\Gamma(\alpha - d + 1)\,\pi^d}$. -/
def bergmanConst (d : ℕ) (α : ℝ) : ℝ :=
  Real.Gamma (α + 1) / (Real.Gamma (α - (d : ℝ) + 1) * Real.pi ^ d)

theorem bergmanConst_def (d : ℕ) (α : ℝ) :
    bergmanConst d α = Real.Gamma (α + 1) / (Real.Gamma (α - (d : ℝ) + 1) * Real.pi ^ d) := by
  rfl

/-- Positivity of `bergmanConst d α` for all $\alpha > d - 1$. -/
theorem bergmanConst_pos_of_sub_one_lt {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α) :
    0 < bergmanConst d α := by
  rw [bergmanConst_def]
  have h1 : 0 < α + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have h2 : 0 < α - (d : ℝ) + 1 := by linarith
  exact div_pos (Real.Gamma_pos_of_pos h1)
    (mul_pos (Real.Gamma_pos_of_pos h2) (pow_pos Real.pi_pos d))

/-- Positivity of `bergmanConst d α` for $\alpha \ge d$. -/
theorem bergmanConst_pos {d : ℕ} {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    0 < bergmanConst d α :=
  bergmanConst_pos_of_sub_one_lt (by linarith)

theorem bergmanConst_nonneg_of_sub_one_lt {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α) :
    0 ≤ bergmanConst d α :=
  (bergmanConst_pos_of_sub_one_lt hdα).le

theorem bergmanConst_nonneg {d : ℕ} {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    0 ≤ bergmanConst d α :=
  (bergmanConst_pos hdα).le

theorem bergmanConst_ne_zero_of_sub_one_lt {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α) :
    bergmanConst d α ≠ 0 :=
  (bergmanConst_pos_of_sub_one_lt hdα).ne'

/-- At integer parameter $\alpha = n \ge d$, `bergmanConst d n` equals
$\frac{n!}{(n - d)!\,\pi^d}$. -/
theorem bergmanConst_nat {d n : ℕ} (hdn : d ≤ n) :
    bergmanConst d (n : ℝ) = (n ! : ℝ) / (((n - d)! : ℝ) * Real.pi ^ d) := by
  rw [bergmanConst_def]
  have hsub : (n : ℝ) - (d : ℝ) + 1 = ((n - d : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hdn]
  rw [Real.Gamma_nat_eq_factorial, hsub, Real.Gamma_nat_eq_factorial]

/-- At the unweighted Bergman parameter $\alpha = d$, `bergmanConst d d` equals
$d! / \pi^d$. -/
@[simp]
theorem bergmanConst_self (d : ℕ) :
    bergmanConst d (d : ℝ) = (d ! : ℝ) / Real.pi ^ d := by
  rw [bergmanConst_nat le_rfl, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul]

/-- The real-valued Bergman weight function $c_\alpha (1 - \lVert z \rVert^2)^{\alpha - d}$
on `EuclideanSpace ℂ (Fin d)`. -/
def bergmanRealWeight (d : ℕ) (α : ℝ) (z : EuclideanSpace ℂ (Fin d)) : ℝ :=
  bergmanConst d α * (1 - ‖z‖ ^ 2) ^ (α - (d : ℝ))

theorem bergmanRealWeight_def (d : ℕ) (α : ℝ) :
    bergmanRealWeight d α = fun z ↦ bergmanConst d α * (1 - ‖z‖ ^ 2) ^ (α - (d : ℝ)) := by
  rfl

@[simp, grind =]
theorem bergmanRealWeight_apply (d : ℕ) (α : ℝ) (z : EuclideanSpace ℂ (Fin d)) :
    bergmanRealWeight d α z = bergmanConst d α * (1 - ‖z‖ ^ 2) ^ (α - (d : ℝ)) := by
  rfl

/-- The `ℝ≥0∞`-valued density $\mathrm{ofReal}(c_\alpha (1 - \lVert z \rVert^2)^{\alpha - d})$
defining `weightedBergmanMeasure d α`. -/
def bergmanDensity (d : ℕ) (α : ℝ) (z : EuclideanSpace ℂ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (bergmanConst d α * (1 - ‖z‖ ^ 2) ^ (α - (d : ℝ)))

theorem bergmanDensity_def (d : ℕ) (α : ℝ) :
    bergmanDensity d α =
      fun z ↦ ENNReal.ofReal (bergmanConst d α * (1 - ‖z‖ ^ 2) ^ (α - (d : ℝ))) := by
  rfl

@[simp, grind =]
theorem bergmanDensity_apply (d : ℕ) (α : ℝ) (z : EuclideanSpace ℂ (Fin d)) :
    bergmanDensity d α z = ENNReal.ofReal (bergmanConst d α * (1 - ‖z‖ ^ 2) ^ (α - (d : ℝ))) := by
  rfl

theorem bergmanDensity_eq_ofReal_bergmanRealWeight (d : ℕ) (α : ℝ)
    (z : EuclideanSpace ℂ (Fin d)) :
    bergmanDensity d α z = ENNReal.ofReal (bergmanRealWeight d α z) := by
  rw [bergmanDensity_apply, bergmanRealWeight_apply]

theorem measurable_bergmanRealWeight (d : ℕ) (α : ℝ) :
    Measurable (bergmanRealWeight d α) := by
  rw [bergmanRealWeight_def]
  fun_prop

theorem measurable_bergmanDensity (d : ℕ) (α : ℝ) :
    Measurable (bergmanDensity d α) := by
  rw [bergmanDensity_def]
  fun_prop

theorem bergmanRealWeight_pos_of_mem_unitBall {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α)
    {z : EuclideanSpace ℂ (Fin d)} (hz : z ∈ unitBall d) :
    0 < bergmanRealWeight d α z := by
  rw [bergmanRealWeight_apply]
  rw [mem_unitBall_iff] at hz
  have h1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  exact mul_pos (bergmanConst_pos_of_sub_one_lt hdα) (Real.rpow_pos_of_pos h1 _)

theorem bergmanRealWeight_nonneg_of_mem_unitBall {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α)
    {z : EuclideanSpace ℂ (Fin d)} (hz : z ∈ unitBall d) :
    0 ≤ bergmanRealWeight d α z :=
  (bergmanRealWeight_pos_of_mem_unitBall hdα hz).le

theorem toReal_bergmanDensity_of_mem_unitBall {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α)
    {z : EuclideanSpace ℂ (Fin d)} (hz : z ∈ unitBall d) :
    (bergmanDensity d α z).toReal = bergmanRealWeight d α z := by
  rw [bergmanDensity_eq_ofReal_bergmanRealWeight,
    ENNReal.toReal_ofReal (bergmanRealWeight_nonneg_of_mem_unitBall hdα hz)]

/-- The weighted Bergman measure $dV_\alpha = c_\alpha (1 - \lVert z \rVert^2)^{\alpha - d}\,dV$
supported on `unitBall d`. -/
def weightedBergmanMeasure (d : ℕ) (α : ℝ) : Measure (EuclideanSpace ℂ (Fin d)) :=
  (volume.restrict (unitBall d)).withDensity (bergmanDensity d α)

theorem weightedBergmanMeasure_def (d : ℕ) (α : ℝ) :
    weightedBergmanMeasure d α =
      (volume.restrict (unitBall d)).withDensity (bergmanDensity d α) := by
  rfl

@[simp]
theorem weightedBergmanMeasure_restrict_unitBall (d : ℕ) (α : ℝ) :
    (weightedBergmanMeasure d α).restrict (unitBall d) = weightedBergmanMeasure d α := by
  rw [weightedBergmanMeasure_def, restrict_withDensity (measurableSet_unitBall d),
    Measure.restrict_restrict_of_subset Set.Subset.rfl]

@[simp]
theorem weightedBergmanMeasure_compl_unitBall (d : ℕ) (α : ℝ) :
    weightedBergmanMeasure d α (unitBall d)ᶜ = 0 := by
  rw [weightedBergmanMeasure_def, withDensity_apply _ (measurableSet_unitBall d).compl,
    Measure.restrict_restrict (measurableSet_unitBall d).compl, compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

theorem weightedBergmanMeasure_apply (d : ℕ) (α : ℝ) {s : Set (EuclideanSpace ℂ (Fin d))}
    (hs : MeasurableSet s) :
    weightedBergmanMeasure d α s =
      ∫⁻ z in s ∩ unitBall d, bergmanDensity d α z ∂volume := by
  rw [weightedBergmanMeasure_def, withDensity_apply _ hs, Measure.restrict_restrict hs]

/-! ### Integration and $L^2$ Bridges for `weightedBergmanMeasure` -/

/-- Nonnegativity a.e. of `bergmanRealWeight d α` on `unitBall d` for $\alpha > d - 1$. -/
private lemma ae_nonneg_bergmanRealWeight {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α) :
    0 ≤ᵐ[volume.restrict (unitBall d)] bergmanRealWeight d α :=
  ae_restrict_of_forall_mem (measurableSet_unitBall d) fun _ hz ↦
    bergmanRealWeight_nonneg_of_mem_unitBall hdα hz

/-- Integrability wrt `weightedBergmanMeasure d α` reduces to integrability of the
`bergmanRealWeight`-weighted function on `unitBall d` wrt `volume`. -/
theorem integrable_weightedBergmanMeasure_iff_of_sub_one_lt {d : ℕ} {α : ℝ}
    (hdα : (d : ℝ) - 1 < α) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℂ (Fin d) → F} :
    Integrable g (weightedBergmanMeasure d α) ↔
      IntegrableOn (fun z ↦ bergmanRealWeight d α z • g z) (unitBall d) volume := by
  rw [weightedBergmanMeasure_def]
  have heq : bergmanDensity d α = fun z ↦ ENNReal.ofReal (bergmanRealWeight d α z) := by
    ext z; exact bergmanDensity_eq_ofReal_bergmanRealWeight d α z
  rw [heq, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_bergmanRealWeight d α).aemeasurable (ae_nonneg_bergmanRealWeight hdα)]
  rfl

theorem integrable_weightedBergmanMeasure_iff {d : ℕ} {α : ℝ} (hdα : (d : ℝ) ≤ α)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℂ (Fin d) → F} :
    Integrable g (weightedBergmanMeasure d α) ↔
      IntegrableOn (fun z ↦ bergmanRealWeight d α z • g z) (unitBall d) volume :=
  integrable_weightedBergmanMeasure_iff_of_sub_one_lt (by linarith)

/-- Bochner integration against `weightedBergmanMeasure d α` equals Lebesgue integration on
`unitBall d` against `bergmanRealWeight d α`. -/
theorem integral_weightedBergmanMeasure_of_sub_one_lt {d : ℕ} {α : ℝ}
    (hdα : (d : ℝ) - 1 < α) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : EuclideanSpace ℂ (Fin d) → F) :
    ∫ z, g z ∂weightedBergmanMeasure d α =
      ∫ z in unitBall d, bergmanRealWeight d α z • g z ∂volume := by
  rw [weightedBergmanMeasure_def]
  have heq : bergmanDensity d α = fun z ↦ ENNReal.ofReal (bergmanRealWeight d α z) := by
    ext z; exact bergmanDensity_eq_ofReal_bergmanRealWeight d α z
  rw [heq, TauCeti.Probability.integral_withDensity_ofReal
    (measurable_bergmanRealWeight d α).aemeasurable (ae_nonneg_bergmanRealWeight hdα)]

theorem integral_weightedBergmanMeasure {d : ℕ} {α : ℝ} (hdα : (d : ℝ) ≤ α)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : EuclideanSpace ℂ (Fin d) → F) :
    ∫ z, g z ∂weightedBergmanMeasure d α =
      ∫ z in unitBall d, bergmanRealWeight d α z • g z ∂volume :=
  integral_weightedBergmanMeasure_of_sub_one_lt (by linarith) g

/-- For $\alpha \ge d$, `bergmanRealWeight d α z ≤ bergmanConst d α` on `unitBall d`. -/
theorem bergmanRealWeight_le_bergmanConst {d : ℕ} {α : ℝ} (hdα : (d : ℝ) ≤ α)
    {z : EuclideanSpace ℂ (Fin d)} (hz : z ∈ unitBall d) :
    bergmanRealWeight d α z ≤ bergmanConst d α := by
  rw [bergmanRealWeight_apply]
  rw [mem_unitBall_iff] at hz
  have h0 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1 : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z‖]
  have hrpow : (1 - ‖z‖ ^ 2) ^ (α - (d : ℝ)) ≤ 1 :=
    Real.rpow_le_one h0 h1 (sub_nonneg.mpr hdα)
  calc
    bergmanConst d α * (1 - ‖z‖ ^ 2) ^ (α - (d : ℝ))
        ≤ bergmanConst d α * 1 := mul_le_mul_of_nonneg_left hrpow (bergmanConst_nonneg hdα)
    _ = bergmanConst d α := mul_one _

/-- Any function in $L^2(\mathrm{unitBall}\,d, \mathrm{volume})$ also belongs to
$L^2(\mathrm{weightedBergmanMeasure}\,d\,\alpha)$ whenever $\alpha \ge d$. -/
theorem memLp_weightedBergmanMeasure_of_memLp_volume {d : ℕ} {α : ℝ} (hdα : (d : ℝ) ≤ α)
    {F : Type*} [NormedAddCommGroup F] {f : EuclideanSpace ℂ (Fin d) → F}
    (hf : MemLp f 2 (volume.restrict (unitBall d))) :
    MemLp f 2 (weightedBergmanMeasure d α) := by
  have hmeas : AEStronglyMeasurable f (weightedBergmanMeasure d α) := by
    rw [weightedBergmanMeasure_def]
    exact hf.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [memLp_two_iff_integrable_sq_norm hmeas,
    integrable_weightedBergmanMeasure_iff hdα]
  have hf_sq : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (unitBall d) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  refine (hf_sq.const_mul (bergmanConst d α)).mono' ?_ ?_
  · exact ((measurable_bergmanRealWeight d α).aestronglyMeasurable.restrict.smul
      hf_sq.aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem (measurableSet_unitBall d)] with z hz
    simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (bergmanRealWeight_nonneg_of_mem_unitBall (by linarith) hz),
      abs_of_nonneg (sq_nonneg ‖f z‖)]
    exact mul_le_mul_of_nonneg_right (bergmanRealWeight_le_bergmanConst hdα hz) (sq_nonneg _)

/-- Positive lower bound on `bergmanRealWeight d α` on any compact subball `closedBall 0 r`
with $0 \le r < 1$ and $\alpha > d - 1$. -/
theorem bergmanRealWeight_ge_on_closedBall {d : ℕ} {α r : ℝ} (hdα : (d : ℝ) - 1 < α)
    (hr0 : 0 ≤ r) (hr1 : r < 1) {z : EuclideanSpace ℂ (Fin d)}
    (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin d)) r) :
    bergmanConst d α * min 1 ((1 - r ^ 2) ^ (α - (d : ℝ))) ≤ bergmanRealWeight d α z := by
  rw [mem_closedBall_zero_iff] at hz
  rw [bergmanRealWeight_apply]
  apply mul_le_mul_of_nonneg_left _ (bergmanConst_nonneg_of_sub_one_lt hdα)
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hsub : 1 - r ^ 2 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rcases le_or_gt (d : ℝ) α with hle | hlt
  · exact (min_le_right _ _).trans (Real.rpow_le_rpow h1r.le hsub (sub_nonneg.mpr hle))
  · have hle1 : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z‖]
    have hge1 : 1 ≤ (1 - ‖z‖ ^ 2) ^ (α - (d : ℝ)) := by
      have := Real.rpow_le_rpow_of_exponent_ge h1z hle1 (sub_nonpos.mpr hlt.le)
      simpa using this
    exact (min_le_left _ _).trans hge1

/-- Any function in $L^2(\mathrm{weightedBergmanMeasure}\,d\,\alpha)$ ($\alpha > d - 1$) belongs
to $L^2(\mathrm{closedBall}\,0\,r, \mathrm{volume})$ on every compact subball of radius
$r < 1$. -/
theorem memLp_volume_of_memLp_weightedBergmanMeasure_closedBall {d : ℕ} {α r : ℝ}
    (hdα : (d : ℝ) - 1 < α) (hr1 : r < 1)
    {F : Type*} [NormedAddCommGroup F] {f : EuclideanSpace ℂ (Fin d) → F}
    (hf : MemLp f 2 (weightedBergmanMeasure d α)) :
    MemLp f 2 (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℂ (Fin d)) r)) := by
  rcases lt_or_ge r 0 with hrneg | hr0
  · rw [Metric.closedBall_eq_empty.mpr hrneg, Measure.restrict_empty]
    simp
  have hsub : Metric.closedBall (0 : EuclideanSpace ℂ (Fin d)) r ⊆ unitBall d := by
    intro z hz
    rw [mem_unitBall_iff]
    exact (mem_closedBall_zero_iff.mp hz).trans_lt hr1
  have hpos_dens : ∀ᵐ z ∂volume.restrict (unitBall d), 0 < bergmanRealWeight d α z :=
    ae_restrict_of_forall_mem (measurableSet_unitBall d) fun _ hz ↦
      bergmanRealWeight_pos_of_mem_unitBall hdα hz
  have hac_ball : volume.restrict (unitBall d) ≪ weightedBergmanMeasure d α := by
    rw [weightedBergmanMeasure_def]
    have heq : bergmanDensity d α = fun z ↦ ENNReal.ofReal (bergmanRealWeight d α z) := by
      ext z; exact bergmanDensity_eq_ofReal_bergmanRealWeight d α z
    rw [heq]
    exact MeasureTheory.absolutelyContinuous_withDensity_ofReal
      (measurable_bergmanRealWeight d α).aemeasurable hpos_dens
  have hac : volume.restrict (Metric.closedBall 0 r) ≪ weightedBergmanMeasure d α :=
    (Measure.restrict_mono_set volume hsub).absolutelyContinuous.trans hac_ball
  have hmeas : AEStronglyMeasurable f (volume.restrict (Metric.closedBall 0 r)) :=
    hf.aestronglyMeasurable.mono_ac hac
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hint_w : IntegrableOn (fun z ↦ bergmanRealWeight d α z * ‖f z‖ ^ 2) (unitBall d) volume := by
    have h1 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
    rwa [integrable_weightedBergmanMeasure_iff_of_sub_one_lt hdα] at h1
  have hint_sub :
      IntegrableOn (fun z ↦ bergmanRealWeight d α z * ‖f z‖ ^ 2) (Metric.closedBall 0 r) volume :=
    hint_w.mono_set hsub
  set c : ℝ := bergmanConst d α * min 1 ((1 - r ^ 2) ^ (α - (d : ℝ)))
  have hc_pos : 0 < c := by
    refine mul_pos (bergmanConst_pos_of_sub_one_lt hdα) (lt_min zero_lt_one ?_)
    exact Real.rpow_pos_of_pos (by nlinarith) _
  refine (hint_sub.const_mul c⁻¹).mono' (hmeas.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
  have hge := bergmanRealWeight_ge_on_closedBall hdα hr0 hr1 hz
  rw [Real.norm_of_nonneg (sq_nonneg ‖f z‖)]
  calc
    ‖f z‖ ^ 2 = c⁻¹ * (c * ‖f z‖ ^ 2) := by rw [inv_mul_cancel_left₀ hc_pos.ne']
    _ ≤ c⁻¹ * (bergmanRealWeight d α z * ‖f z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hge (sq_nonneg _))
        (inv_nonneg.mpr hc_pos.le)

/-! ### Coordinate Monomials and Monomial Norm Constants -/

/-- Holomorphic coordinate monomial $z^k = \prod_{i=1}^d z_i^{k_i}$ on
`EuclideanSpace ℂ (Fin d)`. -/
def monomial (d : ℕ) (k : Fin d → ℕ) (z : EuclideanSpace ℂ (Fin d)) : ℂ :=
  ∏ i : Fin d, z i ^ k i

theorem monomial_def (d : ℕ) (k : Fin d → ℕ) :
    monomial d k = fun z : EuclideanSpace ℂ (Fin d) ↦ ∏ i : Fin d, z i ^ k i := by
  rfl

@[simp, grind =]
theorem monomial_apply (d : ℕ) (k : Fin d → ℕ) (z : EuclideanSpace ℂ (Fin d)) :
    monomial d k z = ∏ i : Fin d, z i ^ k i := by
  rfl

theorem monomial_zero (d : ℕ) (z : EuclideanSpace ℂ (Fin d)) :
    monomial d 0 z = 1 := by
  simp [monomial_apply]

theorem continuous_monomial (d : ℕ) (k : Fin d → ℕ) :
    Continuous (monomial d k) := by
  rw [monomial_def]
  fun_prop

@[fun_prop]
theorem measurable_monomial (d : ℕ) (k : Fin d → ℕ) :
    Measurable (monomial d k) :=
  (continuous_monomial d k).measurable

theorem norm_monomial (d : ℕ) (k : Fin d → ℕ) (z : EuclideanSpace ℂ (Fin d)) :
    ‖monomial d k z‖ = ∏ i : Fin d, ‖z i‖ ^ k i := by
  simp [monomial_apply, norm_prod]

theorem norm_monomial_sq (d : ℕ) (k : Fin d → ℕ) (z : EuclideanSpace ℂ (Fin d)) :
    ‖monomial d k z‖ ^ 2 = ∏ i : Fin d, ‖z i‖ ^ (2 * k i) := by
  rw [norm_monomial, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, mul_comm]

/-- Squared $L^2(dV_\alpha)$ norm constant of $z^k$:
$\frac{(\prod_i k_i!)\,\Gamma(\alpha + 1)}{\Gamma(|k| + \alpha + 1)}$. -/
def monomialNormSq (d : ℕ) (α : ℝ) (k : Fin d → ℕ) : ℝ :=
  (∏ i : Fin d, ((k i)! : ℝ)) * Real.Gamma (α + 1) /
    Real.Gamma (((∑ i : Fin d, k i : ℕ) : ℝ) + α + 1)

theorem monomialNormSq_def (d : ℕ) (α : ℝ) (k : Fin d → ℕ) :
    monomialNormSq d α k =
      (∏ i : Fin d, ((k i)! : ℝ)) * Real.Gamma (α + 1) /
        Real.Gamma (((∑ i : Fin d, k i : ℕ) : ℝ) + α + 1) := by
  rfl

/-- $L^2(dV_\alpha)$ norm constant $\sqrt{\mathrm{monomialNormSq}\,d\,\alpha\,k}$ of $z^k$. -/
def monomialNorm (d : ℕ) (α : ℝ) (k : Fin d → ℕ) : ℝ :=
  Real.sqrt (monomialNormSq d α k)

theorem monomialNorm_def (d : ℕ) (α : ℝ) (k : Fin d → ℕ) :
    monomialNorm d α k = Real.sqrt (monomialNormSq d α k) := by
  rfl

theorem monomialNormSq_pos_of_neg_one_lt {d : ℕ} {α : ℝ} (hα : -1 < α) (k : Fin d → ℕ) :
    0 < monomialNormSq d α k := by
  rw [monomialNormSq_def]
  have hprod : 0 < ∏ i : Fin d, ((k i)! : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (k i))
  have h1 : 0 < α + 1 := by linarith
  have h2 : 0 < ((∑ i : Fin d, k i : ℕ) : ℝ) + α + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (∑ i : Fin d, k i)]
  exact div_pos (mul_pos hprod (Real.Gamma_pos_of_pos h1)) (Real.Gamma_pos_of_pos h2)

theorem monomialNormSq_pos {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α) (k : Fin d → ℕ) :
    0 < monomialNormSq d α k :=
  monomialNormSq_pos_of_neg_one_lt (by linarith [Nat.cast_nonneg (α := ℝ) d]) k

theorem monomialNorm_pos {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α) (k : Fin d → ℕ) :
    0 < monomialNorm d α k := by
  rw [monomialNorm_def]
  exact Real.sqrt_pos.mpr (monomialNormSq_pos hdα k)

@[simp]
theorem monomialNorm_sq {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α) (k : Fin d → ℕ) :
    monomialNorm d α k ^ 2 = monomialNormSq d α k := by
  rw [monomialNorm_def, Real.sq_sqrt (monomialNormSq_pos hdα k).le]

@[simp]
theorem monomialNormSq_zero {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α) :
    monomialNormSq d α 0 = 1 := by
  rw [monomialNormSq_def]
  have h1 : 0 < α + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  simp [(Real.Gamma_pos_of_pos h1).ne']

@[simp]
theorem monomialNorm_zero {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α) :
    monomialNorm d α 0 = 1 := by
  rw [monomialNorm_def, monomialNormSq_zero hdα, Real.sqrt_one]

/-- At integer parameter $\alpha = n$, `monomialNormSq d n k` equals
$\frac{(\prod_i k_i!)\,n!}{(|k| + n)!}$. -/
theorem monomialNormSq_nat (d n : ℕ) (k : Fin d → ℕ) :
    monomialNormSq d (n : ℝ) k =
      (∏ i : Fin d, ((k i)! : ℝ)) * (n ! : ℝ) / (((∑ i : Fin d, k i) + n)! : ℝ) := by
  rw [monomialNormSq_def, Real.Gamma_nat_eq_factorial]
  have hsum : ((∑ i : Fin d, k i : ℕ) : ℝ) + (n : ℝ) + 1 =
      (((∑ i : Fin d, k i) + n : ℕ) : ℝ) + 1 := by
    push_cast; ring
  rw [hsum, Real.Gamma_nat_eq_factorial]

/-! ### Polar and Fubini Evaluation of Weighted Monomial Integrals -/

/-- One-dimensional radial Beta integral on $(0, R)$ after substituting $t = (r / R)^2$:
$\int_0^R 2r\,r^{2m} (R^2 - r^2)^{b - 1}\,dr
  = R^{2(m + b)} \frac{m!\,\Gamma(b)}{\Gamma(m + 1 + b)}$. -/
private lemma lintegral_radial_disk {R b : ℝ} (hR : 0 < R) (hb : 0 < b) (m : ℕ) :
    ∫⁻ r in Set.Ioo (0 : ℝ) R,
        ENNReal.ofReal (2 * r * (r ^ (2 * m) * (R ^ 2 - r ^ 2) ^ (b - 1))) =
      ENNReal.ofReal
        ((R ^ 2) ^ ((m : ℝ) + b) * ((m ! : ℝ) * Real.Gamma b / Real.Gamma ((m : ℝ) + 1 + b))) := by
  let ψ : ℝ → ℝ := fun r ↦ (r / R) ^ 2
  let ψ' : ℝ → ℝ := fun r ↦ 2 * r / R ^ 2
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) R, HasDerivWithinAt ψ (ψ' r) (Set.Ioo 0 R) r := by
    intro r _
    have hd : HasDerivAt ψ (((2 : ℕ) : ℝ) * (r / R) ^ (2 - 1) * (1 / R)) r := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x / R) (1 / R) r := (hasDerivAt_id r).div_const R
      exact h1.pow 2
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    dsimp only [ψ']
    ring
  have hinj : Set.InjOn ψ (Set.Ioo (0 : ℝ) R) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 : 0 ≤ r₁ / R := div_nonneg hr₁.1.le hR.le
    have h2 : 0 ≤ r₂ / R := div_nonneg hr₂.1.le hR.le
    have hdiv : r₁ / R = r₂ / R := (sq_eq_sq₀ h1 h2).mp heq
    exact (div_left_inj₀ hR.ne').mp hdiv
  have himg : ψ '' Set.Ioo (0 : ℝ) R = Set.Ioo (0 : ℝ) 1 := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioo, ψ]
    constructor
    · rintro ⟨r, ⟨hr0, hrR⟩, rfl⟩
      have hdiv0 : 0 < r / R := div_pos hr0 hR
      have hdiv1 : r / R < 1 := (div_lt_one hR).mpr hrR
      exact ⟨sq_pos_of_pos hdiv0, by nlinarith⟩
    · rintro ⟨ht0, ht1⟩
      refine ⟨R * Real.sqrt t, ⟨mul_pos hR (Real.sqrt_pos.mpr ht0), ?_⟩, ?_⟩
      · have hst : Real.sqrt t < 1 := by
          rw [Real.sqrt_lt' zero_lt_one]
          linarith
        calc R * Real.sqrt t < R * 1 := mul_lt_mul_of_pos_left hst hR
          _ = R := mul_one R
      · rw [mul_div_cancel_left₀ _ hR.ne', Real.sq_sqrt ht0.le]
  let g : ℝ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal ((R ^ 2) ^ ((m : ℝ) + b) * (t ^ (((m : ℝ) + 1) - 1) * (1 - t) ^ (b - 1)))
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioo hderiv hinj g
  rw [himg] at hjac
  have hcongr :
      ∫⁻ r in Set.Ioo (0 : ℝ) R, ENNReal.ofReal |ψ' r| * g (ψ r) =
        ∫⁻ r in Set.Ioo (0 : ℝ) R,
          ENNReal.ofReal (2 * r * (r ^ (2 * m) * (R ^ 2 - r ^ 2) ^ (b - 1))) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr0 : 0 < r := hr.1
    have hrR : r < R := hr.2
    have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
    have hψ'_nn : 0 ≤ ψ' r := div_nonneg (by positivity) hR2.le
    rw [abs_of_nonneg hψ'_nn, ← ENNReal.ofReal_mul hψ'_nn]
    congr 1
    have htm : (ψ r) ^ (((m : ℝ) + 1) - 1) = r ^ (2 * m) / (R ^ 2) ^ (m : ℝ) := by
      rw [add_sub_cancel_right, Real.rpow_natCast, Real.rpow_natCast]
      dsimp only [ψ]
      rw [div_pow, div_pow, ← pow_mul]
    have h1tb : (1 - ψ r) ^ (b - 1) = (R ^ 2 - r ^ 2) ^ (b - 1) / (R ^ 2) ^ (b - 1) := by
      have hsub : 1 - ψ r = (R ^ 2 - r ^ 2) / R ^ 2 := by
        dsimp only [ψ]
        rw [div_pow, one_sub_div hR2.ne']
      rw [hsub, Real.div_rpow (by nlinarith) hR2.le]
    have hRpow : (R ^ 2) ^ ((m : ℝ) + b) = R ^ 2 * (R ^ 2) ^ (m : ℝ) * (R ^ 2) ^ (b - 1) := by
      rw [← Real.rpow_one_add' hR2.le (by linarith [Nat.cast_nonneg (α := ℝ) m]),
        ← Real.rpow_add hR2]
      congr 1
      ring
    dsimp only [ψ']
    rw [htm, h1tb, hRpow]
    have hRm : (R ^ 2) ^ (m : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hR2 _).ne'
    have hRb : (R ^ 2) ^ (b - 1) ≠ 0 := (Real.rpow_pos_of_pos hR2 _).ne'
    field_simp [hR2.ne', hRm, hRb]
  rw [← hcongr, ← hjac]
  have hRpow_nn : 0 ≤ (R ^ 2) ^ ((m : ℝ) + b) := Real.rpow_nonneg (sq_nonneg R) _
  have hg_pull :
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, g t =
        ENNReal.ofReal ((R ^ 2) ^ ((m : ℝ) + b)) *
          ∫⁻ t in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (t ^ (((m : ℝ) + 1) - 1) * (1 - t) ^ (b - 1)) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    exact ENNReal.ofReal_mul hRpow_nn
  rw [hg_pull, Real.lintegral_beta_eq_gamma_div (by positivity) hb,
    Real.Gamma_nat_eq_factorial, ← ENNReal.ofReal_mul hRpow_nn]

/-- Two-dimensional complex disk Beta integral on `Metric.ball (0 : ℂ) R`:
$\int_{\|w\| < R} \|w\|^{2m} (R^2 - \|w\|^2)^{b - 1}\,dw
  = \pi (R^2)^{m + b} \frac{m!\,\Gamma(b)}{\Gamma(m + 1 + b)}$. -/
private lemma lintegral_complex_disk_beta {R b : ℝ} (hR : 0 ≤ R) (hb : 0 < b) (m : ℕ) :
    ∫⁻ w in Metric.ball (0 : ℂ) R,
        ENNReal.ofReal (‖w‖ ^ (2 * m) * (R ^ 2 - ‖w‖ ^ 2) ^ (b - 1)) =
      ENNReal.ofReal
        (Real.pi * (R ^ 2) ^ ((m : ℝ) + b) *
          ((m ! : ℝ) * Real.Gamma b / Real.Gamma ((m : ℝ) + 1 + b))) := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · have hm0 : (0 : ℝ) < (m : ℝ) + b := by positivity
    simp [Real.zero_rpow hm0.ne']
  let f : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (‖w‖ ^ (2 * m) * (R ^ 2 - ‖w‖ ^ 2) ^ (b - 1))
  have hf : Measurable f := by fun_prop
  rw [TauCeti.setLIntegral_ball_eq_lintegral_Ioo_setLIntegral_sphere (0 : ℂ) R hf]
  have hcircle : μHE[Module.finrank ℝ ℂ - 1] (Metric.sphere (0 : ℂ) 1) =
      ENNReal.ofReal (2 * Real.pi) := by
    rw [TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal,
      Complex.finrank_real_complex]
    norm_num [Real.Gamma_one]
  have hsphere : ∀ r ∈ Set.Ioo (0 : ℝ) R,
      ∫⁻ y in Metric.sphere (0 : ℂ) r, f y ∂μHE[Module.finrank ℝ ℂ - 1] =
        ENNReal.ofReal Real.pi *
          ENNReal.ofReal (2 * r * (r ^ (2 * m) * (R ^ 2 - r ^ 2) ^ (b - 1))) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hrR : r < R := hr.2
    rw [TauCeti.setLIntegral_sphere_eq_mul_setLIntegral_sphere_zero_one _ (0 : ℂ) hr0]
    have hconst : ∀ u ∈ Metric.sphere (0 : ℂ) 1,
        f ((0 : ℂ) + r • u) = ENNReal.ofReal (r ^ (2 * m) * (R ^ 2 - r ^ 2) ^ (b - 1)) := by
      intro u hu
      rw [mem_sphere_zero_iff_norm] at hu
      have hnorm : ‖(0 : ℂ) + r • u‖ = r := by
        rw [zero_add, norm_smul, Real.norm_of_nonneg hr0.le, hu, mul_one]
      dsimp only [f]
      rw [hnorm]
    rw [setLIntegral_congr_fun isClosed_sphere.measurableSet hconst,
      lintegral_const, Measure.restrict_apply_univ, hcircle, Complex.finrank_real_complex]
    have hval_nn : 0 ≤ r ^ (2 * m) * (R ^ 2 - r ^ 2) ^ (b - 1) :=
      mul_nonneg (pow_nonneg hr0.le _) (Real.rpow_nonneg (by nlinarith) _)
    simp only [Nat.reduceSub, pow_one]
    rw [← ENNReal.ofReal_mul hval_nn, ← ENNReal.ofReal_mul hr0.le,
      ← ENNReal.ofReal_mul Real.pi_pos.le]
    congr 1
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hsphere,
    lintegral_const_mul _ (by fun_prop), lintegral_radial_disk hRpos hb m,
    ← ENNReal.ofReal_mul Real.pi_pos.le, mul_assoc]

/-- Measure-preserving splitting `EuclideanSpace ℂ (Fin (d + 1)) ≃ᵐ ℂ × EuclideanSpace ℂ (Fin d)`
separating coordinate `0` from the tail coordinates. -/
private def splitHeadEquiv (d : ℕ) :
    EuclideanSpace ℂ (Fin (d + 1)) ≃ᵐ ℂ × EuclideanSpace ℂ (Fin d) :=
  (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℂ)).symm.trans <|
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0).trans <|
      (MeasurableEquiv.refl ℂ).prodCongr (MeasurableEquiv.toLp 2 (Fin d → ℂ))

private lemma measurePreserving_splitHeadEquiv (d : ℕ) :
    MeasurePreserving (splitHeadEquiv d) volume (volume.prod volume) := by
  dsimp only [splitHeadEquiv]
  refine (PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin (d + 1) ↦ ℂ)).trans ?_
  refine (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0).trans ?_
  exact (MeasurePreserving.id volume).prod
    (PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin d ↦ ℂ)).symm

private lemma splitHeadEquiv_symm_apply_zero {d : ℕ} (w : ℂ)
    (u : EuclideanSpace ℂ (Fin d)) :
    (splitHeadEquiv d).symm (w, u) 0 = w := by
  simp [splitHeadEquiv]
  rfl

private lemma splitHeadEquiv_symm_apply_succ {d : ℕ} (w : ℂ)
    (u : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    (splitHeadEquiv d).symm (w, u) i.succ = u i := by
  simp [splitHeadEquiv]
  rfl

private lemma norm_sq_splitHeadEquiv_symm {d : ℕ} (w : ℂ)
    (u : EuclideanSpace ℂ (Fin d)) :
    ‖(splitHeadEquiv d).symm (w, u)‖ ^ 2 = ‖w‖ ^ 2 + ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, splitHeadEquiv_symm_apply_zero]
  simp_rw [splitHeadEquiv_symm_apply_succ]
  rw [EuclideanSpace.norm_sq_eq]

/-- Multidimensional ball Beta integral on `Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) R`
for any radius $R \ge 0$ and parameter $b > 0$:
$$\int_{\|z\| < R} \|z^k\|^2 (R^2 - \|z\|^2)^{b - 1}\,dz
  = \pi^{d+1} (R^2)^{|k| + d + b} \frac{(\prod_i k_i!)\,\Gamma(b)}{\Gamma(|k| + d + 1 + b)}.$$ -/
private lemma lintegral_ball_monomial_beta :
    ∀ (d : ℕ) {R b : ℝ} (_hR : 0 ≤ R) (_hb : 0 < b) (k : Fin (d + 1) → ℕ),
      ∫⁻ z in Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) R,
          ENNReal.ofReal (‖monomial (d + 1) k z‖ ^ 2 * (R ^ 2 - ‖z‖ ^ 2) ^ (b - 1)) =
        ENNReal.ofReal
          (Real.pi ^ (d + 1) * (R ^ 2) ^ (((∑ i : Fin (d + 1), k i : ℕ) : ℝ) + (d : ℝ) + b) *
            ((∏ i : Fin (d + 1), ((k i)! : ℝ)) * Real.Gamma b /
              Real.Gamma (((∑ i : Fin (d + 1), k i : ℕ) : ℝ) + (d : ℝ) + 1 + b)))
  | 0, R, b, hR, hb, k => by
    let e : EuclideanSpace ℂ (Fin 1) ≃ᵐ ℂ :=
      (MeasurableEquiv.toLp 2 (Fin 1 → ℂ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℂ)
    have hmp : MeasurePreserving e volume volume :=
      (PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin 1 ↦ ℂ)).trans
        (volume_preserving_funUnique (Fin 1) ℂ)
    let G : ℂ → ℝ≥0∞ :=
      (Metric.ball (0 : ℂ) R).indicator fun w ↦
        ENNReal.ofReal (‖w‖ ^ (2 * k 0) * (R ^ 2 - ‖w‖ ^ 2) ^ (b - 1))
    have hpull := hmp.lintegral_comp_emb e.measurableEmbedding G
    have hlhs :
        ∫⁻ z : EuclideanSpace ℂ (Fin 1), G (e z) =
          ∫⁻ z in Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) R,
            ENNReal.ofReal (‖monomial 1 k z‖ ^ 2 * (R ^ 2 - ‖z‖ ^ 2) ^ (b - 1)) := by
      rw [← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun z ↦ ?_
      have hez : e z = z 0 := rfl
      have hnorm : ‖z‖ = ‖z 0‖ := by
        have hsq : ‖z‖ ^ 2 = ‖z 0‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have hball : e z ∈ Metric.ball (0 : ℂ) R ↔ z ∈ Metric.ball 0 R := by
        simp [hez, hnorm]
      have hmon : ‖monomial 1 k z‖ ^ 2 = ‖z 0‖ ^ (2 * k 0) := by
        rw [norm_monomial_sq, Fin.prod_univ_one]
      by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) R
      · rw [indicator_of_mem hz]
        dsimp only [G]
        rw [indicator_of_mem (hball.mpr hz), hez, hnorm, hmon]
      · rw [indicator_of_notMem hz]
        dsimp only [G]
        rw [indicator_of_notMem (mt hball.mp hz)]
    rw [← hlhs, hpull, lintegral_indicator measurableSet_ball,
      lintegral_complex_disk_beta hR hb (k 0)]
    simp only [Nat.cast_zero, add_zero]
    rw [Fin.sum_univ_one, Fin.prod_univ_one, pow_one]
  | d + 1, R, b, hR, hb, k => by
    let e := splitHeadEquiv (d + 1)
    have hmp := measurePreserving_splitHeadEquiv (d + 1)
    let k' : Fin (d + 1) → ℕ := fun i ↦ k i.succ
    let F : ℂ × EuclideanSpace ℂ (Fin (d + 1)) → ℝ≥0∞ := fun p ↦
      if ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < R ^ 2 then
        ENNReal.ofReal ((‖p.1‖ ^ (2 * k 0) * ‖monomial (d + 1) k' p.2‖ ^ 2) *
          (R ^ 2 - (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) ^ (b - 1))
      else 0
    have hF_meas : Measurable F := by
      refine Measurable.ite ?_ (by fun_prop) measurable_const
      exact measurableSet_lt (by fun_prop) measurable_const
    have hpull := hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding
      ((Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 2))) R).indicator fun z ↦
        ENNReal.ofReal (‖monomial (d + 2) k z‖ ^ 2 * (R ^ 2 - ‖z‖ ^ 2) ^ (b - 1)))
    have hmatch : ∀ p : ℂ × EuclideanSpace ℂ (Fin (d + 1)),
        ((Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 2))) R).indicator
          (fun z ↦ ENNReal.ofReal (‖monomial (d + 2) k z‖ ^ 2 * (R ^ 2 - ‖z‖ ^ 2) ^ (b - 1)))
          (e.symm p)) = F p := by
      intro p
      have hnsq := norm_sq_splitHeadEquiv_symm (d := d + 1) p.1 p.2
      have hmon : ‖monomial (d + 2) k (e.symm p)‖ ^ 2 =
          ‖p.1‖ ^ (2 * k 0) * ‖monomial (d + 1) k' p.2‖ ^ 2 := by
        dsimp only [e, k']
        rw [norm_monomial_sq, Fin.prod_univ_succ, ← Prod.eta p, splitHeadEquiv_symm_apply_zero,
          norm_monomial_sq]
        congr 1
      have hmem : e.symm p ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 2))) R ↔
          ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < R ^ 2 := by
        rw [mem_ball_zero_iff, ← hnsq]
        constructor
        · intro hlt
          have hpos : 0 < R := (norm_nonneg _).trans_lt hlt
          nlinarith [norm_nonneg (e.symm p)]
        · intro hlt
          nlinarith [norm_nonneg (e.symm p), hR]
      by_cases hp : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < R ^ 2
      · rw [indicator_of_mem (hmem.mpr hp), hmon, hnsq]
        simp [F, hp]
      · rw [indicator_of_notMem (mt hmem.mp hp)]
        simp [F, hp]
    rw [← lintegral_indicator measurableSet_ball, ← hpull, lintegral_congr hmatch,
      lintegral_prod F hF_meas.aemeasurable]
    set S' : ℕ := ∑ i : Fin (d + 1), k' i
    have hsum_k : ∑ i : Fin (d + 2), k i = k 0 + S' := Fin.sum_univ_succ k
    have hprod_k : (∏ i : Fin (d + 2), ((k i)! : ℝ)) =
        ((k 0)! : ℝ) * ∏ i : Fin (d + 1), ((k' i)! : ℝ) := by
      rw [Fin.prod_univ_succ]
    have hslice : ∀ w : ℂ,
        (∫⁻ u : EuclideanSpace ℂ (Fin (d + 1)), F (w, u)) =
          (Metric.ball (0 : ℂ) R).indicator
            (fun w ↦ ENNReal.ofReal
              (Real.pi ^ (d + 1) *
                ((∏ i : Fin (d + 1), ((k' i)! : ℝ)) * Real.Gamma b /
                  Real.Gamma ((S' : ℝ) + ((d + 1 : ℕ) : ℝ) + b)) *
                (‖w‖ ^ (2 * k 0) * (R ^ 2 - ‖w‖ ^ 2) ^
                  (((S' : ℝ) + ((d + 1 : ℕ) : ℝ) + b) - 1)))) w := by
      intro w
      by_cases hw : w ∈ Metric.ball (0 : ℂ) R
      · rw [indicator_of_mem hw]
        rw [mem_ball_zero_iff] at hw
        have hRw_pos : 0 < R ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
        set ρ : ℝ := Real.sqrt (R ^ 2 - ‖w‖ ^ 2)
        have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
        have hρ_sq : ρ ^ 2 = R ^ 2 - ‖w‖ ^ 2 := Real.sq_sqrt hRw_pos.le
        have hF_slice : (fun u : EuclideanSpace ℂ (Fin (d + 1)) ↦ F (w, u)) =
            (Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) ρ).indicator fun u ↦
              ENNReal.ofReal (‖w‖ ^ (2 * k 0)) *
                ENNReal.ofReal (‖monomial (d + 1) k' u‖ ^ 2 * (ρ ^ 2 - ‖u‖ ^ 2) ^ (b - 1)) := by
          ext u
          have hu_iff : u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) ρ ↔
              ‖w‖ ^ 2 + ‖u‖ ^ 2 < R ^ 2 := by
            rw [mem_ball_zero_iff]
            constructor
            · intro hu
              have : ‖u‖ ^ 2 < ρ ^ 2 := by nlinarith [norm_nonneg u]
              linarith [hρ_sq]
            · intro hu
              have : ‖u‖ ^ 2 < ρ ^ 2 := by linarith [hρ_sq]
              nlinarith [norm_nonneg u, hρ_nn]
          by_cases hu : u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin (d + 1))) ρ
          · have hu' := hu_iff.mp hu
            rw [indicator_of_mem hu]
            dsimp only [F]
            simp only [hu', ↓reduceIte]
            rw [← ENNReal.ofReal_mul (pow_nonneg (norm_nonneg w) _), hρ_sq]
            congr 1
            ring
          · have hu' := mt hu_iff.mpr hu
            rw [indicator_of_notMem hu]
            dsimp only [F]
            simp only [hu', ↓reduceIte]
        rw [hF_slice, lintegral_indicator measurableSet_ball,
          lintegral_const_mul _ (by fun_prop),
          lintegral_ball_monomial_beta d hρ_nn hb k', hρ_sq]
        have hconst_nn : 0 ≤ Real.pi ^ (d + 1) *
            ((∏ i : Fin (d + 1), ((k' i)! : ℝ)) * Real.Gamma b /
              Real.Gamma ((S' : ℝ) + ((d + 1 : ℕ) : ℝ) + b)) := by
          have hp : 0 < ∏ i : Fin (d + 1), ((k' i)! : ℝ) :=
            Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
          have hg1 : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
          have hg2 : 0 < Real.Gamma ((S' : ℝ) + ((d + 1 : ℕ) : ℝ) + b) :=
            Real.Gamma_pos_of_pos (by positivity)
          positivity
        rw [← ENNReal.ofReal_mul (pow_nonneg (norm_nonneg w) _)]
        congr 1
        dsimp only [S']
        push_cast
        ring
      · rw [indicator_of_notMem hw]
        rw [mem_ball_zero_iff, not_lt] at hw
        have hzero : ∀ u : EuclideanSpace ℂ (Fin (d + 1)), F (w, u) = 0 := by
          intro u
          have hge : R ^ 2 ≤ ‖w‖ ^ 2 + ‖u‖ ^ 2 := by
            nlinarith [norm_nonneg w, hR, sq_nonneg ‖u‖]
          dsimp only [F]
          rw [ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr hge))]
        simp [hzero]
    rw [lintegral_congr hslice, lintegral_indicator measurableSet_ball]
    set C : ℝ := Real.pi ^ (d + 1) *
      ((∏ i : Fin (d + 1), ((k' i)! : ℝ)) * Real.Gamma b /
        Real.Gamma ((S' : ℝ) + ((d + 1 : ℕ) : ℝ) + b))
    have hC_nn : 0 ≤ C := by
      have hp : 0 < ∏ i : Fin (d + 1), ((k' i)! : ℝ) :=
        Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hg1 : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
      have hg2 : 0 < Real.Gamma ((S' : ℝ) + ((d + 1 : ℕ) : ℝ) + b) :=
        Real.Gamma_pos_of_pos (by positivity)
      positivity
    have hpull_C :
        (∫⁻ w in Metric.ball (0 : ℂ) R,
          ENNReal.ofReal (C * (‖w‖ ^ (2 * k 0) *
            (R ^ 2 - ‖w‖ ^ 2) ^ (((S' : ℝ) + ((d + 1 : ℕ) : ℝ) + b) - 1)))) =
        ENNReal.ofReal C *
          ∫⁻ w in Metric.ball (0 : ℂ) R,
            ENNReal.ofReal (‖w‖ ^ (2 * k 0) *
              (R ^ 2 - ‖w‖ ^ 2) ^ (((S' : ℝ) + ((d + 1 : ℕ) : ℝ) + b) - 1)) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_ball fun w _ ↦ ?_
      exact ENNReal.ofReal_mul hC_nn
    have hb' : 0 < (S' : ℝ) + ((d + 1 : ℕ) : ℝ) + b := by positivity
    rw [hpull_C, lintegral_complex_disk_beta hR hb' (k 0), ← ENNReal.ofReal_mul hC_nn]
    congr 1
    have hg_ne : Real.Gamma ((S' : ℝ) + ((d + 1 : ℕ) : ℝ) + b) ≠ 0 :=
      (Real.Gamma_pos_of_pos hb').ne'
    have hexp1 : (R ^ 2) ^ ((k 0 : ℝ) + ((S' : ℝ) + ((d + 1 : ℕ) : ℝ) + b)) =
        (R ^ 2) ^ (((∑ i : Fin (d + 2), k i : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ) + b) := by
      congr 1
      rw [hsum_k]
      push_cast
      ring
    have hexp2 : Real.Gamma ((k 0 : ℝ) + 1 + ((S' : ℝ) + ((d + 1 : ℕ) : ℝ) + b)) =
        Real.Gamma (((∑ i : Fin (d + 2), k i : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ) + 1 + b) := by
      congr 1
      rw [hsum_k]
      push_cast
      ring
    dsimp only [C]
    rw [hexp1, hexp2, hprod_k]
    have hg2_ne : Real.Gamma (((∑ i : Fin (d + 2), k i : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ) + 1 + b) ≠
        0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp [hg_ne, hg2_ne]
    ring

/-- Exact Lebesgue (`lintegral`) evaluation of the unweighted Beta-weighted monomial integral on
`unitBall d` for all $d \ge 1$ and $\alpha > d - 1$. -/
theorem lintegral_unitBall_monomial_sq_mul_one_sub_norm_sq {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) - 1 < α) (k : Fin d → ℕ) :
    ∫⁻ z in unitBall d,
        ENNReal.ofReal (‖monomial d k z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ (α - (d : ℝ))) =
      ENNReal.ofReal
        (Real.pi ^ d * (∏ i : Fin d, ((k i)! : ℝ)) * Real.Gamma (α - (d : ℝ) + 1) /
          Real.Gamma (((∑ i : Fin d, k i : ℕ) : ℝ) + α + 1)) := by
  match d, hd, hdα, k with
  | 0, hd, _, _ => exact absurd hd (lt_irrefl 0)
  | m + 1, _, hdα, k =>
    rw [unitBall_def]
    have hb : 0 < α - ((m + 1 : ℕ) : ℝ) + 1 := by linarith
    have hsub : α - ((m + 1 : ℕ) : ℝ) = (α - ((m + 1 : ℕ) : ℝ) + 1) - 1 := by ring
    have h := lintegral_ball_monomial_beta m zero_le_one hb k
    simp only [one_pow, Real.one_rpow, mul_one] at h
    have hrw : (fun z : EuclideanSpace ℂ (Fin (m + 1)) ↦
        ENNReal.ofReal (‖monomial (m + 1) k z‖ ^ 2 *
          (1 - ‖z‖ ^ 2) ^ (α - ((m + 1 : ℕ) : ℝ)))) =
        fun z ↦ ENNReal.ofReal (‖monomial (m + 1) k z‖ ^ 2 *
          (1 - ‖z‖ ^ 2) ^ ((α - ((m + 1 : ℕ) : ℝ) + 1) - 1)) := by
      ext z; rw [← hsub]
    rw [hrw, h]
    congr 1
    have hgam : ((∑ i : Fin (m + 1), k i : ℕ) : ℝ) + (m : ℝ) + 1 +
        (α - ((m + 1 : ℕ) : ℝ) + 1) =
        ((∑ i : Fin (m + 1), k i : ℕ) : ℝ) + α + 1 := by
      push_cast; ring
    rw [hgam]
    ring

/-! ### Probability Measure Normalization and Exact Monomial $L^2$ Norms -/

/-- Exact `lintegral` of $\|z^k\|^2$ against `weightedBergmanMeasure d α`:
$\int_{B^{2d}} \|z^k\|^2\,dV_\alpha = \mathrm{monomialNormSq}\,d\,\alpha\,k$. -/
theorem lintegral_monomial_sq_weightedBergmanMeasure {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) - 1 < α) (k : Fin d → ℕ) :
    ∫⁻ z, ENNReal.ofReal (‖monomial d k z‖ ^ 2) ∂weightedBergmanMeasure d α =
      ENNReal.ofReal (monomialNormSq d α k) := by
  rw [weightedBergmanMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_bergmanDensity d α) (by fun_prop)]
  have hcongr : ∀ z ∈ unitBall d,
      (bergmanDensity d α * fun z ↦ ENNReal.ofReal (‖monomial d k z‖ ^ 2)) z =
        ENNReal.ofReal (bergmanConst d α) *
          ENNReal.ofReal (‖monomial d k z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ (α - (d : ℝ))) := by
    intro z hz
    rw [mem_unitBall_iff] at hz
    dsimp only [Pi.mul_apply]
    rw [bergmanDensity_apply]
    have hc_nn : 0 ≤ bergmanConst d α := bergmanConst_nonneg_of_sub_one_lt hdα
    have hw_nn : 0 ≤ (1 - ‖z‖ ^ 2) ^ (α - (d : ℝ)) :=
      Real.rpow_nonneg (by nlinarith [norm_nonneg z]) _
    have hm_nn : 0 ≤ ‖monomial d k z‖ ^ 2 := sq_nonneg _
    rw [ENNReal.ofReal_mul hc_nn, mul_assoc, ← ENNReal.ofReal_mul hw_nn, mul_comm ((1 - _) ^ _)]
  rw [setLIntegral_congr_fun (measurableSet_unitBall d) hcongr,
    lintegral_const_mul _ (by fun_prop),
    lintegral_unitBall_monomial_sq_mul_one_sub_norm_sq hd hdα k,
    ← ENNReal.ofReal_mul (bergmanConst_nonneg_of_sub_one_lt hdα)]
  congr 1
  rw [bergmanConst_def, monomialNormSq_def]
  have hpi_ne : Real.pi ^ d ≠ 0 := (pow_pos Real.pi_pos d).ne'
  have hg1_ne : Real.Gamma (α - (d : ℝ) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg2_pos : 0 < ((∑ i : Fin d, k i : ℕ) : ℝ) + α + 1 := by
    have h1 : (0 : ℝ) ≤ ((∑ i : Fin d, k i : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  have hg2_ne : Real.Gamma (((∑ i : Fin d, k i : ℕ) : ℝ) + α + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos hg2_pos).ne'
  field_simp [hpi_ne, hg1_ne, hg2_ne]

/-- Total mass of `weightedBergmanMeasure d α` on `Set.univ` is `1` for $d \ge 1$ and
$\alpha > d - 1$. -/
theorem weightedBergmanMeasure_univ_of_sub_one_lt {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) - 1 < α) :
    weightedBergmanMeasure d α Set.univ = 1 := by
  have h := lintegral_monomial_sq_weightedBergmanMeasure hd hdα 0
  simp only [monomial_zero, norm_one, one_pow, ENNReal.ofReal_one, lintegral_const, one_mul,
    monomialNormSq_zero hdα] at h
  exact h

theorem weightedBergmanMeasure_univ {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    weightedBergmanMeasure d α Set.univ = 1 :=
  weightedBergmanMeasure_univ_of_sub_one_lt hd (by linarith)

/-- Total mass of `weightedBergmanMeasure d α` on `unitBall d` is `1` for $d \ge 1$ and
$\alpha > d - 1$. -/
theorem weightedBergmanMeasure_unitBall_of_sub_one_lt {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) - 1 < α) :
    weightedBergmanMeasure d α (unitBall d) = 1 := by
  rw [← Measure.restrict_apply_univ, weightedBergmanMeasure_restrict_unitBall,
    weightedBergmanMeasure_univ_of_sub_one_lt hd hdα]

theorem weightedBergmanMeasure_unitBall {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    weightedBergmanMeasure d α (unitBall d) = 1 :=
  weightedBergmanMeasure_unitBall_of_sub_one_lt hd (by linarith)

/-- `weightedBergmanMeasure d α` is a probability measure whenever $d \ge 1$ and
$\alpha > d - 1$. -/
theorem isProbabilityMeasure_weightedBergmanMeasure_of_sub_one_lt {d : ℕ} (hd : 0 < d)
    {α : ℝ} (hdα : (d : ℝ) - 1 < α) :
    IsProbabilityMeasure (weightedBergmanMeasure d α) :=
  ⟨weightedBergmanMeasure_univ_of_sub_one_lt hd hdα⟩

/-- `weightedBergmanMeasure d α` is a probability measure whenever $d \ge 1$ and
$\alpha \ge d$. -/
theorem isProbabilityMeasure_weightedBergmanMeasure {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) :
    IsProbabilityMeasure (weightedBergmanMeasure d α) :=
  isProbabilityMeasure_weightedBergmanMeasure_of_sub_one_lt hd (by linarith)

/-- `weightedBergmanMeasure d α` is a finite measure whenever $d \ge 1$ and $\alpha > d - 1$. -/
theorem isFiniteMeasure_weightedBergmanMeasure_of_sub_one_lt {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) - 1 < α) :
    IsFiniteMeasure (weightedBergmanMeasure d α) := by
  have := isProbabilityMeasure_weightedBergmanMeasure_of_sub_one_lt hd hdα
  infer_instance

theorem isFiniteMeasure_weightedBergmanMeasure {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) :
    IsFiniteMeasure (weightedBergmanMeasure d α) :=
  isFiniteMeasure_weightedBergmanMeasure_of_sub_one_lt hd (by linarith)

theorem ae_mem_unitBall_weightedBergmanMeasure (d : ℕ) (α : ℝ) :
    ∀ᵐ z ∂weightedBergmanMeasure d α, z ∈ unitBall d := by
  rw [ae_iff]
  change weightedBergmanMeasure d α (unitBall d)ᶜ = 0
  exact weightedBergmanMeasure_compl_unitBall d α

theorem norm_monomial_le_one_of_mem_unitBall {d : ℕ} (k : Fin d → ℕ)
    {z : EuclideanSpace ℂ (Fin d)} (hz : z ∈ unitBall d) :
    ‖monomial d k z‖ ≤ 1 := by
  rw [norm_monomial]
  rw [mem_unitBall_iff] at hz
  refine Finset.induction_on Finset.univ (by simp) fun i s hi ih ↦ ?_
  rw [Finset.prod_insert hi]
  have h1 : ‖z i‖ ^ k i ≤ 1 := pow_le_one₀ (norm_nonneg _) ((PiLp.norm_apply_le z i).trans hz.le)
  have h2 : 0 ≤ ∏ j ∈ s, ‖z j‖ ^ k j :=
    Finset.prod_nonneg fun j _ ↦ pow_nonneg (norm_nonneg _) _
  nlinarith

/-- Every coordinate monomial $z^k$ belongs to $L^2(\mathrm{weightedBergmanMeasure}\,d\,\alpha)$
for $d \ge 1$ and $\alpha > d - 1$. -/
theorem memLp_monomial_weightedBergmanMeasure {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) - 1 < α) (k : Fin d → ℕ) :
    MemLp (monomial d k) 2 (weightedBergmanMeasure d α) := by
  have : IsProbabilityMeasure (weightedBergmanMeasure d α) :=
    isProbabilityMeasure_weightedBergmanMeasure_of_sub_one_lt hd hdα
  refine MemLp.of_bound (continuous_monomial d k).aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_unitBall_weightedBergmanMeasure d α] with z hz
  exact norm_monomial_le_one_of_mem_unitBall k hz

/-- Bochner integral of $\lVert z^k \rVert^2$ against `weightedBergmanMeasure d α`. -/
theorem integral_norm_monomial_sq_weightedBergmanMeasure {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) - 1 < α) (k : Fin d → ℕ) :
    ∫ z, ‖monomial d k z‖ ^ 2 ∂weightedBergmanMeasure d α = monomialNormSq d α k := by
  have hmem := memLp_monomial_weightedBergmanMeasure hd hdα k
  have hint : Integrable (fun z ↦ ‖monomial d k z‖ ^ 2) (weightedBergmanMeasure d α) :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z ↦ sq_nonneg _)
    hint.aestronglyMeasurable, lintegral_monomial_sq_weightedBergmanMeasure hd hdα k,
    ENNReal.toReal_ofReal (monomialNormSq_pos hdα k).le]

/-- Exact `eLpNorm` of `monomial d k` in $L^2(\mathrm{weightedBergmanMeasure}\,d\,\alpha)$. -/
theorem eLpNorm_monomial_weightedBergmanMeasure {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) - 1 < α) (k : Fin d → ℕ) :
    eLpNorm (monomial d k) 2 (weightedBergmanMeasure d α) =
      ENNReal.ofReal (monomialNorm d α k) := by
  have hmem := memLp_monomial_weightedBergmanMeasure hd hdα k
  have hsq := hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsq
  rw [hsq, integral_norm_monomial_sq_weightedBergmanMeasure hd hdα k, monomialNorm_def,
    Real.sqrt_eq_rpow]
  congr 2
  norm_num

/-- Exact $L^2$ norm of `(memLp_monomial_weightedBergmanMeasure hd hdα k).toLp`. -/
theorem norm_toLp_monomial_weightedBergmanMeasure {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) - 1 < α) (k : Fin d → ℕ) :
    ‖(memLp_monomial_weightedBergmanMeasure hd hdα k).toLp (monomial d k)‖ =
      monomialNorm d α k := by
  rw [Lp.norm_toLp, eLpNorm_monomial_weightedBergmanMeasure hd hdα k,
    ENNReal.toReal_ofReal (monomialNorm_pos hdα k).le]

/-! ### Pairwise Orthogonality of Coordinate Monomials -/

/-- Diagonal unitary coordinate phase rotation on `EuclideanSpace ℂ (Fin d)`, multiplying
coordinate `i₀` by `ω` (`‖ω‖ = 1`) and fixing all other coordinates. -/
private def coordPhaseEquiv {d : ℕ} (i₀ : Fin d) (ω : ℂ) (hω : ‖ω‖ = 1) :
    EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) where
  toFun z := (WithLp.equiv 2 (Fin d → ℂ)).symm fun i ↦ if i = i₀ then ω * z i else z i
  invFun z := (WithLp.equiv 2 (Fin d → ℂ)).symm fun i ↦ if i = i₀ then star ω * z i else z i
  map_add' x y := by
    ext i; dsimp; split_ifs with h
    · exact mul_add ω (x i) (y i)
    · rfl
  map_smul' c x := by
    ext i; dsimp; split_ifs with h
    · simp [mul_left_comm]
    · rfl
  left_inv z := by
    ext i; dsimp; split_ifs with h
    · rw [← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hω,
        one_pow, Complex.ofReal_one, one_mul]
    · rfl
  right_inv z := by
    ext i; dsimp; split_ifs with h
    · rw [← mul_assoc, mul_comm ω, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        hω, one_pow, Complex.ofReal_one, one_mul]
    · rfl
  norm_map' z := by
    have hsq : ‖((WithLp.equiv 2 (Fin d → ℂ)).symm
        (fun i ↦ if i = i₀ then ω * z i else z i) : EuclideanSpace ℂ (Fin d))‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖if i = i₀ then ω * z i else z i‖ ^ 2 = ‖z i‖ ^ 2
      split_ifs with h
      · rw [norm_mul, hω, one_mul]
      · rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma measurePreserving_coordPhaseEquiv {d : ℕ} (α : ℝ) (i₀ : Fin d) (ω : ℂ)
    (hω : ‖ω‖ = 1) :
    MeasurePreserving (coordPhaseEquiv i₀ ω hω)
      (weightedBergmanMeasure d α) (weightedBergmanMeasure d α) := by
  let U := coordPhaseEquiv i₀ ω hω
  let U_real : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin d) :=
    { U.toLinearEquiv.restrictScalars ℝ with norm_map' := U.norm_map }
  have hmp_vol : MeasurePreserving U volume volume := U_real.measurePreserving
  refine ⟨U.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply U.continuous.measurable hs,
    weightedBergmanMeasure_apply d α (U.continuous.measurable hs),
    weightedBergmanMeasure_apply d α hs]
  have hpre : U ⁻¹' s ∩ unitBall d = U ⁻¹' (s ∩ unitBall d) := by
    ext z; simp [unitBall_def]
  rw [hpre, ← lintegral_indicator (U.continuous.measurable (hs.inter (measurableSet_unitBall d))),
    ← lintegral_indicator (hs.inter (measurableSet_unitBall d))]
  have hpull := hmp_vol.lintegral_comp_emb U.toHomeomorph.measurableEmbedding
    ((s ∩ unitBall d).indicator (bergmanDensity d α))
  rw [← hpull]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : U z ∈ s ∩ unitBall d
  · have hz' : z ∈ U ⁻¹' (s ∩ unitBall d) := hz
    rw [indicator_of_mem hz', indicator_of_mem hz,
      bergmanDensity_apply, bergmanDensity_apply, U.norm_map]
  · have hz' : z ∉ U ⁻¹' (s ∩ unitBall d) := hz
    rw [indicator_of_notMem hz', indicator_of_notMem hz]

/-- Distinct coordinate monomials $z^k$ and $z^l$ ($k \ne l$) are orthogonal in
$L^2(\mathrm{weightedBergmanMeasure}\,d\,\alpha)$. -/
theorem integral_conj_monomial_mul_monomial_eq_zero {d : ℕ} {α : ℝ}
    {k l : Fin d → ℕ} (hkl : k ≠ l) :
    ∫ z, starRingEnd ℂ (monomial d k z) * monomial d l z ∂weightedBergmanMeasure d α = 0 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hkl
  set m : ℤ := (l i₀ : ℤ) - (k i₀ : ℤ)
  have hm : (m : ℝ) ≠ 0 := by
    exact Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne hi₀.symm))
  set θ : ℝ := Real.pi / (m : ℝ)
  set ω : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hω : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  let U := coordPhaseEquiv i₀ ω hω
  have hmp := measurePreserving_coordPhaseEquiv α i₀ ω hω
  let F : EuclideanSpace ℂ (Fin d) → ℂ :=
    fun z ↦ starRingEnd ℂ (monomial d k z) * monomial d l z
  have hcomp : ∀ z, F (U z) = -F z := by
    intro z
    dsimp only [F]
    rw [monomial_apply, monomial_apply, monomial_apply, monomial_apply,
      map_prod, map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest :
        (∏ i ∈ Finset.univ.erase i₀,
          (starRingEnd ℂ) (U z i ^ k i) * U z i ^ l i) =
        ∏ i ∈ Finset.univ.erase i₀, (starRingEnd ℂ) (z i ^ k i) * z i ^ l i := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      have hUi : U z i = z i := by simp [U, coordPhaseEquiv, hne]
      rw [hUi]
    rw [hrest]
    have hUi₀ : U z i₀ = ω * z i₀ := by simp [U, coordPhaseEquiv]
    rw [hUi₀, mul_pow, mul_pow, map_mul, map_pow]
    have hphase : (starRingEnd ℂ) ω ^ k i₀ * ω ^ l i₀ = -1 := by
      have hconj : (starRingEnd ℂ) ω = Complex.exp (-((θ : ℂ) * Complex.I)) := by
        dsimp only [ω]
        rw [← Complex.exp_conj]
        simp
      have hkpow : Complex.exp (-((θ : ℂ) * Complex.I)) ^ k i₀ =
          Complex.exp (-(k i₀ : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_nat_mul]; ring_nf
      have hlpow : ω ^ l i₀ = Complex.exp ((l i₀ : ℂ) * (θ : ℂ) * Complex.I) := by
        dsimp only [ω]; rw [← Complex.exp_nat_mul]; ring_nf
      rw [hconj, hkpow, hlpow, ← Complex.exp_add]
      have hexp : -(k i₀ : ℂ) * (θ : ℂ) * Complex.I + (l i₀ : ℂ) * (θ : ℂ) * Complex.I =
          (Real.pi : ℂ) * Complex.I := by
        have hmC : ((l i₀ : ℂ) - (k i₀ : ℂ)) = ((m : ℝ) : ℂ) := by
          dsimp only [m]; push_cast; ring
        have hθC : (θ : ℂ) = (Real.pi : ℂ) / ((m : ℝ) : ℂ) := by
          dsimp only [θ]; push_cast; rfl
        have hmC_ne : ((m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
        calc -(k i₀ : ℂ) * (θ : ℂ) * Complex.I + (l i₀ : ℂ) * (θ : ℂ) * Complex.I
            = ((l i₀ : ℂ) - (k i₀ : ℂ)) * (θ : ℂ) * Complex.I := by ring
          _ = ((m : ℝ) : ℂ) * ((Real.pi : ℂ) / ((m : ℝ) : ℂ)) * Complex.I := by rw [hmC, hθC]
          _ = (Real.pi : ℂ) * Complex.I := by rw [mul_div_cancel₀ _ hmC_ne]
      rw [hexp, Complex.exp_pi_mul_I]
    calc ((starRingEnd ℂ) ω ^ k i₀ * (starRingEnd ℂ) (z i₀ ^ k i₀) * (ω ^ l i₀ * z i₀ ^ l i₀)) *
          ∏ i ∈ Finset.univ.erase i₀, (starRingEnd ℂ) (z i ^ k i) * z i ^ l i
        = ((starRingEnd ℂ) ω ^ k i₀ * ω ^ l i₀) *
            (((starRingEnd ℂ) (z i₀ ^ k i₀) * z i₀ ^ l i₀) *
              ∏ i ∈ Finset.univ.erase i₀, (starRingEnd ℂ) (z i ^ k i) * z i ^ l i) := by ring
      _ = -(((starRingEnd ℂ) (z i₀ ^ k i₀) * z i₀ ^ l i₀) *
            ∏ i ∈ Finset.univ.erase i₀, (starRingEnd ℂ) (z i ^ k i) * z i ^ l i) := by
          rw [hphase, neg_one_mul]
  have hint_eq := hmp.integral_comp U.toHomeomorph.measurableEmbedding F
  have hneg : ∫ z, F (U z) ∂weightedBergmanMeasure d α =
      -∫ z, F z ∂weightedBergmanMeasure d α := by
    simp_rw [hcomp, integral_neg]
  rw [hneg] at hint_eq
  exact CharZero.eq_neg_self_iff.mp hint_eq.symm

/-- $L^2(\mathrm{weightedBergmanMeasure}\,d\,\alpha)$ inner product of coordinate monomials. -/
theorem inner_toLp_monomial_weightedBergmanMeasure {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) - 1 < α) (k l : Fin d → ℕ) :
    ⟪(memLp_monomial_weightedBergmanMeasure hd hdα k).toLp (monomial d k),
      (memLp_monomial_weightedBergmanMeasure hd hdα l).toLp (monomial d l)⟫_ℂ =
      if k = l then (monomialNormSq d α k : ℂ) else 0 := by
  classical
  rw [L2.inner_def]
  have hae :
      (fun z ↦ ⟪((memLp_monomial_weightedBergmanMeasure hd hdα k).toLp (monomial d k)) z,
        ((memLp_monomial_weightedBergmanMeasure hd hdα l).toLp (monomial d l)) z⟫_ℂ)
      =ᵐ[weightedBergmanMeasure d α]
      fun z ↦ starRingEnd ℂ (monomial d k z) * monomial d l z := by
    filter_upwards [(memLp_monomial_weightedBergmanMeasure hd hdα k).coeFn_toLp,
      (memLp_monomial_weightedBergmanMeasure hd hdα l).coeFn_toLp] with z hk hl
    rw [hk, hl, RCLike.inner_apply, mul_comm]
  rw [integral_congr_ae hae]
  split_ifs with hkl
  · subst hkl
    have hsq : (fun z ↦ starRingEnd ℂ (monomial d k z) * monomial d k z) =
        fun z ↦ Complex.ofReal (‖monomial d k z‖ ^ 2) := by
      ext z
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    rw [hsq, integral_complex_ofReal, integral_norm_monomial_sq_weightedBergmanMeasure hd hdα k]
  · exact integral_conj_monomial_mul_monomial_eq_zero hkl

end Papers.arxiv_2211_04321
