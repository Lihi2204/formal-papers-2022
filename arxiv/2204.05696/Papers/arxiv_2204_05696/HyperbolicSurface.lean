module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Buhmann, Yuan Xu, "Positive definite
   functions on a regular domain", arXiv:2204.05696v3, https://arxiv.org/abs/2204.05696, DOI:
   https://doi.org/10.1093/imanum/drae074. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2204_05696.UnitBall
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Positive Definite Functions and Reproducing Kernels on the Hyperbolic Surface

Formalizes Section 4.2 of Buhmann and Xu, *Positive definite functions on a regular domain*
(`arXiv:2204.05696v3`, `main.tex`), under standard
Lean axioms: the hyperbolic surface ${}_\varrho\mathbb{X}_0^{d+1}$, its upper and lower sheets
${}_\varrho\mathbb{X}_{0,\pm}^{d+1}$ (including the apex at $\varrho = 0$), geodesic distance and
distance-preserving bijections to the closed upper hemisphere $\mathbb{S}^d_{d+1,+}$ and unit ball
$\mathbb{B}^d$, positive-definite and strictly positive-definite characterizations
$\Phi({}_\varrho\mathbb{X}_{0,\pm}^{d+1})$ and $\mathrm{S}\Phi({}_\varrho\mathbb{X}_{0,\pm}^{d+1})$,
$t$-even Chebyshev orthogonal polynomials $\mathcal{V}_n^E({}_\varrho\mathbb{X}_0^{d+1})$, Lebesgue
pushforward weight correspondence, the repaired reproducing kernel addition formula, and the errata
counterexamples.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2204.05696»`:

* `hyperbolicSurface`, `upperHyperbolicSurface`, `lowerHyperbolicSurface`,
  `openUpperHyperbolicSurface`, `openLowerHyperbolicSurface`, `apex_mem_hyperbolicSurface`,
  `apex_notMem_paperSignPos`, `apex_notMem_paperSignNeg`.
* `hyperbolicSurfaceCosDist`, `hyperbolicSurfaceDist`, `hyperbolicSurfaceToBall`,
  `upperHyperbolicSurfaceEquivUnitBall`, `lowerHyperbolicSurfaceEquivUnitBall`,
  `upperHyperbolicSurfaceEquivUpperHemisphere`, `lowerHyperbolicSurfaceEquivUpperHemisphere`,
  `openUpperHyperbolicSurfaceEquivOpenUnitBall`, `openLowerHyperbolicSurfaceEquivOpenUnitBall`.
* `isPosDefOnDomain_upperHyperbolicSurface_of_gegenbauerCoeff_nonneg`,
  `isPosDefOnDomain_lowerHyperbolicSurface_of_gegenbauerCoeff_nonneg`,
  `isPosDefOnDistDomain_upperHyperbolicSurface_of_gegenbauerCoeff_nonneg`,
  `isPosDefOnDomain_upperHyperbolicSurface_iff_of_even`,
  `isPosDefOnDomain_lowerHyperbolicSurface_iff_of_even`,
  `isPosDefOnDomain_upperHyperbolicSurface_hemisphereCounterexampleFn`,
  `not_isStrictlyPosDefOnDomain_cosh_upperHyperbolicSurface`,
  `isStrictlyPosDefOnDomain_openUpperHyperbolicSurface_iff`,
  `isStrictlyPosDefOnDomain_openLowerHyperbolicSurface_iff`,
  `isStrictlyPosDefOnDomain_upperHyperbolicSurface_iff`,
  `isStrictlyPosDefOnDomain_lowerHyperbolicSurface_iff`,
  `isStrictlyPosDefOnDistDomain_upperHyperbolicSurface_iff`.
* `hyperbolicSurfaceChebyshevWeight`, `paperHyperbolicSurfaceWeight_neg_radicand_witness`,
  `hyperbolicSurfaceChebyshevWeight_eq_unitBallChebyshevWeight`,
  `hyperbolicSurfaceChebyshevMeasure`, `map_fst_hyperbolicSurfaceChebyshevMeasure`,
  `hyperbolicSurfaceEvenPolySubmodule`, `hyperbolicSurfaceEvenOrthoPolySubmodule`,
  `hyperbolicSurfaceEvenKernelPlus`, `hyperbolicSurfaceEvenKernelMinus`,
  `hyperbolicSurfaceEvenReprodKernel`, `isReproducingKernelOn_hyperbolicSurfaceEvenReprodKernel`,
  `integral_hyperbolicSurfaceEvenKernelPlus_mul_eq`,
  `integral_hyperbolicSurfaceEvenKernelMinus_mul_eq`,
  `hyperbolicSurfaceEvenKernelPlus_one_notMem_polySubmodule`,
  `hyperbolicSurface_paperSignKernel_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:2204.05696v3`), Section 4.2, Eq. (4.3), Theorem 4.2, and Eq. (4.4) (see
  `README.md` for formalization notes).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix MvPolynomial Nat Polynomial RealInnerProductSpace Topology

namespace Papers.arxiv_2204_05696

open InnerProductSpace Matrix MeasureTheory

section HyperbolicSurfaceGeometry

/-- The hyperbolic surface ${}_\varrho\mathbb{X}_0^{d+1} = \{(x, t) \in \mathbb{R}^d \times
\mathbb{R} : \|x\|^2 = t^2 - \varrho^2,\ \varrho \le |t| \le \sqrt{1 + \varrho^2}\}$. -/
@[expose] def hyperbolicSurface (d : ℕ) (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p | ‖p.1‖ = Real.sqrt (p.2 ^ 2 - ρ ^ 2) ∧ ρ ≤ |p.2| ∧ |p.2| ≤ Real.sqrt (1 + ρ ^ 2)}

theorem hyperbolicSurface_def (d : ℕ) (ρ : ℝ) :
    hyperbolicSurface d ρ =
      {p : EuclideanSpace ℝ (Fin d) × ℝ |
        ‖p.1‖ = Real.sqrt (p.2 ^ 2 - ρ ^ 2) ∧ ρ ≤ |p.2| ∧ |p.2| ≤ Real.sqrt (1 + ρ ^ 2)} := by rfl

@[simp, grind =]
theorem mem_hyperbolicSurface {d : ℕ} {ρ : ℝ} {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ hyperbolicSurface d ρ ↔
      ‖p.1‖ = Real.sqrt (p.2 ^ 2 - ρ ^ 2) ∧ ρ ≤ |p.2| ∧ |p.2| ≤ Real.sqrt (1 + ρ ^ 2) := by rfl

private lemma hyperbolicSurface_norm_sq {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {p : hyperbolicSurface d ρ} : ‖p.1.1‖ ^ 2 = p.1.2 ^ 2 - ρ ^ 2 := by
  have hp := p.2
  have hnonneg : 0 ≤ p.1.2 ^ 2 - ρ ^ 2 := by
    have h1 : ρ ^ 2 ≤ |p.1.2| ^ 2 := sq_le_sq' (by linarith [abs_nonneg p.1.2]) hp.2.1
    rw [sq_abs] at h1; linarith
  rw [hp.1, Real.sq_sqrt hnonneg]

theorem hyperbolicSurface_norm_le_one {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (p : hyperbolicSurface d ρ) :
    ‖p.1.1‖ ≤ 1 := by
  have hsq : ‖p.1.1‖ ^ 2 ≤ 1 := by
    rw [hyperbolicSurface_norm_sq hρ]
    have hle : p.1.2 ^ 2 ≤ 1 + ρ ^ 2 := by
      have h1 : |p.1.2| ^ 2 ≤ (Real.sqrt (1 + ρ ^ 2)) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg p.1.2, Real.sqrt_nonneg (1 + ρ ^ 2)]) p.2.2.2
      rwa [sq_abs, Real.sq_sqrt (by positivity)] at h1
    linarith
  nlinarith [norm_nonneg p.1.1]

private lemma one_add_sq_sub_sq_nonneg {d : ℕ} {ρ : ℝ} (p : hyperbolicSurface d ρ) :
    0 ≤ 1 + ρ ^ 2 - p.1.2 ^ 2 := by
  have h1 : |p.1.2| ^ 2 ≤ (Real.sqrt (1 + ρ ^ 2)) ^ 2 :=
    sq_le_sq' (by linarith [abs_nonneg p.1.2, Real.sqrt_nonneg (1 + ρ ^ 2)]) p.2.2.2
  rw [sq_abs, Real.sq_sqrt (by positivity)] at h1
  linarith

private lemma one_add_sq_sub_sq_eq_one_sub_norm_sq {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (p : hyperbolicSurface d ρ) :
    1 + ρ ^ 2 - p.1.2 ^ 2 = 1 - ‖p.1.1‖ ^ 2 := by
  rw [hyperbolicSurface_norm_sq hρ]; ring

/-- Closed upper sheet ${}_\varrho\mathbb{X}_{0,+}^{d+1}$ (`0 ≤ t`). -/
@[expose] def upperHyperbolicSurface (d : ℕ) (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p ∈ hyperbolicSurface d ρ | 0 ≤ p.2}

/-- Closed lower sheet ${}_\varrho\mathbb{X}_{0,-}^{d+1}$ (`t ≤ 0`). -/
@[expose] def lowerHyperbolicSurface (d : ℕ) (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p ∈ hyperbolicSurface d ρ | p.2 ≤ 0}

/-- Open upper sheet $\mathring{\mathbb{X}}_{0,+}^{d+1}$ (`0 ≤ t ∧ t < √(1 + ρ²)`). -/
@[expose] def openUpperHyperbolicSurface (d : ℕ) (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p ∈ upperHyperbolicSurface d ρ | p.2 < Real.sqrt (1 + ρ ^ 2)}

/-- Open lower sheet $\mathring{\mathbb{X}}_{0,-}^{d+1}$ (`t ≤ 0 ∧ -√(1 + ρ²) < t`). -/
@[expose] def openLowerHyperbolicSurface (d : ℕ) (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p ∈ lowerHyperbolicSurface d ρ | -Real.sqrt (1 + ρ ^ 2) < p.2}

@[simp, grind =]
theorem mem_upperHyperbolicSurface {d : ℕ} {ρ : ℝ} {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ upperHyperbolicSurface d ρ ↔ p ∈ hyperbolicSurface d ρ ∧ 0 ≤ p.2 := by rfl

@[simp, grind =]
theorem mem_lowerHyperbolicSurface {d : ℕ} {ρ : ℝ} {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ lowerHyperbolicSurface d ρ ↔ p ∈ hyperbolicSurface d ρ ∧ p.2 ≤ 0 := by rfl

@[simp, grind =]
theorem mem_openUpperHyperbolicSurface {d : ℕ} {ρ : ℝ} {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ openUpperHyperbolicSurface d ρ ↔
      p ∈ upperHyperbolicSurface d ρ ∧ p.2 < Real.sqrt (1 + ρ ^ 2) := by rfl

@[simp, grind =]
theorem mem_openLowerHyperbolicSurface {d : ℕ} {ρ : ℝ} {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ openLowerHyperbolicSurface d ρ ↔
      p ∈ lowerHyperbolicSurface d ρ ∧ -Real.sqrt (1 + ρ ^ 2) < p.2 := by rfl

/-- At `ρ = 0`, the apex `(0, 0)` belongs to `hyperbolicSurface d 0`, `upperHyperbolicSurface d 0`,
and `lowerHyperbolicSurface d 0`. -/
theorem apex_mem_hyperbolicSurface (d : ℕ) :
    ((0 : EuclideanSpace ℝ (Fin d)), (0 : ℝ)) ∈ hyperbolicSurface d 0 ∧
      ((0 : EuclideanSpace ℝ (Fin d)), (0 : ℝ)) ∈ upperHyperbolicSurface d 0 ∧
      ((0 : EuclideanSpace ℝ (Fin d)), (0 : ℝ)) ∈ lowerHyperbolicSurface d 0 := by
  refine ⟨⟨by simp, by simp, by simp⟩, ⟨⟨by simp, by simp, by simp⟩, le_rfl⟩,
    ⟨⟨by simp, by simp, by simp⟩, le_rfl⟩⟩

theorem apex_notMem_paperSignPos (d : ℕ) :
    ¬ (((0 : EuclideanSpace ℝ (Fin d)), (0 : ℝ)) ∈ hyperbolicSurface d 0 ∧ Real.sign 0 = 1) := by
  simp

theorem apex_notMem_paperSignNeg (d : ℕ) :
    ¬ (((0 : EuclideanSpace ℝ (Fin d)), (0 : ℝ)) ∈ hyperbolicSurface d 0 ∧ Real.sign 0 = -1) := by
  simp

/-- Cosine-distance kernel on ${}_\varrho\mathbb{X}_0^{d+1}$:
$\langle x, y \rangle + \sqrt{1 + \varrho^2 - t^2}\sqrt{1 + \varrho^2 - s^2}$. -/
def hyperbolicSurfaceCosDist (d : ℕ) (ρ : ℝ) (p q : hyperbolicSurface d ρ) : ℝ :=
  ⟪p.1.1, q.1.1⟫ + Real.sqrt (1 + ρ ^ 2 - p.1.2 ^ 2) * Real.sqrt (1 + ρ ^ 2 - q.1.2 ^ 2)

theorem hyperbolicSurfaceCosDist_def (d : ℕ) (ρ : ℝ) (p q : hyperbolicSurface d ρ) :
    hyperbolicSurfaceCosDist d ρ p q =
      ⟪p.1.1, q.1.1⟫ + Real.sqrt (1 + ρ ^ 2 - p.1.2 ^ 2) * Real.sqrt (1 + ρ ^ 2 - q.1.2 ^ 2) := by
  rfl

@[simp, grind =]
theorem hyperbolicSurfaceCosDist_apply (d : ℕ) (ρ : ℝ) (p q : hyperbolicSurface d ρ) :
    hyperbolicSurfaceCosDist d ρ p q =
      ⟪p.1.1, q.1.1⟫ + Real.sqrt (1 + ρ ^ 2 - p.1.2 ^ 2) * Real.sqrt (1 + ρ ^ 2 - q.1.2 ^ 2) := by
  rfl

/-- Geodesic distance $\mathsf{d}_{\mathbb{X}_0}^\varrho((x, t), (y, s)) = \arccos(\dots)$ on
${}_\varrho\mathbb{X}_0^{d+1}$. -/
def hyperbolicSurfaceDist (d : ℕ) (ρ : ℝ) (p q : hyperbolicSurface d ρ) : ℝ :=
  Real.arccos (hyperbolicSurfaceCosDist d ρ p q)

theorem hyperbolicSurfaceDist_def (d : ℕ) (ρ : ℝ) (p q : hyperbolicSurface d ρ) :
    hyperbolicSurfaceDist d ρ p q = Real.arccos (hyperbolicSurfaceCosDist d ρ p q) := by rfl

@[simp, grind =]
theorem hyperbolicSurfaceDist_apply (d : ℕ) (ρ : ℝ) (p q : hyperbolicSurface d ρ) :
    hyperbolicSurfaceDist d ρ p q = Real.arccos (hyperbolicSurfaceCosDist d ρ p q) := by rfl

theorem hyperbolicSurfaceCosDist_symm (d : ℕ) (ρ : ℝ) (p q : hyperbolicSurface d ρ) :
    hyperbolicSurfaceCosDist d ρ p q = hyperbolicSurfaceCosDist d ρ q p := by
  rw [hyperbolicSurfaceCosDist_def, hyperbolicSurfaceCosDist_def, real_inner_comm, mul_comm]

/-- Spatial projection $(x, t) \mapsto x \in \mathbb{B}^d$. -/
def hyperbolicSurfaceToBall (d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (p : hyperbolicSurface d ρ) :
    closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨p.1.1, mem_closedBall_zero_iff.mpr (hyperbolicSurface_norm_le_one hρ p)⟩

@[simp, grind =]
theorem coe_hyperbolicSurfaceToBall (d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (p : hyperbolicSurface d ρ) :
    (hyperbolicSurfaceToBall d hρ p : EuclideanSpace ℝ (Fin d)) = p.1.1 := by rfl

theorem continuous_hyperbolicSurfaceToBall (d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Continuous (hyperbolicSurfaceToBall d hρ) :=
  (continuous_fst.comp continuous_subtype_val).subtype_mk _

/-- `hyperbolicSurfaceCosDist d ρ p q` equals `unitBallCosDist d` of spatial projections. -/
theorem hyperbolicSurfaceCosDist_eq_unitBallCosDist (d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (p q : hyperbolicSurface d ρ) :
    hyperbolicSurfaceCosDist d ρ p q =
      unitBallCosDist d (hyperbolicSurfaceToBall d hρ p) (hyperbolicSurfaceToBall d hρ q) := by
  rw [hyperbolicSurfaceCosDist_def, unitBallCosDist_def, coe_hyperbolicSurfaceToBall,
    coe_hyperbolicSurfaceToBall, one_add_sq_sub_sq_eq_one_sub_norm_sq hρ,
    one_add_sq_sub_sq_eq_one_sub_norm_sq hρ]

theorem hyperbolicSurfaceCosDist_mem_Icc (d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (p q : hyperbolicSurface d ρ) : hyperbolicSurfaceCosDist d ρ p q ∈ Icc (-1 : ℝ) 1 := by
  rw [hyperbolicSurfaceCosDist_eq_unitBallCosDist d hρ]
  exact unitBallCosDist_mem_Icc d _ _

theorem ballLiftHyperbolic_mem {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (s : ℝ) (hs : s ^ 2 = 1) (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ((x : EuclideanSpace ℝ (Fin d)), s * Real.sqrt (‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2 + ρ ^ 2)) ∈
      hyperbolicSurface d ρ := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
  have hx0 : 0 ≤ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2 + ρ ^ 2 := by positivity
  have ht2 : (s * Real.sqrt (‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2 + ρ ^ 2)) ^ 2 =
      ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2 + ρ ^ 2 := by
    rw [mul_pow, hs, one_mul, Real.sq_sqrt hx0]
  have hs1 : |s| = 1 := by
    have h1 : |s| ^ 2 = 1 := by rw [sq_abs, hs]
    nlinarith [abs_nonneg s]
  have habs : |s * Real.sqrt (‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2 + ρ ^ 2)| =
      Real.sqrt (‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2 + ρ ^ 2) := by
    rw [abs_mul, hs1, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨?_, ?_, ?_⟩
  · rw [ht2, add_sub_cancel_right, Real.sqrt_sq (norm_nonneg _)]
  · rw [habs]
    calc ρ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq hρ).symm
      _ ≤ Real.sqrt (‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2 + ρ ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖(x : EuclideanSpace ℝ (Fin d))‖])
  · rw [habs]
    exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin d))])

/-- Distance-preserving bijection ${}_\varrho\mathbb{X}_{0,+}^{d+1} \simeq \mathbb{B}^d$. -/
def upperHyperbolicSurfaceEquivUnitBall {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    upperHyperbolicSurface d ρ ≃ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 where
  toFun p := hyperbolicSurfaceToBall d hρ ⟨p.1, p.2.1⟩
  invFun x := ⟨((x : EuclideanSpace ℝ (Fin d)),
      Real.sqrt (‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2 + ρ ^ 2)),
    ⟨by simpa only [one_mul] using ballLiftHyperbolic_mem hρ 1 (by norm_num) x,
      Real.sqrt_nonneg _⟩⟩
  left_inv p := Subtype.ext (Prod.ext rfl (by
    change Real.sqrt (‖p.1.1‖ ^ 2 + ρ ^ 2) = p.1.2
    have hsq : ‖p.1.1‖ ^ 2 = p.1.2 ^ 2 - ρ ^ 2 :=
      hyperbolicSurface_norm_sq hρ (p := ⟨p.1, p.2.1⟩)
    rw [hsq, sub_add_cancel, Real.sqrt_sq p.2.2]))
  right_inv x := rfl

/-- Distance-preserving bijection ${}_\varrho\mathbb{X}_{0,-}^{d+1} \simeq \mathbb{B}^d$. -/
def lowerHyperbolicSurfaceEquivUnitBall {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    lowerHyperbolicSurface d ρ ≃ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 where
  toFun p := hyperbolicSurfaceToBall d hρ ⟨p.1, p.2.1⟩
  invFun x := ⟨((x : EuclideanSpace ℝ (Fin d)),
      -Real.sqrt (‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2 + ρ ^ 2)),
    ⟨by simpa only [neg_one_mul] using ballLiftHyperbolic_mem hρ (-1) (by norm_num) x,
      neg_nonpos.mpr (Real.sqrt_nonneg _)⟩⟩
  left_inv p := Subtype.ext (Prod.ext rfl (by
    change -Real.sqrt (‖p.1.1‖ ^ 2 + ρ ^ 2) = p.1.2
    have hsq : ‖p.1.1‖ ^ 2 = p.1.2 ^ 2 - ρ ^ 2 :=
      hyperbolicSurface_norm_sq hρ (p := ⟨p.1, p.2.1⟩)
    rw [hsq, sub_add_cancel, Real.sqrt_sq_eq_abs, abs_of_nonpos p.2.2, neg_neg]))
  right_inv x := rfl

/-- Distance-preserving bijection ${}_\varrho\mathbb{X}_{0,+}^{d+1} \simeq \mathbb{S}^d_{d+1,+}$.
-/
def upperHyperbolicSurfaceEquivUpperHemisphere {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    upperHyperbolicSurface d ρ ≃ sphereQuadrant d (d + 1) :=
  (upperHyperbolicSurfaceEquivUnitBall hρ).trans (unitBallEquivUpperHemisphere d)

/-- Distance-preserving bijection ${}_\varrho\mathbb{X}_{0,-}^{d+1} \simeq \mathbb{S}^d_{d+1,+}$.
-/
def lowerHyperbolicSurfaceEquivUpperHemisphere {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    lowerHyperbolicSurface d ρ ≃ sphereQuadrant d (d + 1) :=
  (lowerHyperbolicSurfaceEquivUnitBall hρ).trans (unitBallEquivUpperHemisphere d)

theorem cosDist_upperHyperbolicSurfaceEquivUnitBall {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (p q : upperHyperbolicSurface d ρ) :
    unitBallCosDist d (upperHyperbolicSurfaceEquivUnitBall hρ p)
        (upperHyperbolicSurfaceEquivUnitBall hρ q) =
      hyperbolicSurfaceCosDist d ρ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩ :=
  (hyperbolicSurfaceCosDist_eq_unitBallCosDist d hρ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩).symm

theorem cosDist_lowerHyperbolicSurfaceEquivUnitBall {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (p q : lowerHyperbolicSurface d ρ) :
    unitBallCosDist d (lowerHyperbolicSurfaceEquivUnitBall hρ p)
        (lowerHyperbolicSurfaceEquivUnitBall hρ q) =
      hyperbolicSurfaceCosDist d ρ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩ :=
  (hyperbolicSurfaceCosDist_eq_unitBallCosDist d hρ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩).symm

theorem inner_upperHyperbolicSurfaceEquivUpperHemisphere {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (p q : upperHyperbolicSurface d ρ) :
    ⟪((upperHyperbolicSurfaceEquivUpperHemisphere hρ p).1 : EuclideanSpace ℝ (Fin (d + 1))),
        ((upperHyperbolicSurfaceEquivUpperHemisphere hρ q).1 : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
      hyperbolicSurfaceCosDist d ρ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩ := by
  dsimp only [upperHyperbolicSurfaceEquivUpperHemisphere, Equiv.trans_apply]
  rw [inner_unitBallEquivUpperHemisphere, cosDist_upperHyperbolicSurfaceEquivUnitBall]

theorem inner_lowerHyperbolicSurfaceEquivUpperHemisphere {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (p q : lowerHyperbolicSurface d ρ) :
    ⟪((lowerHyperbolicSurfaceEquivUpperHemisphere hρ p).1 : EuclideanSpace ℝ (Fin (d + 1))),
        ((lowerHyperbolicSurfaceEquivUpperHemisphere hρ q).1 : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
      hyperbolicSurfaceCosDist d ρ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩ := by
  dsimp only [lowerHyperbolicSurfaceEquivUpperHemisphere, Equiv.trans_apply]
  rw [inner_unitBallEquivUpperHemisphere, cosDist_lowerHyperbolicSurfaceEquivUnitBall]

/-- Open-sheet equivalence $\mathring{\mathbb{X}}_{0,+}^{d+1} \simeq \mathring{\mathbb{B}}^d$. -/
def openUpperHyperbolicSurfaceEquivOpenUnitBall {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    openUpperHyperbolicSurface d ρ ≃ ball (0 : EuclideanSpace ℝ (Fin d)) 1 where
  toFun p := ⟨p.1.1, mem_ball_zero_iff.mpr (by
    have hsq : ‖p.1.1‖ ^ 2 < 1 := by
      rw [hyperbolicSurface_norm_sq hρ (p := ⟨p.1, p.2.1.1⟩)]
      have hpos : 0 ≤ p.1.2 := p.2.1.2
      have hsqpos : 0 < Real.sqrt (1 + ρ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hlt : p.1.2 ^ 2 < (Real.sqrt (1 + ρ ^ 2)) ^ 2 :=
        sq_lt_sq' (by linarith) p.2.2
      rw [Real.sq_sqrt (by positivity)] at hlt; linarith
    nlinarith [norm_nonneg p.1.1])⟩
  invFun x := ⟨((x : EuclideanSpace ℝ (Fin d)),
      Real.sqrt (‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2 + ρ ^ 2)),
    ⟨⟨by simpa only [one_mul] using
          ballLiftHyperbolic_mem hρ 1 (by norm_num) ⟨x.1, ball_subset_closedBall x.2⟩,
        Real.sqrt_nonneg _⟩,
      Real.sqrt_lt_sqrt (by positivity)
        (by nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin d)), mem_ball_zero_iff.mp x.2])⟩⟩
  left_inv p := Subtype.ext (Prod.ext rfl (by
    change Real.sqrt (‖p.1.1‖ ^ 2 + ρ ^ 2) = p.1.2
    rw [hyperbolicSurface_norm_sq hρ (p := ⟨p.1, p.2.1.1⟩), sub_add_cancel, Real.sqrt_sq p.2.1.2]))
  right_inv x := Subtype.ext rfl

/-- Open-sheet equivalence $\mathring{\mathbb{X}}_{0,-}^{d+1} \simeq \mathring{\mathbb{B}}^d$. -/
def openLowerHyperbolicSurfaceEquivOpenUnitBall {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    openLowerHyperbolicSurface d ρ ≃ ball (0 : EuclideanSpace ℝ (Fin d)) 1 where
  toFun p := ⟨p.1.1, mem_ball_zero_iff.mpr (by
    have hsq : ‖p.1.1‖ ^ 2 < 1 := by
      rw [hyperbolicSurface_norm_sq hρ (p := ⟨p.1, p.2.1.1⟩)]
      have hneg : p.1.2 ≤ 0 := p.2.1.2
      have hsqpos : 0 < Real.sqrt (1 + ρ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hlt : p.1.2 ^ 2 < (Real.sqrt (1 + ρ ^ 2)) ^ 2 :=
        sq_lt_sq' p.2.2 (by linarith)
      rw [Real.sq_sqrt (by positivity)] at hlt; linarith
    nlinarith [norm_nonneg p.1.1])⟩
  invFun x := ⟨((x : EuclideanSpace ℝ (Fin d)),
      -Real.sqrt (‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2 + ρ ^ 2)),
    ⟨⟨by simpa only [neg_one_mul] using
          ballLiftHyperbolic_mem hρ (-1) (by norm_num) ⟨x.1, ball_subset_closedBall x.2⟩,
        neg_nonpos.mpr (Real.sqrt_nonneg _)⟩,
      neg_lt_neg (Real.sqrt_lt_sqrt (by positivity)
        (by nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin d)), mem_ball_zero_iff.mp x.2]))⟩⟩
  left_inv p := Subtype.ext (Prod.ext rfl (by
    change -Real.sqrt (‖p.1.1‖ ^ 2 + ρ ^ 2) = p.1.2
    rw [hyperbolicSurface_norm_sq hρ (p := ⟨p.1, p.2.1.1⟩), sub_add_cancel, Real.sqrt_sq_eq_abs,
      abs_of_nonpos p.2.1.2, neg_neg]))
  right_inv x := Subtype.ext rfl

theorem cosDist_openUpperHyperbolicSurfaceEquivOpenUnitBall {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (p q : openUpperHyperbolicSurface d ρ) :
    unitBallCosDist d ⟨(openUpperHyperbolicSurfaceEquivOpenUnitBall hρ p).1,
        ball_subset_closedBall (openUpperHyperbolicSurfaceEquivOpenUnitBall hρ p).2⟩
      ⟨(openUpperHyperbolicSurfaceEquivOpenUnitBall hρ q).1,
        ball_subset_closedBall (openUpperHyperbolicSurfaceEquivOpenUnitBall hρ q).2⟩ =
      hyperbolicSurfaceCosDist d ρ ⟨p.1, p.2.1.1⟩ ⟨q.1, q.2.1.1⟩ :=
  (hyperbolicSurfaceCosDist_eq_unitBallCosDist d hρ ⟨p.1, p.2.1.1⟩ ⟨q.1, q.2.1.1⟩).symm

theorem cosDist_openLowerHyperbolicSurfaceEquivOpenUnitBall {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (p q : openLowerHyperbolicSurface d ρ) :
    unitBallCosDist d ⟨(openLowerHyperbolicSurfaceEquivOpenUnitBall hρ p).1,
        ball_subset_closedBall (openLowerHyperbolicSurfaceEquivOpenUnitBall hρ p).2⟩
      ⟨(openLowerHyperbolicSurfaceEquivOpenUnitBall hρ q).1,
        ball_subset_closedBall (openLowerHyperbolicSurfaceEquivOpenUnitBall hρ q).2⟩ =
      hyperbolicSurfaceCosDist d ρ ⟨p.1, p.2.1.1⟩ ⟨q.1, q.2.1.1⟩ :=
  (hyperbolicSurfaceCosDist_eq_unitBallCosDist d hρ ⟨p.1, p.2.1.1⟩ ⟨q.1, q.2.1.1⟩).symm

end HyperbolicSurfaceGeometry

/-! ### Section 4.2(b): Positive Definite Functions on ${}_\varrho\mathbb{X}_{0,\pm}^{d+1}$ -/

section HyperbolicSurfacePDF

theorem isPosDefOnDomain_upperHyperbolicSurface_iff_unitBall {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (f : ℝ → ℝ) :
    IsPosDefOnDomain (fun p q : upperHyperbolicSurface d ρ ↦
        hyperbolicSurfaceCosDist d ρ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f ↔
      IsPosDefOnDomain (unitBallCosDist d) f :=
  isPosDefOnDomain_congr_equiv (upperHyperbolicSurfaceEquivUnitBall hρ)
    (cosDist_upperHyperbolicSurfaceEquivUnitBall hρ) f

theorem isPosDefOnDomain_lowerHyperbolicSurface_iff_unitBall {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (f : ℝ → ℝ) :
    IsPosDefOnDomain (fun p q : lowerHyperbolicSurface d ρ ↦
        hyperbolicSurfaceCosDist d ρ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f ↔
      IsPosDefOnDomain (unitBallCosDist d) f :=
  isPosDefOnDomain_congr_equiv (lowerHyperbolicSurfaceEquivUnitBall hρ)
    (cosDist_lowerHyperbolicSurfaceEquivUnitBall hρ) f

theorem isPosDefOnDomain_upperHyperbolicSurface_of_gegenbauerCoeff_nonneg {d : ℕ} (hd : 2 ≤ d)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsPosDefOnDomain (fun p q : upperHyperbolicSurface d ρ ↦
      hyperbolicSurfaceCosDist d ρ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f :=
  (isPosDefOnDomain_upperHyperbolicSurface_iff_unitBall hρ f).mpr
    (isPosDefOnDomain_unitBall_of_gegenbauerCoeff_nonneg hd hf hnn)

theorem isPosDefOnDomain_lowerHyperbolicSurface_of_gegenbauerCoeff_nonneg {d : ℕ} (hd : 2 ≤ d)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsPosDefOnDomain (fun p q : lowerHyperbolicSurface d ρ ↦
      hyperbolicSurfaceCosDist d ρ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f :=
  (isPosDefOnDomain_lowerHyperbolicSurface_iff_unitBall hρ f).mpr
    (isPosDefOnDomain_unitBall_of_gegenbauerCoeff_nonneg hd hf hnn)

theorem isPosDefOnDistDomain_upperHyperbolicSurface_of_gegenbauerCoeff_nonneg {d : ℕ}
    (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsPosDefOnDistDomain (fun p q : upperHyperbolicSurface d ρ ↦
      hyperbolicSurfaceDist d ρ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f :=
  (isPosDefOnDistDomain_iff_of_eq_arccos
    (cosDist := fun p q : upperHyperbolicSurface d ρ ↦
      hyperbolicSurfaceCosDist d ρ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩)
    (fun p q ↦ hyperbolicSurfaceCosDist_mem_Icc d hρ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩)
    (fun p q ↦ hyperbolicSurfaceDist_def d ρ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f).mpr
    (isPosDefOnDomain_upperHyperbolicSurface_of_gegenbauerCoeff_nonneg hd hρ hf hnn)

theorem isPosDefOnDomain_upperHyperbolicSurface_iff_of_even {d : ℕ} (hd : 2 ≤ d)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (heven : ∀ t ∈ Icc (-1 : ℝ) 1, f (-t) = f t) :
    IsPosDefOnDomain (fun p q : upperHyperbolicSurface d ρ ↦
        hyperbolicSurfaceCosDist d ρ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f ↔
      ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n := by
  rw [isPosDefOnDomain_upperHyperbolicSurface_iff_unitBall hρ,
    isPosDefOnDomain_unitBall_iff_of_even hd hf heven]

theorem isPosDefOnDomain_lowerHyperbolicSurface_iff_of_even {d : ℕ} (hd : 2 ≤ d)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (heven : ∀ t ∈ Icc (-1 : ℝ) 1, f (-t) = f t) :
    IsPosDefOnDomain (fun p q : lowerHyperbolicSurface d ρ ↦
        hyperbolicSurfaceCosDist d ρ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f ↔
      ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n := by
  rw [isPosDefOnDomain_lowerHyperbolicSurface_iff_unitBall hρ,
    isPosDefOnDomain_unitBall_iff_of_even hd hf heven]

/-- **Counterexample to unguarded PDF necessity on ${}_\varrho\mathbb{X}_{0,\pm}^3$**. -/
theorem isPosDefOnDomain_upperHyperbolicSurface_hemisphereCounterexampleFn {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsPosDefOnDomain (fun p q : upperHyperbolicSurface 2 ρ ↦
        hyperbolicSurfaceCosDist 2 ρ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) hemisphereCounterexampleFn ∧
      Polynomial.gegenbauerCoeff (1 / 2) hemisphereCounterexampleFn 0 = -1 / 100 :=
  ⟨(isPosDefOnDomain_upperHyperbolicSurface_iff_unitBall hρ hemisphereCounterexampleFn).mpr
      isPosDefOnDomain_unitBall_hemisphereCounterexampleFn.1,
    gegenbauerCoeff_hemisphereCounterexampleFn_zero⟩

/-- **Counterexample to closed-sheet strict positive definiteness on
${}_\varrho\mathbb{X}_{0,\pm}^{d+1}$** (`2 ≤ d`). -/
theorem not_isStrictlyPosDefOnDomain_cosh_upperHyperbolicSurface {d : ℕ} (hd : 2 ≤ d)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsPosDefOnDomain (fun p q : upperHyperbolicSurface d ρ ↦
        hyperbolicSurfaceCosDist d ρ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) Real.cosh ∧
      {n : ℕ | 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) Real.cosh n}.Infinite ∧
      ¬ IsStrictlyPosDefOnDomain (fun p q : upperHyperbolicSurface d ρ ↦
        hyperbolicSurfaceCosDist d ρ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) Real.cosh := by
  obtain ⟨hpd, hinf, hnot⟩ := not_isStrictlyPosDefOnDomain_cosh_unitBall hd
  refine ⟨(isPosDefOnDomain_upperHyperbolicSurface_iff_unitBall hρ Real.cosh).mpr hpd, hinf, ?_⟩
  exact mt (isStrictlyPosDefOnDomain_congr_equiv (upperHyperbolicSurfaceEquivUnitBall hρ)
    (cosDist_upperHyperbolicSurfaceEquivUnitBall hρ) Real.cosh).mp hnot

/-- **Repaired strict positive definiteness on $\mathring{\mathbb{X}}_{0,+}^{d+1}$ (`2 ≤ d`)**. -/
theorem isStrictlyPosDefOnDomain_openUpperHyperbolicSurface_iff {d : ℕ} (hd : 2 ≤ d)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsStrictlyPosDefOnDomain (fun p q : openUpperHyperbolicSurface d ρ ↦
        hyperbolicSurfaceCosDist d ρ ⟨p.1, p.2.1.1⟩ ⟨q.1, q.2.1.1⟩) f ↔
      {n : ℕ | 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite := by
  refine (isStrictlyPosDefOnDomain_congr_equiv
    (cosDist₂ := fun x y : ball (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      unitBallCosDist d ⟨x.1, ball_subset_closedBall x.2⟩ ⟨y.1, ball_subset_closedBall y.2⟩)
    (openUpperHyperbolicSurfaceEquivOpenUnitBall hρ)
    (cosDist_openUpperHyperbolicSurfaceEquivOpenUnitBall hρ) f).trans ?_
  exact isStrictlyPosDefOnDomain_openUnitBall_iff hd hf hnn

/-- **Repaired strict positive definiteness on $\mathring{\mathbb{X}}_{0,-}^{d+1}$ (`2 ≤ d`)**. -/
theorem isStrictlyPosDefOnDomain_openLowerHyperbolicSurface_iff {d : ℕ} (hd : 2 ≤ d)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsStrictlyPosDefOnDomain (fun p q : openLowerHyperbolicSurface d ρ ↦
        hyperbolicSurfaceCosDist d ρ ⟨p.1, p.2.1.1⟩ ⟨q.1, q.2.1.1⟩) f ↔
      {n : ℕ | 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite := by
  refine (isStrictlyPosDefOnDomain_congr_equiv
    (cosDist₂ := fun x y : ball (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      unitBallCosDist d ⟨x.1, ball_subset_closedBall x.2⟩ ⟨y.1, ball_subset_closedBall y.2⟩)
    (openLowerHyperbolicSurfaceEquivOpenUnitBall hρ)
    (cosDist_openLowerHyperbolicSurfaceEquivOpenUnitBall hρ) f).trans ?_
  exact isStrictlyPosDefOnDomain_openUnitBall_iff hd hf hnn

/-- **Repaired strict positive definiteness on ${}_\varrho\mathbb{X}_{0,+}^{d+1}$ (`2 ≤ d`)**. -/
theorem isStrictlyPosDefOnDomain_upperHyperbolicSurface_iff {d : ℕ} (hd : 2 ≤ d)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsStrictlyPosDefOnDomain (fun p q : upperHyperbolicSurface d ρ ↦
        hyperbolicSurfaceCosDist d ρ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f ↔
      {n : ℕ | Even n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite ∧
        {n : ℕ | Odd n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite := by
  rw [isStrictlyPosDefOnDomain_congr_equiv (upperHyperbolicSurfaceEquivUnitBall hρ)
    (cosDist_upperHyperbolicSurfaceEquivUnitBall hρ) f]
  exact isStrictlyPosDefOnDomain_unitBall_iff hd hf hnn

/-- **Repaired strict positive definiteness on ${}_\varrho\mathbb{X}_{0,-}^{d+1}$ (`2 ≤ d`)**. -/
theorem isStrictlyPosDefOnDomain_lowerHyperbolicSurface_iff {d : ℕ} (hd : 2 ≤ d)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsStrictlyPosDefOnDomain (fun p q : lowerHyperbolicSurface d ρ ↦
        hyperbolicSurfaceCosDist d ρ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f ↔
      {n : ℕ | Even n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite ∧
        {n : ℕ | Odd n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite := by
  rw [isStrictlyPosDefOnDomain_congr_equiv (lowerHyperbolicSurfaceEquivUnitBall hρ)
    (cosDist_lowerHyperbolicSurfaceEquivUnitBall hρ) f]
  exact isStrictlyPosDefOnDomain_unitBall_iff hd hf hnn

/-- **Geodesic-distance strict positive definiteness on ${}_\varrho\mathbb{X}_{0,+}^{d+1}$
(`2 ≤ d`)**. -/
theorem isStrictlyPosDefOnDistDomain_upperHyperbolicSurface_iff {d : ℕ} (hd : 2 ≤ d)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsStrictlyPosDefOnDistDomain (fun p q : upperHyperbolicSurface d ρ ↦
        hyperbolicSurfaceDist d ρ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f ↔
      {n : ℕ | Even n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite ∧
        {n : ℕ | Odd n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite := by
  refine (isStrictlyPosDefOnDistDomain_iff_of_eq_arccos
    (cosDist := fun p q : upperHyperbolicSurface d ρ ↦
      hyperbolicSurfaceCosDist d ρ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩)
    (fun p q ↦ hyperbolicSurfaceCosDist_mem_Icc d hρ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩)
    (fun p q ↦ hyperbolicSurfaceDist_def d ρ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f).trans ?_
  exact isStrictlyPosDefOnDomain_upperHyperbolicSurface_iff hd hρ hf hnn

end HyperbolicSurfacePDF

/-! ### Section 4.2(c): $t$-Even Orthogonal Polynomials on ${}_\varrho\mathbb{X}_0^{d+1}$ -/

section HyperbolicSurfaceReproducingKernel

/-- Corrected Chebyshev weight on ${}_\varrho\mathbb{X}_0^{d+1}$:
$w_0^\varrho(t) = 1 / \sqrt{1 + \varrho^2 - t^2}$. -/
def hyperbolicSurfaceChebyshevWeight (ρ t : ℝ) : ℝ :=
  1 / Real.sqrt (1 + ρ ^ 2 - t ^ 2)

theorem hyperbolicSurfaceChebyshevWeight_def (ρ t : ℝ) :
    hyperbolicSurfaceChebyshevWeight ρ t = 1 / Real.sqrt (1 + ρ ^ 2 - t ^ 2) := by rfl

@[simp, grind =]
theorem hyperbolicSurfaceChebyshevWeight_apply (ρ t : ℝ) :
    hyperbolicSurfaceChebyshevWeight ρ t = 1 / Real.sqrt (1 + ρ ^ 2 - t ^ 2) := by rfl

/-- Sheet lift $\mathbb{B}^d \to {}_\varrho\mathbb{X}_0^{d+1}$ sending `x` to
`(x, s * √(‖x‖^2 + ρ^2))` for `0 ≤ ρ` and `s^2 = 1`. -/
def ballToHyperbolicBranch {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ℝ) (hs : s ^ 2 = 1)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) : hyperbolicSurface d ρ :=
  ⟨((x : EuclideanSpace ℝ (Fin d)),
      s * Real.sqrt (‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2 + ρ ^ 2)),
    ballLiftHyperbolic_mem hρ s hs x⟩

private lemma continuous_ballToHyperbolicBranch {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ℝ)
    (hs : s ^ 2 = 1) : Continuous (ballToHyperbolicBranch (d := d) hρ s hs) :=
  (continuous_subtype_val.prodMk (continuous_const.mul (Real.continuous_sqrt.comp
    ((continuous_subtype_val.norm.pow 2).add continuous_const)))).subtype_mk _

/-- Normalized symmetric Chebyshev probability measure on ${}_\varrho\mathbb{X}_0^{d+1}$,
averaging the pushforwards of `unitBallChebyshevMeasure d` to the upper and lower sheets. -/
def hyperbolicSurfaceChebyshevMeasure (d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Measure (hyperbolicSurface d ρ) :=
  (1 / 2 : ℝ≥0∞) • ((unitBallChebyshevMeasure d).map (ballToHyperbolicBranch hρ 1 (by norm_num)) +
    (unitBallChebyshevMeasure d).map (ballToHyperbolicBranch hρ (-1) (by norm_num)))

theorem hyperbolicSurfaceChebyshevMeasure_def (d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    hyperbolicSurfaceChebyshevMeasure d hρ =
      (1 / 2 : ℝ≥0∞) •
        ((unitBallChebyshevMeasure d).map (ballToHyperbolicBranch hρ 1 (by norm_num)) +
          (unitBallChebyshevMeasure d).map (ballToHyperbolicBranch hρ (-1) (by norm_num))) := by
  rfl

instance instIsProbabilityMeasureHyperbolicSurfaceChebyshevMeasure (d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsProbabilityMeasure (hyperbolicSurfaceChebyshevMeasure d hρ) where
  measure_univ := by
    rw [hyperbolicSurfaceChebyshevMeasure_def, smul_apply, add_apply,
      Measure.map_apply (continuous_ballToHyperbolicBranch hρ 1 (by norm_num)).measurable
        MeasurableSet.univ,
      Measure.map_apply (continuous_ballToHyperbolicBranch hρ (-1) (by norm_num)).measurable
        MeasurableSet.univ,
      preimage_univ, preimage_univ, measure_univ, smul_eq_mul, one_add_one_eq_two, one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Counterexample witness for the unshifted radicand $1 - t^2$ in $w_0(t) = 1 / \sqrt{1 - t^2}$:
whenever `1 ≤ d` and `0 < ρ`, there exists `p ∈ hyperbolicSurface d ρ` with `1 - p.2 ^ 2 < 0`. -/
theorem paperHyperbolicSurfaceWeight_neg_radicand_witness {d : ℕ} (hd : 1 ≤ d) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ p ∈ hyperbolicSurface d ρ, 1 - p.2 ^ 2 < 0 := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  let t : ℝ := Real.sqrt (1 + ρ ^ 2)
  have ht0 : 0 ≤ 1 + ρ ^ 2 := by positivity
  have ht_sq : t ^ 2 = 1 + ρ ^ 2 := Real.sq_sqrt ht0
  refine ⟨(e₀, t), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [PiLp.norm_single, norm_one, ht_sq, add_sub_cancel_right, Real.sqrt_one]
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    calc ρ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq hρ.le).symm
      _ ≤ Real.sqrt (1 + ρ ^ 2) := Real.sqrt_le_sqrt (by linarith)
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  · rw [ht_sq]; nlinarith [sq_pos_of_pos hρ]

/-- On any point `(x, t) ∈ hyperbolicSurface d ρ` (`0 ≤ ρ`), the corrected hyperbolic-surface
Chebyshev weight $w_0^\varrho(t)$ equals the unit-ball Chebyshev weight $W_0(x)$. -/
theorem hyperbolicSurfaceChebyshevWeight_eq_unitBallChebyshevWeight {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (p : hyperbolicSurface d ρ) :
    hyperbolicSurfaceChebyshevWeight ρ p.1.2 = unitBallChebyshevWeight d p.1.1 := by
  rw [hyperbolicSurfaceChebyshevWeight_apply, unitBallChebyshevWeight_apply,
    one_add_sq_sub_sq_eq_one_sub_norm_sq hρ p]

/-- Under base projection $(x, t) \mapsto x \in \mathbb{B}^d$, `hyperbolicSurfaceChebyshevMeasure`
equals Lebesgue measure on $\mathbb{B}^d$ weighted by
$(2 / \omega_d) w_0^\varrho(\sqrt{\|x\|^2 + \varrho^2})$. -/
theorem map_fst_hyperbolicSurfaceChebyshevMeasure {d : ℕ} (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (hyperbolicSurfaceChebyshevMeasure d hρ).map (fun p ↦ p.1.1) =
      (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).withDensity (fun x ↦
        ENNReal.ofReal ((2 / TauCeti.roundSphereVolume d) *
          hyperbolicSurfaceChebyshevWeight ρ (Real.sqrt (‖x‖ ^ 2 + ρ ^ 2)))) := by
  have hproj_meas : Measurable (fun p : hyperbolicSurface d ρ ↦ p.1.1) :=
    (continuous_fst.comp continuous_subtype_val).measurable
  have hcomp (s : ℝ) (hs : s ^ 2 = 1) :
      (fun p : hyperbolicSurface d ρ ↦ p.1.1) ∘ ballToHyperbolicBranch hρ s hs =
        (Subtype.val : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → _) := rfl
  have hbranch (s : ℝ) (hs : s ^ 2 = 1) :
      ((unitBallChebyshevMeasure d).map (ballToHyperbolicBranch hρ s hs)).map
          (fun p : hyperbolicSurface d ρ ↦ p.1.1) =
        (unitBallChebyshevMeasure d).map Subtype.val := by
    rw [Measure.map_map hproj_meas (continuous_ballToHyperbolicBranch hρ s hs).measurable,
      hcomp s hs]
  have h12 : (1 / 2 : ℝ≥0∞) * (2 : ℝ≥0∞) = 1 := by
    rw [one_div]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  rw [hyperbolicSurfaceChebyshevMeasure_def, Measure.map_smul _ hproj_meas.aemeasurable,
    Measure.map_add _ _ hproj_meas, hbranch 1 (by norm_num), hbranch (-1) (by norm_num),
    ← two_smul ℝ≥0∞ _, smul_smul, h12, one_smul, map_coe_unitBallChebyshevMeasure hd]
  refine withDensity_congr_ae ?_
  filter_upwards with x
  rw [hyperbolicSurfaceChebyshevWeight_apply, unitBallChebyshevWeight_apply]
  have hsq : (Real.sqrt (‖x‖ ^ 2 + ρ ^ 2)) ^ 2 = ‖x‖ ^ 2 + ρ ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [hsq, show 1 + ρ ^ 2 - (‖x‖ ^ 2 + ρ ^ 2) = 1 - ‖x‖ ^ 2 by ring]

instance instCompactSpaceHyperbolicSurface (d : ℕ) (ρ : ℝ) :
    CompactSpace (hyperbolicSurface d ρ) := by
  rw [← isCompact_iff_compactSpace]
  have hclosed : IsClosed (hyperbolicSurface d ρ) := by
    have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ‖p.1‖ - Real.sqrt (p.2 ^ 2 - ρ ^ 2)) :=
      continuous_fst.norm.sub (Real.continuous_sqrt.comp
        ((continuous_snd.pow 2).sub continuous_const))
    have hset : hyperbolicSurface d ρ =
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖p.1‖ - Real.sqrt (p.2 ^ 2 - ρ ^ 2)) ⁻¹' {0} ∩
          {p | ρ ≤ |p.2| ∧ |p.2| ≤ Real.sqrt (1 + ρ ^ 2)} := by
      ext p; simp [hyperbolicSurface, sub_eq_zero]
    rw [hset]
    refine (isClosed_singleton.preimage hc1).inter ?_
    exact (isClosed_le continuous_const continuous_snd.abs).inter
      (isClosed_le continuous_snd.abs continuous_const)
  have hsub : hyperbolicSurface d ρ ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt (1 + ρ ^ 2)) ×ˢ
        Icc (-Real.sqrt (1 + ρ ^ 2)) (Real.sqrt (1 + ρ ^ 2)) := by
    intro p hp
    refine ⟨mem_closedBall_zero_iff.mpr ?_, abs_le.mp hp.2.2⟩
    rw [hp.1]
    exact Real.sqrt_le_sqrt (by
      have h1 : |p.2| ^ 2 ≤ (Real.sqrt (1 + ρ ^ 2)) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg p.2, Real.sqrt_nonneg (1 + ρ ^ 2)]) hp.2.2
      rw [sq_abs, Real.sq_sqrt (by positivity)] at h1
      nlinarith [sq_nonneg ρ])
  exact ((isCompact_closedBall _ _).prod isCompact_Icc).of_isClosed_subset hclosed hsub

private lemma integral_hyperbolicSurfaceChebyshevMeasure {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {g : hyperbolicSurface d ρ → ℝ} (hg : Continuous g) :
    ∫ p, g p ∂hyperbolicSurfaceChebyshevMeasure d hρ =
      (∫ x, g (ballToHyperbolicBranch hρ 1 (by norm_num) x) ∂unitBallChebyshevMeasure d +
        ∫ x, g (ballToHyperbolicBranch hρ (-1) (by norm_num) x)
          ∂unitBallChebyshevMeasure d) / 2 := by
  let μ₁ := (unitBallChebyshevMeasure d).map (ballToHyperbolicBranch hρ 1 (by norm_num))
  let μ₂ := (unitBallChebyshevMeasure d).map (ballToHyperbolicBranch hρ (-1) (by norm_num))
  have : IsFiniteMeasure μ₁ := by dsimp [μ₁]; infer_instance
  have : IsFiniteMeasure μ₂ := by dsimp [μ₂]; infer_instance
  have hint₁ : Integrable g μ₁ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint₂ : Integrable g μ₂ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hyperbolicSurfaceChebyshevMeasure_def, integral_smul_measure,
    integral_add_measure hint₁ hint₂]
  change (1 / 2 : ℝ≥0∞).toReal * (∫ p, g p ∂μ₁ + ∫ p, g p ∂μ₂) = _
  rw [show (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num,
    integral_map (continuous_ballToHyperbolicBranch hρ 1 _).measurable.aemeasurable
      hg.aestronglyMeasurable,
    integral_map (continuous_ballToHyperbolicBranch hρ (-1) _).measurable.aemeasurable
      hg.aestronglyMeasurable]
  ring

private lemma eval_snoc_neg_eq_of_even_last {d : ℕ} {P : MvPolynomial (Fin (d + 1)) ℝ}
    (heP : ∀ s ∈ P.support, Even (s (Fin.last d))) (x : Fin d → ℝ) (z : ℝ) :
    MvPolynomial.eval (Fin.snoc x (-z)) P = MvPolynomial.eval (Fin.snoc x z) P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  obtain ⟨k, hk⟩ := heP s hs
  rw [hk, show k + k = 2 * k by omega, pow_mul, pow_mul, neg_sq]

/-- Submodule $\mathcal{P}_n^E({}_\varrho\mathbb{X}_0^{d+1})$ of $t$-even polynomials of total
degree at most `n` restricted to ${}_\varrho\mathbb{X}_0^{d+1}$. -/
def hyperbolicSurfaceEvenPolySubmodule (d n : ℕ) (ρ : ℝ) :
    Submodule ℝ (hyperbolicSurface d ρ → ℝ) where
  carrier := {Q | ∃ P : MvPolynomial (Fin (d + 1)) ℝ, P.totalDegree ≤ n ∧
    (∀ s ∈ P.support, Even (s (Fin.last d))) ∧
    ∀ p : hyperbolicSurface d ρ,
      Q p = MvPolynomial.eval (Fin.snoc (fun i : Fin d ↦ p.1.1 i) p.1.2) P}
  zero_mem' := ⟨0, by simp, fun _ hs ↦ by simp at hs, fun _ ↦ by simp⟩
  add_mem' := by
    rintro Q₁ Q₂ ⟨P₁, h1, he1, hQ1⟩ ⟨P₂, h2, he2, hQ2⟩
    refine ⟨P₁ + P₂, (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2), fun s hs ↦ ?_,
      fun p ↦ ?_⟩
    · rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
      · exact he1 s h
      · exact he2 s h
    · change Q₁ p + Q₂ p = _; rw [hQ1 p, hQ2 p, map_add]
  smul_mem' := by
    rintro c Q ⟨P, hP, heP, hPQ⟩
    refine ⟨c • P, (MvPolynomial.totalDegree_smul_le _ _).trans hP, fun s hs ↦ ?_, fun p ↦ ?_⟩
    · exact heP s (MvPolynomial.support_smul hs)
    · change c * Q p = _; rw [hPQ p]
      simp

@[simp, grind =]
theorem mem_hyperbolicSurfaceEvenPolySubmodule_iff {d n : ℕ} {ρ : ℝ}
    {Q : hyperbolicSurface d ρ → ℝ} :
    Q ∈ hyperbolicSurfaceEvenPolySubmodule d n ρ ↔
      ∃ P : MvPolynomial (Fin (d + 1)) ℝ, P.totalDegree ≤ n ∧
        (∀ s ∈ P.support, Even (s (Fin.last d))) ∧
        ∀ p : hyperbolicSurface d ρ,
          Q p = MvPolynomial.eval (Fin.snoc (fun i : Fin d ↦ p.1.1 i) p.1.2) P := by rfl

private lemma mem_hyperbolicSurfaceEvenPoly_iff_exists_unitBallPoly {d n : ℕ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (Q : hyperbolicSurface d ρ → ℝ) :
    Q ∈ hyperbolicSurfaceEvenPolySubmodule d n ρ ↔
      ∃ R ∈ unitBallPolySubmodule d n,
        ∀ p : hyperbolicSurface d ρ, Q p = R (hyperbolicSurfaceToBall d hρ p) := by
  constructor
  · rintro ⟨P, hP_deg, heP, hPQ⟩
    let S : MvPolynomial (Fin d) ℝ :=
      (∑ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ 2) + MvPolynomial.C (ρ ^ 2)
    have hS_deg : S.totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦
          (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])))
        (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _))
    obtain ⟨q, hq_deg, hq_ev⟩ :=
      exists_mvPolynomial_even_last_subst d n S hS_deg P hP_deg
    refine ⟨fun x ↦ MvPolynomial.eval (x : EuclideanSpace ℝ (Fin d)) q,
      mem_unitBallPolySubmodule_iff.mpr ⟨q, hq_deg, fun _ ↦ rfl⟩, fun p ↦ ?_⟩
    have hz : p.1.2 ^ 2 = MvPolynomial.eval (fun i : Fin d ↦ p.1.1 i) S := by
      have hnorm := EuclideanSpace.norm_sq_eq p.1.1
      simp only [Real.norm_eq_abs, sq_abs] at hnorm
      have hp_sq := hyperbolicSurface_norm_sq hρ (p := p)
      simp only [S, map_add, map_sum, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, ← hnorm]
      linarith
    have h_avg := hq_ev (fun i ↦ p.1.1 i) p.1.2 hz
    rw [eval_snoc_neg_eq_of_even_last heP] at h_avg
    have h2 : MvPolynomial.eval (Fin.snoc (fun i ↦ p.1.1 i) p.1.2) P =
        MvPolynomial.eval (fun i ↦ p.1.1 i) q := by linarith
    rw [hPQ p, h2]; rfl
  · rintro ⟨R, hR, hQR⟩
    obtain ⟨P, hP_deg, hPR⟩ := mem_unitBallPolySubmodule_iff.mp hR
    let P' : MvPolynomial (Fin (d + 1)) ℝ := MvPolynomial.rename Fin.castSucc P
    have hP'_deg : P'.totalDegree ≤ n := (MvPolynomial.totalDegree_rename_le _ _).trans hP_deg
    have heP' : ∀ s ∈ P'.support, Even (s (Fin.last d)) := by
      intro s hs
      rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective d)] at hs
      obtain ⟨s₀, -, rfl⟩ := Finset.mem_image.mp hs
      rw [Finsupp.mapDomain_of_notMem_range]
      · exact Even.zero
      · rintro ⟨i, hi⟩
        exact Fin.castSucc_lt_last i |>.ne hi
    refine ⟨P', hP'_deg, heP', fun p ↦ ?_⟩
    rw [hQR p, hPR (hyperbolicSurfaceToBall d hρ p), MvPolynomial.eval_rename]
    have hvec : (fun i ↦ (hyperbolicSurfaceToBall d hρ p : EuclideanSpace ℝ (Fin d)) i) =
        Fin.snoc (fun i : Fin d ↦ p.1.1 i) p.1.2 ∘ Fin.castSucc := by
      ext i
      exact (Fin.snoc_castSucc (α := fun _ : Fin (d + 1) ↦ ℝ) p.1.2
        (fun j : Fin d ↦ p.1.1 j) i).symm
    exact congrArg (fun v ↦ MvPolynomial.eval v P) hvec

private lemma continuous_of_mem_hyperbolicSurfaceEvenPoly {d n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {Q : hyperbolicSurface d ρ → ℝ} (hQ : Q ∈ hyperbolicSurfaceEvenPolySubmodule d n ρ) :
    Continuous Q := by
  obtain ⟨R, hR, hQR⟩ := (mem_hyperbolicSurfaceEvenPoly_iff_exists_unitBallPoly hρ Q).mp hQ
  obtain ⟨P, _, hPR⟩ := mem_unitBallPolySubmodule_iff.mp hR
  have hfun : Q = fun p : hyperbolicSurface d ρ ↦
      MvPolynomial.eval (fun i : Fin d ↦ p.1.1 i) P := by
    ext p; rw [hQR p, hPR (hyperbolicSurfaceToBall d hρ p)]; rfl
  rw [hfun]
  exact (continuous_mvPolynomial_eval_pi P).comp
    (continuous_pi fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
      (continuous_fst.comp continuous_subtype_val))

/-- Space $\mathcal{V}_n^E({}_\varrho\mathbb{X}_0^{d+1})$ of $t$-even orthogonal polynomials of
degree `n` on ${}_\varrho\mathbb{X}_0^{d+1}$ with respect to `hyperbolicSurfaceChebyshevMeasure`. -/
def hyperbolicSurfaceEvenOrthoPolySubmodule (d n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Submodule ℝ (hyperbolicSurface d ρ → ℝ) where
  carrier := {Q | Q ∈ hyperbolicSurfaceEvenPolySubmodule d n ρ ∧
    ∀ m < n, ∀ R ∈ hyperbolicSurfaceEvenPolySubmodule d m ρ,
      ∫ p, Q p * R p ∂hyperbolicSurfaceChebyshevMeasure d hρ = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ _ _ ↦ by simp⟩
  add_mem' {Q₁ Q₂} h₁ h₂ := ⟨Submodule.add_mem _ h₁.1 h₂.1, fun m hm R hR ↦ by
    have hi₁ : Integrable (fun p ↦ Q₁ p * R p) (hyperbolicSurfaceChebyshevMeasure d hρ) :=
      ((continuous_of_mem_hyperbolicSurfaceEvenPoly hρ h₁.1).mul
        (continuous_of_mem_hyperbolicSurfaceEvenPoly hρ hR)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi₂ : Integrable (fun p ↦ Q₂ p * R p) (hyperbolicSurfaceChebyshevMeasure d hρ) :=
      ((continuous_of_mem_hyperbolicSurfaceEvenPoly hρ h₂.1).mul
        (continuous_of_mem_hyperbolicSurfaceEvenPoly hρ hR)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change ∫ p, (Q₁ p + Q₂ p) * R p ∂hyperbolicSurfaceChebyshevMeasure d hρ = 0
    simp_rw [add_mul]
    rw [integral_add hi₁ hi₂, h₁.2 m hm R hR, h₂.2 m hm R hR, add_zero]⟩
  smul_mem' c {Q} hQ := ⟨Submodule.smul_mem _ c hQ.1, fun m hm R hR ↦ by
    change ∫ p, (c * Q p) * R p ∂hyperbolicSurfaceChebyshevMeasure d hρ = 0
    simp_rw [mul_assoc]
    rw [integral_const_mul, hQ.2 m hm R hR, mul_zero]⟩

@[simp, grind =]
theorem mem_hyperbolicSurfaceEvenOrthoPolySubmodule_iff {d n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {Q : hyperbolicSurface d ρ → ℝ} :
    Q ∈ hyperbolicSurfaceEvenOrthoPolySubmodule d n hρ ↔
      Q ∈ hyperbolicSurfaceEvenPolySubmodule d n ρ ∧
        ∀ m < n, ∀ R ∈ hyperbolicSurfaceEvenPolySubmodule d m ρ,
          ∫ p, Q p * R p ∂hyperbolicSurfaceChebyshevMeasure d hρ = 0 := by rfl

private lemma mem_hyperbolicSurfaceEvenOrtho_iff_exists_unitBallOrtho {d n : ℕ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) {Q : hyperbolicSurface d ρ → ℝ} :
    Q ∈ hyperbolicSurfaceEvenOrthoPolySubmodule d n hρ ↔
      ∃ Q₀ ∈ unitBallOrthoPolySubmodule d n,
        ∀ p : hyperbolicSurface d ρ, Q p = Q₀ (hyperbolicSurfaceToBall d hρ p) := by
  constructor
  · rintro ⟨hQ_poly, hQ_orth⟩
    obtain ⟨Q₀, hQ₀_poly, hQQ₀⟩ :=
      (mem_hyperbolicSurfaceEvenPoly_iff_exists_unitBallPoly hρ Q).mp hQ_poly
    refine ⟨Q₀, mem_unitBallOrthoPolySubmodule_iff.mpr ⟨hQ₀_poly, fun m hm R₀ hR₀ ↦ ?_⟩, hQQ₀⟩
    let R : hyperbolicSurface d ρ → ℝ := fun p ↦ R₀ (hyperbolicSurfaceToBall d hρ p)
    have hR_mem : R ∈ hyperbolicSurfaceEvenPolySubmodule d m ρ :=
      (mem_hyperbolicSurfaceEvenPoly_iff_exists_unitBallPoly hρ R).mpr ⟨R₀, hR₀, fun _ ↦ rfl⟩
    have hcont : Continuous (fun p : hyperbolicSurface d ρ ↦ Q p * R p) :=
      (continuous_of_mem_hyperbolicSurfaceEvenPoly hρ hQ_poly).mul
        (continuous_of_mem_hyperbolicSurfaceEvenPoly hρ hR_mem)
    have h_int := integral_hyperbolicSurfaceChebyshevMeasure hρ hcont
    have hbranch (s : ℝ) (hs : s ^ 2 = 1) (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
        Q (ballToHyperbolicBranch hρ s hs x) * R (ballToHyperbolicBranch hρ s hs x) =
          Q₀ x * R₀ x := by
      rw [hQQ₀]; rfl
    simp_rw [hbranch 1 (by norm_num), hbranch (-1) (by norm_num)] at h_int
    have h0 := hQ_orth m hm R hR_mem
    linarith
  · rintro ⟨Q₀, hQ₀_orth, hQQ₀⟩
    have hQ₀_mem := mem_unitBallOrthoPolySubmodule_iff.mp hQ₀_orth
    have hQ_poly : Q ∈ hyperbolicSurfaceEvenPolySubmodule d n ρ :=
      (mem_hyperbolicSurfaceEvenPoly_iff_exists_unitBallPoly hρ Q).mpr ⟨Q₀, hQ₀_mem.1, hQQ₀⟩
    refine ⟨hQ_poly, fun m hm R hR_poly ↦ ?_⟩
    obtain ⟨R₀, hR₀_poly, hRR₀⟩ :=
      (mem_hyperbolicSurfaceEvenPoly_iff_exists_unitBallPoly hρ R).mp hR_poly
    have hcont : Continuous (fun p : hyperbolicSurface d ρ ↦ Q p * R p) :=
      (continuous_of_mem_hyperbolicSurfaceEvenPoly hρ hQ_poly).mul
        (continuous_of_mem_hyperbolicSurfaceEvenPoly hρ hR_poly)
    have h_int := integral_hyperbolicSurfaceChebyshevMeasure hρ hcont
    have hbranch (s : ℝ) (hs : s ^ 2 = 1) (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
        Q (ballToHyperbolicBranch hρ s hs x) * R (ballToHyperbolicBranch hρ s hs x) =
          Q₀ x * R₀ x := by
      rw [hQQ₀, hRR₀]; rfl
    simp_rw [hbranch 1 (by norm_num), hbranch (-1) (by norm_num)] at h_int
    have h0 := hQ₀_mem.2 m hm R₀ hR₀_poly
    linarith

/-- Repaired upper-branch kernel $\mathsf{P}_n^{E,+}(w_0^\varrho; (x, t), (y, s)) =
Z_n^{(d-1)/2}(\langle x, y \rangle + \sqrt{1 + \varrho^2 - t^2}\sqrt{1 + \varrho^2 - s^2})$
(omitting the erroneous $\mathrm{sign}(ts)$ factor and using $1 + \varrho^2$). -/
def hyperbolicSurfaceEvenKernelPlus (d n : ℕ) (ρ : ℝ) (p q : hyperbolicSurface d ρ) : ℝ :=
  (scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval
    (hyperbolicSurfaceCosDist d ρ p q)

@[simp, grind =]
theorem hyperbolicSurfaceEvenKernelPlus_apply (d n : ℕ) (ρ : ℝ) (p q : hyperbolicSurface d ρ) :
    hyperbolicSurfaceEvenKernelPlus d n ρ p q =
      (scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval
        (hyperbolicSurfaceCosDist d ρ p q) := by rfl

/-- Repaired lower-branch kernel $\mathsf{P}_n^{E,-}(w_0^\varrho; (x, t), (y, s)) =
Z_n^{(d-1)/2}(\langle x, y \rangle - \sqrt{1 + \varrho^2 - t^2}\sqrt{1 + \varrho^2 - s^2})$. -/
def hyperbolicSurfaceEvenKernelMinus (d n : ℕ) (ρ : ℝ) (p q : hyperbolicSurface d ρ) : ℝ :=
  (scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval
    (⟪p.1.1, q.1.1⟫ - Real.sqrt (1 + ρ ^ 2 - p.1.2 ^ 2) * Real.sqrt (1 + ρ ^ 2 - q.1.2 ^ 2))

@[simp, grind =]
theorem hyperbolicSurfaceEvenKernelMinus_apply (d n : ℕ) (ρ : ℝ) (p q : hyperbolicSurface d ρ) :
    hyperbolicSurfaceEvenKernelMinus d n ρ p q =
      (scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval
        (⟪p.1.1, q.1.1⟫ -
      Real.sqrt (1 + ρ ^ 2 - p.1.2 ^ 2) * Real.sqrt (1 + ρ ^ 2 - q.1.2 ^ 2)) := by
  rfl

/-- Repaired reproducing kernel $\mathsf{P}_n^E(w_0^\varrho; (x, t), (y, s)) =
\frac{1}{2}[\mathsf{P}_n^{E,+}(w_0^\varrho; (x, t), (y, s)) +
\mathsf{P}_n^{E,-}(w_0^\varrho; (x, t), (y, s))]$ of
$\mathcal{V}_n^E({}_\varrho\mathbb{X}_0^{d+1})$.
-/
def hyperbolicSurfaceEvenReprodKernel (d n : ℕ) (ρ : ℝ) (p q : hyperbolicSurface d ρ) : ℝ :=
  (hyperbolicSurfaceEvenKernelPlus d n ρ p q + hyperbolicSurfaceEvenKernelMinus d n ρ p q) / 2

@[simp, grind =]
theorem hyperbolicSurfaceEvenReprodKernel_apply (d n : ℕ) (ρ : ℝ) (p q : hyperbolicSurface d ρ) :
    hyperbolicSurfaceEvenReprodKernel d n ρ p q =
      (hyperbolicSurfaceEvenKernelPlus d n ρ p q +
        hyperbolicSurfaceEvenKernelMinus d n ρ p q) / 2 := by
  rfl

theorem hyperbolicSurfaceEvenKernelPlus_eq_unitBall (d n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (p q : hyperbolicSurface d ρ) :
    hyperbolicSurfaceEvenKernelPlus d n ρ p q =
      unitBallKernelPlus d n (hyperbolicSurfaceToBall d hρ p) (hyperbolicSurfaceToBall d hρ q) := by
  rw [hyperbolicSurfaceEvenKernelPlus_apply, unitBallKernelPlus_apply,
    hyperbolicSurfaceCosDist_eq_unitBallCosDist]

theorem hyperbolicSurfaceEvenKernelMinus_eq_unitBall (d n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (p q : hyperbolicSurface d ρ) :
    hyperbolicSurfaceEvenKernelMinus d n ρ p q =
      unitBallKernelMinus d n (hyperbolicSurfaceToBall d hρ p)
        (hyperbolicSurfaceToBall d hρ q) := by
  rw [hyperbolicSurfaceEvenKernelMinus_apply, unitBallKernelMinus_apply,
    coe_hyperbolicSurfaceToBall,
    coe_hyperbolicSurfaceToBall, one_add_sq_sub_sq_eq_one_sub_norm_sq hρ,
    one_add_sq_sub_sq_eq_one_sub_norm_sq hρ]

theorem hyperbolicSurfaceEvenReprodKernel_eq_unitBall (d n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (p q : hyperbolicSurface d ρ) :
    hyperbolicSurfaceEvenReprodKernel d n ρ p q =
      unitBallReprodKernel d n (hyperbolicSurfaceToBall d hρ p)
        (hyperbolicSurfaceToBall d hρ q) := by
  rw [hyperbolicSurfaceEvenReprodKernel_apply, unitBallReprodKernel_apply,
    hyperbolicSurfaceEvenKernelPlus_eq_unitBall, hyperbolicSurfaceEvenKernelMinus_eq_unitBall]

/-- **Repaired reproducing kernel addition formula on ${}_\varrho\mathbb{X}_0^{d+1}$** (`2 ≤ d`,
`0 ≤ ρ`): `hyperbolicSurfaceEvenReprodKernel d n ρ` is the reproducing kernel of
`hyperbolicSurfaceEvenOrthoPolySubmodule d n ρ` with respect to `hyperbolicSurfaceChebyshevMeasure`.
-/
theorem isReproducingKernelOn_hyperbolicSurfaceEvenReprodKernel {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsReproducingKernelOn (hyperbolicSurfaceEvenOrthoPolySubmodule d n hρ)
      (hyperbolicSurfaceChebyshevMeasure d hρ) (hyperbolicSurfaceEvenReprodKernel d n ρ) := by
  have hball := isReproducingKernelOn_unitBallReprodKernel hd n
  rw [isReproducingKernelOn_def] at hball ⊢
  obtain ⟨hsym_b, hmem_b, hint_b, hrep_b⟩ := hball
  refine ⟨fun p q ↦ ?_, fun q ↦ ?_, fun Q hQ p ↦ ?_, fun Q hQ p ↦ ?_⟩
  · rw [hyperbolicSurfaceEvenReprodKernel_eq_unitBall d n hρ,
      hyperbolicSurfaceEvenReprodKernel_eq_unitBall d n hρ, hsym_b]
  · refine (mem_hyperbolicSurfaceEvenOrtho_iff_exists_unitBallOrtho hρ).mpr
      ⟨fun x ↦ unitBallReprodKernel d n x (hyperbolicSurfaceToBall d hρ q),
        hmem_b (hyperbolicSurfaceToBall d hρ q), fun p ↦
        hyperbolicSurfaceEvenReprodKernel_eq_unitBall d n hρ p q⟩
  · obtain ⟨Q₀, hQ₀, hQQ₀⟩ := (mem_hyperbolicSurfaceEvenOrtho_iff_exists_unitBallOrtho hρ).mp hQ
    have hcont : Continuous (fun q : hyperbolicSurface d ρ ↦
        hyperbolicSurfaceEvenReprodKernel d n ρ p q * Q q) := by
      have hK_cont : Continuous (fun q : hyperbolicSurface d ρ ↦
          hyperbolicSurfaceEvenReprodKernel d n ρ p q) := by
        have hslice : (fun q ↦ hyperbolicSurfaceEvenReprodKernel d n ρ p q) ∈
            hyperbolicSurfaceEvenPolySubmodule d n ρ :=
          (mem_hyperbolicSurfaceEvenPoly_iff_exists_unitBallPoly hρ _).mpr
            ⟨fun y ↦ unitBallReprodKernel d n y (hyperbolicSurfaceToBall d hρ p),
              (mem_unitBallOrthoPolySubmodule_iff.mp
                (hmem_b (hyperbolicSurfaceToBall d hρ p))).1, fun q ↦ by
                dsimp only; rw [hyperbolicSurfaceEvenReprodKernel_eq_unitBall d n hρ, hsym_b]⟩
        exact continuous_of_mem_hyperbolicSurfaceEvenPoly hρ hslice
      exact hK_cont.mul (continuous_of_mem_hyperbolicSurfaceEvenPoly hρ hQ.1)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · obtain ⟨Q₀, hQ₀, hQQ₀⟩ := (mem_hyperbolicSurfaceEvenOrtho_iff_exists_unitBallOrtho hρ).mp hQ
    have hK_cont : Continuous (fun q : hyperbolicSurface d ρ ↦
        hyperbolicSurfaceEvenReprodKernel d n ρ p q * Q q) := by
      have hslice : (fun q ↦ hyperbolicSurfaceEvenReprodKernel d n ρ p q) ∈
          hyperbolicSurfaceEvenPolySubmodule d n ρ :=
        (mem_hyperbolicSurfaceEvenPoly_iff_exists_unitBallPoly hρ _).mpr
          ⟨fun y ↦ unitBallReprodKernel d n y (hyperbolicSurfaceToBall d hρ p),
            (mem_unitBallOrthoPolySubmodule_iff.mp
              (hmem_b (hyperbolicSurfaceToBall d hρ p))).1, fun q ↦ by
              dsimp only; rw [hyperbolicSurfaceEvenReprodKernel_eq_unitBall d n hρ, hsym_b]⟩
      exact (continuous_of_mem_hyperbolicSurfaceEvenPoly hρ hslice).mul
        (continuous_of_mem_hyperbolicSurfaceEvenPoly hρ hQ.1)
    have h_int := integral_hyperbolicSurfaceChebyshevMeasure hρ hK_cont
    have hbranch (s : ℝ) (hs : s ^ 2 = 1) (y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
        hyperbolicSurfaceEvenReprodKernel d n ρ p (ballToHyperbolicBranch hρ s hs y) *
            Q (ballToHyperbolicBranch hρ s hs y) =
          unitBallReprodKernel d n (hyperbolicSurfaceToBall d hρ p) y * Q₀ y := by
      rw [hyperbolicSurfaceEvenReprodKernel_eq_unitBall d n hρ, hQQ₀]; rfl
    simp_rw [hbranch 1 (by norm_num), hbranch (-1) (by norm_num)] at h_int
    rw [h_int, hrep_b Q₀ hQ₀ (hyperbolicSurfaceToBall d hρ p), ← hQQ₀ p]
    ring

private lemma continuous_hyperbolicPlus_mul {d n : ℕ} {ρ : ℝ} {Q : hyperbolicSurface d ρ → ℝ}
    (hQ : Continuous Q) (p : hyperbolicSurface d ρ) :
    Continuous (fun q ↦ hyperbolicSurfaceEvenKernelPlus d n ρ p q * Q q) := by
  have hc : Continuous (fun q : hyperbolicSurface d ρ ↦ hyperbolicSurfaceCosDist d ρ p q) :=
    (continuous_const.inner (continuous_fst.comp continuous_subtype_val)).add
      (continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_snd.comp continuous_subtype_val).pow 2))))
  exact ((scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).continuous.comp hc).mul hQ

private lemma continuous_hyperbolicMinus_mul {d n : ℕ} {ρ : ℝ} {Q : hyperbolicSurface d ρ → ℝ}
    (hQ : Continuous Q) (p : hyperbolicSurface d ρ) :
    Continuous (fun q ↦ hyperbolicSurfaceEvenKernelMinus d n ρ p q * Q q) := by
  have hc : Continuous (fun q : hyperbolicSurface d ρ ↦
      ⟪p.1.1, q.1.1⟫ - Real.sqrt (1 + ρ ^ 2 - p.1.2 ^ 2) * Real.sqrt (1 + ρ ^ 2 - q.1.2 ^ 2)) :=
    (continuous_const.inner (continuous_fst.comp continuous_subtype_val)).sub
      (continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_snd.comp continuous_subtype_val).pow 2))))
  exact ((scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).continuous.comp hc).mul hQ

/-- **Upper-branch reproducing integral on ${}_\varrho\mathbb{X}_0^{d+1}$** (`2 ≤ d`, `0 ≤ ρ`). -/
theorem integral_hyperbolicSurfaceEvenKernelPlus_mul_eq {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {Q : hyperbolicSurface d ρ → ℝ}
    (hQ : Q ∈ hyperbolicSurfaceEvenOrthoPolySubmodule d n hρ) (p : hyperbolicSurface d ρ) :
    ∫ q, hyperbolicSurfaceEvenKernelPlus d n ρ p q * Q q
        ∂hyperbolicSurfaceChebyshevMeasure d hρ = Q p := by
  obtain ⟨Q₀, hQ₀, hQQ₀⟩ := (mem_hyperbolicSurfaceEvenOrtho_iff_exists_unitBallOrtho hρ).mp hQ
  have hcont :=
    continuous_hyperbolicPlus_mul (n := n) (continuous_of_mem_hyperbolicSurfaceEvenPoly hρ hQ.1) p
  have h_int := integral_hyperbolicSurfaceChebyshevMeasure hρ hcont
  have hbranch (s : ℝ) (hs : s ^ 2 = 1) (y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
      hyperbolicSurfaceEvenKernelPlus d n ρ p (ballToHyperbolicBranch hρ s hs y) *
          Q (ballToHyperbolicBranch hρ s hs y) =
        unitBallKernelPlus d n (hyperbolicSurfaceToBall d hρ p) y * Q₀ y := by
    rw [hyperbolicSurfaceEvenKernelPlus_eq_unitBall d n hρ, hQQ₀]; rfl
  simp_rw [hbranch 1 (by norm_num), hbranch (-1) (by norm_num)] at h_int
  rw [h_int, integral_unitBallKernelPlus_mul_eq hd n hQ₀ (hyperbolicSurfaceToBall d hρ p), ← hQQ₀ p]
  ring

/-- **Lower-branch reproducing integral on ${}_\varrho\mathbb{X}_0^{d+1}$** (`2 ≤ d`, `0 ≤ ρ`). -/
theorem integral_hyperbolicSurfaceEvenKernelMinus_mul_eq {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {Q : hyperbolicSurface d ρ → ℝ}
    (hQ : Q ∈ hyperbolicSurfaceEvenOrthoPolySubmodule d n hρ) (p : hyperbolicSurface d ρ) :
    ∫ q, hyperbolicSurfaceEvenKernelMinus d n ρ p q * Q q
        ∂hyperbolicSurfaceChebyshevMeasure d hρ = Q p := by
  obtain ⟨Q₀, hQ₀, hQQ₀⟩ := (mem_hyperbolicSurfaceEvenOrtho_iff_exists_unitBallOrtho hρ).mp hQ
  have hcont :=
    continuous_hyperbolicMinus_mul (n := n) (continuous_of_mem_hyperbolicSurfaceEvenPoly hρ hQ.1) p
  have h_int := integral_hyperbolicSurfaceChebyshevMeasure hρ hcont
  have hbranch (s : ℝ) (hs : s ^ 2 = 1) (y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
      hyperbolicSurfaceEvenKernelMinus d n ρ p (ballToHyperbolicBranch hρ s hs y) *
          Q (ballToHyperbolicBranch hρ s hs y) =
        unitBallKernelMinus d n (hyperbolicSurfaceToBall d hρ p) y * Q₀ y := by
    rw [hyperbolicSurfaceEvenKernelMinus_eq_unitBall d n hρ, hQQ₀]; rfl
  simp_rw [hbranch 1 (by norm_num), hbranch (-1) (by norm_num)] at h_int
  rw [h_int, integral_unitBallKernelMinus_mul_eq hd n hQ₀ (hyperbolicSurfaceToBall d hρ p),
    ← hQQ₀ p]
  ring

/-- **Non-polynomiality of `hyperbolicSurfaceEvenKernelPlus`** (`2 ≤ d`, `0 ≤ ρ`): at `n = 1`
and fixed basepoint `(0, ρ)`, the slice `p ↦ hyperbolicSurfaceEvenKernelPlus d 1 ρ p (0, ρ)` does
not belong to `hyperbolicSurfaceEvenPolySubmodule d 1 ρ`. -/
theorem hyperbolicSurfaceEvenKernelPlus_one_notMem_polySubmodule {d : ℕ} (hd : 2 ≤ d)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let p₀ : hyperbolicSurface d ρ :=
      ⟨(0, ρ), ⟨by simp, by simp [abs_of_nonneg hρ],
        by conv_lhs => rw [abs_of_nonneg hρ, ← Real.sqrt_sq hρ]
           exact Real.sqrt_le_sqrt (by linarith)⟩⟩
    (fun p : hyperbolicSurface d ρ ↦ hyperbolicSurfaceEvenKernelPlus d 1 ρ p p₀) ∉
      hyperbolicSurfaceEvenPolySubmodule d 1 ρ := by
  intro p₀ hmem
  obtain ⟨R, hR, h_eq⟩ := (mem_hyperbolicSurfaceEvenPoly_iff_exists_unitBallPoly hρ _).mp hmem
  have hslice_eq : (fun x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      unitBallKernelPlus d 1 x 0) = R := by
    ext x
    let px : hyperbolicSurface d ρ := ballToHyperbolicBranch hρ 1 (by norm_num) x
    have hpx := h_eq px
    rw [hyperbolicSurfaceEvenKernelPlus_eq_unitBall d 1 hρ] at hpx
    have hp₀ : hyperbolicSurfaceToBall d hρ p₀ = 0 := Subtype.ext rfl
    have hpx_b : hyperbolicSurfaceToBall d hρ px = x := Subtype.ext rfl
    rw [hp₀, hpx_b] at hpx
    exact hpx
  rw [← hslice_eq] at hR
  exact unitBallKernelPlus_one_notMem_unitBallPolySubmodule hd hR

/-- **Counterexample to the sign-twisted hyperbolic-surface kernel formula**:
at `d = 2`, `ρ = 1`, `n = 1`, the coordinate function `Q(x, t) = x 0` belongs to
`hyperbolicSurfaceEvenOrthoPolySubmodule 2 1` and evaluates to `1` at `(e₀, √2)`, whereas the
sign-twisted kernel `K_paper(p, q)` (averaged from `Z_1^{1/2}(⟨x, y⟩ sign(ts) ± √(1-t²)√(1-s²))`)
satisfies `∫ q, K_paper p q * Q q ∂μ = 0 ≠ Q p` at `p = (e₀, √2)`. -/
theorem hyperbolicSurface_paperSignKernel_counterexample :
    let μ := hyperbolicSurfaceChebyshevMeasure 2 (by norm_num : (0 : ℝ) ≤ 1)
    let Q : hyperbolicSurface 2 1 → ℝ := fun p ↦ p.1.1 0
    let K_paper : hyperbolicSurface 2 1 → hyperbolicSurface 2 1 → ℝ := fun p q ↦
      ((scaledGegenbauerPoly ℝ (1 / 2) 1).eval
          (⟪p.1.1, q.1.1⟫ * Real.sign (p.1.2 * q.1.2) +
            Real.sqrt (1 - p.1.2 ^ 2) * Real.sqrt (1 - q.1.2 ^ 2)) +
        (scaledGegenbauerPoly ℝ (1 / 2) 1).eval
          (⟪p.1.1, q.1.1⟫ * Real.sign (p.1.2 * q.1.2) -
            Real.sqrt (1 - p.1.2 ^ 2) * Real.sqrt (1 - q.1.2 ^ 2))) / 2
    let p₁ : hyperbolicSurface 2 1 :=
      ⟨(EuclideanSpace.single 0 (1 : ℝ), Real.sqrt 2),
        ⟨by rw [PiLp.norm_single, Real.sq_sqrt (by norm_num)]; norm_num,
          by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.one_le_sqrt.mpr (by norm_num),
          by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; norm_num⟩⟩
    Q ∈ hyperbolicSurfaceEvenOrthoPolySubmodule 2 1 (by norm_num) ∧
      Q p₁ = 1 ∧
      ∫ q, K_paper p₁ q * Q q ∂μ = 0 ∧
      ∫ q, K_paper p₁ q * Q q ∂μ ≠ Q p₁ := by
  intro μ Q K_paper p₁
  have hQ₀_poly : (fun x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      (x : EuclideanSpace ℝ (Fin 2)) 0) ∈
      unitBallPolySubmodule 2 1 :=
    mem_unitBallPolySubmodule_iff.mpr ⟨MvPolynomial.X 0, by simp, fun x ↦ by simp⟩
  have hQ₀_orth : (fun x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      (x : EuclideanSpace ℝ (Fin 2)) 0) ∈ unitBallOrthoPolySubmodule 2 1 := by
    refine mem_unitBallOrthoPolySubmodule_iff.mpr ⟨hQ₀_poly, fun m hm R hR ↦ ?_⟩
    have hm0 : m = 0 := by omega
    subst hm0
    obtain ⟨P, hP_deg, hPR⟩ := mem_unitBallPolySubmodule_iff.mp hR
    have hP0 : P = MvPolynomial.C (MvPolynomial.constantCoeff P) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hP_deg)
    let c := MvPolynomial.constantCoeff P
    have hRconst : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, R x = c := fun x ↦ by
      rw [hPR x, hP0, MvPolynomial.eval_C]
    have hneg_mp := measurePreserving_negBall 2
    let f₀ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ :=
      fun x ↦ (x : EuclideanSpace ℝ (Fin 2)) 0 * c
    have hsym : ∫ x, f₀ x ∂unitBallChebyshevMeasure 2 =
        ∫ x, f₀ (negBallMeasurableEquiv 2 x) ∂unitBallChebyshevMeasure 2 :=
      (hneg_mp.integral_comp (negBallMeasurableEquiv 2).measurableEmbedding (g := f₀)).symm
    have hodd : ∀ x, f₀ (negBallMeasurableEquiv 2 x) = -f₀ x := fun x ↦ by
      dsimp only [f₀]
      rw [coe_negBallMeasurableEquiv_apply]
      simp
    have h_eq : (fun x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (x : EuclideanSpace ℝ (Fin 2)) 0 * R x) = f₀ := by
      ext x; simp [f₀, hRconst x]
    rw [h_eq]
    have hneg_int : ∫ x, f₀ x ∂unitBallChebyshevMeasure 2 =
        -∫ x, f₀ x ∂unitBallChebyshevMeasure 2 := by
      conv_lhs => rw [hsym, funext hodd, integral_neg]
    linarith
  have hQ_mem : Q ∈ hyperbolicSurfaceEvenOrthoPolySubmodule 2 1 (by norm_num) :=
    (mem_hyperbolicSurfaceEvenOrtho_iff_exists_unitBallOrtho (by norm_num)).mpr
      ⟨_, hQ₀_orth, fun _ ↦ rfl⟩
  have hQp₁ : Q p₁ = 1 := by
    change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1
    simp
  have hZ1 (t : ℝ) : (scaledGegenbauerPoly ℝ (1 / 2 : ℝ) 1).eval t = 3 * t := by
    rw [eval_scaledGegenbauerPoly, Polynomial.gegenbauerPoly_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Nat.cast_one]
    ring
  have hKp_eq (q : hyperbolicSurface 2 1) :
      K_paper p₁ q = 3 * (q.1.1 0 * Real.sign (Real.sqrt 2 * q.1.2)) := by
    have hin : ⟪p₁.1.1, q.1.1⟫ = q.1.1 0 := by
      change ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), q.1.1⟫ = q.1.1 0
      rw [EuclideanSpace.inner_single_left]; simp
    dsimp only [K_paper]
    rw [hZ1, hZ1, hin]
    have hsig : p₁.1.2 * q.1.2 = Real.sqrt 2 * q.1.2 := rfl
    rw [hsig]; ring
  have hcont : Continuous (fun q : hyperbolicSurface 2 1 ↦ K_paper p₁ q * Q q) := by
    have h_eq : (fun q : hyperbolicSurface 2 1 ↦ K_paper p₁ q * Q q) = fun q ↦
        3 * (q.1.1 0 * Real.sign (Real.sqrt 2 * q.1.2)) * Q q := funext fun q ↦ by rw [hKp_eq q]
    rw [h_eq]
    have hcont_sign :
        Continuous (fun q : hyperbolicSurface 2 1 ↦ Real.sign (Real.sqrt 2 * q.1.2)) := by
      rw [continuous_iff_continuousAt]
      intro q
      have hne : q.1.2 ≠ 0 := by
        have h1 : (1 : ℝ) ≤ |q.1.2| := q.2.2.1
        exact abs_pos.mp (by linarith)
      have hlt_or_gt : Real.sqrt 2 * q.1.2 < 0 ∨ 0 < Real.sqrt 2 * q.1.2 := by
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl (mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by norm_num)) h)
        · exact Or.inr (mul_pos (Real.sqrt_pos.mpr (by norm_num)) h)
      have hcont_prod : Continuous (fun r : hyperbolicSurface 2 1 ↦ Real.sqrt 2 * r.1.2) :=
        continuous_const.mul (continuous_snd.comp continuous_subtype_val)
      rcases hlt_or_gt with hlt | hgt
      · have hev : ∀ᶠ r in 𝓝 q, Real.sign (Real.sqrt 2 * r.1.2) = -1 := by
          filter_upwards [(hcont_prod.continuousAt.eventually (isOpen_Iio.mem_nhds hlt))] with r hr
          exact Real.sign_of_neg hr
        exact continuousAt_const.congr (hev.mono fun r hr ↦ hr.symm)
      · have hev : ∀ᶠ r in 𝓝 q, Real.sign (Real.sqrt 2 * r.1.2) = 1 := by
          filter_upwards [(hcont_prod.continuousAt.eventually (isOpen_Ioi.mem_nhds hgt))] with r hr
          exact Real.sign_of_pos hr
        exact continuousAt_const.congr (hev.mono fun r hr ↦ hr.symm)
    have hcont0 : Continuous (fun q : hyperbolicSurface 2 1 ↦ q.1.1 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
        (continuous_fst.comp continuous_subtype_val)
    exact ((continuous_const.mul (hcont0.mul hcont_sign)).mul hcont0)
  have hint0 : ∫ q, K_paper p₁ q * Q q ∂μ = 0 := by
    have h_int := integral_hyperbolicSurfaceChebyshevMeasure (by norm_num : (0 : ℝ) ≤ 1) hcont
    have hpos_val (x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
        K_paper p₁ (ballToHyperbolicBranch (by norm_num) 1 (by norm_num) x) *
            Q (ballToHyperbolicBranch (by norm_num) 1 (by norm_num) x) =
          3 * ((x : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 := by
      rw [hKp_eq]
      have ht : 0 < Real.sqrt 2 * (1 * Real.sqrt (‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 + 1 ^ 2)) :=
        mul_pos (Real.sqrt_pos.mpr (by norm_num))
          (by rw [one_mul]; exact Real.sqrt_pos.mpr (by positivity))
      dsimp only [ballToHyperbolicBranch]
      rw [Real.sign_of_pos ht]; ring
    have hneg_val (x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
        K_paper p₁ (ballToHyperbolicBranch (by norm_num) (-1) (by norm_num) x) *
            Q (ballToHyperbolicBranch (by norm_num) (-1) (by norm_num) x) =
          -(3 * ((x : EuclideanSpace ℝ (Fin 2)) 0) ^ 2) := by
      rw [hKp_eq]
      have ht :
          Real.sqrt 2 * ((-1) * Real.sqrt (‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 + 1 ^ 2)) < 0 :=
        mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by norm_num))
          (by rw [neg_one_mul, neg_lt_zero]; exact Real.sqrt_pos.mpr (by positivity))
      dsimp only [ballToHyperbolicBranch]
      rw [Real.sign_of_neg ht]; ring
    change ∫ q, K_paper p₁ q * Q q ∂hyperbolicSurfaceChebyshevMeasure 2 (by norm_num) = 0
    rw [h_int]
    simp_rw [hpos_val, hneg_val, integral_neg]
    ring
  exact ⟨hQ_mem, hQp₁, hint0, by rw [hint0, hQp₁]; norm_num⟩

end HyperbolicSurfaceReproducingKernel

end Papers.arxiv_2204_05696

end
