module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Doust, Michael Leinert, Alan Stoneham,
   "The Banach algebras $AC(\sigma)$ and $BV(\sigma)$", arXiv:2206.00986,
   https://arxiv.org/abs/2206.00986, DOI: https://doi.org/10.1007/s00025-022-01788-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Papers.arxiv_2206_00986.Defs

/-!
# Berkson--Gillespie Circle BV Algebra, Reparametrizations, and Planar Subalgebras

Geometric and subalgebra definitions for Sections 2.5--2.6 and Sections 3--5 of
Ian Doust, Michael Leinert, and Alan Stoneham, *The Banach algebras $AC(\sigma)$ and $BV(\sigma)$*
(`arXiv:2206.00986v1`):
the unit circle `unitCircle` (`𝕋`), Berkson--Gillespie circle variation algebra `CircleBVBG`,
orientation-preserving circle reparametrizations `IsCircleReparam`, strictly convex closed curves,
anticlockwise convex polygon vertex orderings, coordinate generators and polynomial/absolutely
continuous subalgebras `polySubalgebra` ($\mathcal{P}_2(\sigma)$) and `planarAC` ($AC(\sigma)$),
convex joining of compact sets, the zero-set small-variation conjecture, Lipschitz algebra
`PlanarLip` and its bounded embedding into `PlanarBV`, $C^k$ extensions `MemCkExt`, closed
rectangles, compact relative neighbourhoods, and Colojoară--Foiaş topological admissibility.

## Main declarations

* `unitCircle`, `circleExp`, `eCircleBGVar`, `MemCircleBVBG`, `CircleBVBG`,
  `IsCircleReparam`, `IsStrictlyConvexClosedCurve`, `IsAnticlockwiseConvexPolygon`:
  unit circle $\mathbb{T}$, Berkson--Gillespie circle variation algebra $BV_{BG}(\mathbb{T})$,
  circle reparametrizations, strictly convex closed curves, and convex polygon vertex orderings.
* `coordRe`, `coordIm`, `coordId`, `polySubalgebra`, `planarAC`:
  coordinate generators $p_x, p_y, \zeta$ in `PlanarBV σ` and the polynomial and absolutely
  continuous subalgebras $\mathcal{P}_2(\sigma)$ and $AC(\sigma)$.
* `JoinsConvexly`, `JoinsConvexlyAffineLine`, `IsCompactSetNbhdIn`,
  `ZeroSetSmallVariationConjectureOn`, `ZeroSetSmallVariationConjecture`,
  `ACRealAbsClosedOpenProblem`, `ACRealLatticeOpenProblem`, `variationConstant`, `ePlanarLipConst`,
  `PlanarLip`, `PlanarLip.toPlanarBV`, `PlanarLip.norm_toPlanarBV_le`, `MemCkExt`,
  `IsClosedRectangle`, `IsPlanarRectangle`, `IsCompactNbhdIn`, `resolventQuotient`,
  `IsNormalSubalgebra`, `IsAdmissibleSubalgebra`, `IsInverseClosedSubalgebra`,
  `IsTopologicallyAdmissible`:
  convex joining predicates, open zero-set small-variation conjecture and lattice open problems,
  variation constant $C_\sigma$, Lipschitz algebra $\mathrm{Lip}(\sigma)$ and its continuous
  embedding into $BV(\sigma)$, $C^k$ extension spaces, closed and general planar rectangles,
  compact relative neighbourhoods, resolvent quotients, and Colojoară--Foiaş topological
  admissibility predicates.

## Source correspondence

* `acbv-sigma-arxiv_A.tex` (`arXiv:2206.00986v1`):
  * Section 2.5 (`BV_{BG}(\mathbb{T})`, reparametrizations, strictly convex closed curves):
    `unitCircle`, `circleExp`, `eCircleBGVar`, `MemCircleBVBG`, `CircleBVBG`,
    `IsCircleReparam`, `IsStrictlyConvexClosedCurve`.
  * Section 2.6 (convex polygons): `IsAnticlockwiseConvexPolygon`.
  * Section 3.1 (`p1-in-bv`, $AC(\sigma)$, convex joining, zero-set small-variation conjecture):
    `coordRe`, `coordIm`, `coordId`, `polySubalgebra`, `planarAC`,
    `JoinsConvexly`, `JoinsConvexlyAffineLine`, `IsCompactSetNbhdIn`,
    `ZeroSetSmallVariationConjectureOn`, `ZeroSetSmallVariationConjecture`,
    `ACRealAbsClosedOpenProblem`, `ACRealLatticeOpenProblem`.
  * Section 3.2--3.3 (`Lip-fns`, $C_\sigma$, $\mathrm{Lip}(\sigma)$, $C^k(\sigma)$):
    `variationConstant`, `ePlanarLipConst`, `PlanarLip`, `PlanarLip.toPlanarBV`,
    `PlanarLip.norm_toPlanarBV_le`, `MemCkExt`.
  * Section 4--5 (rectangles, compact neighbourhoods, topological admissibility):
    `IsClosedRectangle`, `IsPlanarRectangle`, `IsCompactNbhdIn`, `resolventQuotient`,
    `IsNormalSubalgebra`, `IsAdmissibleSubalgebra`, `IsInverseClosedSubalgebra`,
    `IsTopologicallyAdmissible`.

## Formalization Notes

* Section 3.1 (prose definition preceding `variation-join`): the prose defines two sets
  $\sigma_1, \sigma_2$ to *join convexly* via existence of $\boldsymbol{w} \in \sigma_1 \cap
  \sigma_2$ on the *line* joining $\boldsymbol{x}$ and $\boldsymbol{y}$, whereas the proof of
  `variation-join` requires $\boldsymbol{w}$ on the *line segment*
  $\overline{\boldsymbol{x}\boldsymbol{y}}$; both `JoinsConvexly` (segment) and
  `JoinsConvexlyAffineLine` (infinite line) are defined here for the sharp proof and counterexample
  in `ConvexJoin`.
-/

@[expose] public section

namespace Papers.arxiv_2206_00986

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### Unit circle `𝕋`, Berkson--Gillespie BV algebra, and convex curves/polygons -/

/-- The unit circle `𝕋 = {z ∈ ℂ | ‖z‖ = 1}`. -/
def unitCircle : Set ℂ := Metric.sphere (0 : ℂ) 1

theorem unitCircle_def : unitCircle = Metric.sphere (0 : ℂ) 1 := rfl

@[simp, grind =]
theorem mem_unitCircle {z : ℂ} : z ∈ unitCircle ↔ ‖z‖ = 1 :=
  mem_sphere_zero_iff_norm

/-- Standard angular parametrization `θ ↦ exp(iθ)` taking values in `unitCircle`. -/
def circleExp (θ : ℝ) : unitCircle :=
  ⟨Complex.exp ((θ : ℂ) * Complex.I), by
    rw [mem_unitCircle, Complex.norm_exp_ofReal_mul_I]⟩

@[simp, grind =]
theorem coe_circleExp (θ : ℝ) : (circleExp θ : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) := rfl

/-- Berkson--Gillespie circle variation `var_𝕋(f) = eVariationOn (θ ↦ f(e^{iθ})) [0, 2π]`. -/
def eCircleBGVar (f : unitCircle → ℂ) : ℝ≥0∞ :=
  eVariationOn (fun θ : ℝ ↦ f (circleExp θ)) (Set.Icc 0 (2 * Real.pi))

theorem eCircleBGVar_def (f : unitCircle → ℂ) :
    eCircleBGVar f = eVariationOn (fun θ : ℝ ↦ f (circleExp θ)) (Set.Icc 0 (2 * Real.pi)) := rfl

/-- Membership predicate for Berkson--Gillespie circle BV space `BV_{BG}(𝕋)`. -/
def MemCircleBVBG (f : unitCircle → ℂ) : Prop :=
  eSupNorm (σ := unitCircle) f < ⊤ ∧ eCircleBGVar f < ⊤

theorem memCircleBVBG_iff {f : unitCircle → ℂ} :
    MemCircleBVBG f ↔ eSupNorm (σ := unitCircle) f < ⊤ ∧ eCircleBGVar f < ⊤ := Iff.rfl

theorem memCircleBVBG_const (c : ℂ) : MemCircleBVBG (fun _ : unitCircle ↦ c) := by
  refine ⟨(eSupNorm_le_iff.mpr fun _ ↦ le_rfl).trans_lt ENNReal.coe_lt_top, ?_⟩
  rw [eCircleBGVar_def, eVariationOn.constant_on (subsingleton_of_forall_eq c (by
    rintro _ ⟨_, _, rfl⟩; rfl))]
  exact ENNReal.zero_lt_top

theorem eCircleBGVar_add_le (f g : unitCircle → ℂ) :
    eCircleBGVar (f + g) ≤ eCircleBGVar f + eCircleBGVar g := by
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  calc ∑ i ∈ Finset.range n, edist ((f + g) (circleExp (u (i + 1))))
        ((f + g) (circleExp (u i)))
      ≤ ∑ i ∈ Finset.range n, (edist (f (circleExp (u (i + 1)))) (f (circleExp (u i))) +
          edist (g (circleExp (u (i + 1)))) (g (circleExp (u i)))) :=
        Finset.sum_le_sum fun i _ ↦ edist_add_add_le _ _ _ _
    _ = (∑ i ∈ Finset.range n, edist (f (circleExp (u (i + 1)))) (f (circleExp (u i)))) +
          ∑ i ∈ Finset.range n, edist (g (circleExp (u (i + 1)))) (g (circleExp (u i))) :=
        Finset.sum_add_distrib
    _ ≤ eCircleBGVar f + eCircleBGVar g :=
        add_le_add (eVariationOn.sum_le (f := fun θ ↦ f (circleExp θ)) hu hus)
          (eVariationOn.sum_le (f := fun θ ↦ g (circleExp θ)) hu hus)

theorem eCircleBGVar_neg (f : unitCircle → ℂ) : eCircleBGVar (-f) = eCircleBGVar f := by
  rw [eCircleBGVar_def, eCircleBGVar_def]
  apply le_antisymm
  · refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
    calc ∑ i ∈ Finset.range n, edist ((-f) (circleExp (u (i + 1)))) ((-f) (circleExp (u i)))
        = ∑ i ∈ Finset.range n, edist (f (circleExp (u (i + 1)))) (f (circleExp (u i))) :=
          Finset.sum_congr rfl fun i _ ↦ edist_neg_neg _ _
      _ ≤ eVariationOn (fun θ ↦ f (circleExp θ)) (Set.Icc 0 (2 * Real.pi)) :=
          eVariationOn.sum_le (f := fun θ ↦ f (circleExp θ)) hu hus
  · refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
    calc ∑ i ∈ Finset.range n, edist (f (circleExp (u (i + 1)))) (f (circleExp (u i)))
        = ∑ i ∈ Finset.range n, edist ((-f) (circleExp (u (i + 1)))) ((-f) (circleExp (u i))) :=
          Finset.sum_congr rfl fun i _ ↦ (edist_neg_neg _ _).symm
      _ ≤ eVariationOn (fun θ ↦ (-f) (circleExp θ)) (Set.Icc 0 (2 * Real.pi)) :=
          eVariationOn.sum_le (f := fun θ ↦ (-f) (circleExp θ)) hu hus

theorem eCircleBGVar_smul (α : ℂ) (f : unitCircle → ℂ) :
    eCircleBGVar (α • f) = (‖α‖₊ : ℝ≥0∞) * eCircleBGVar f := by
  have hle : ∀ (β : ℂ) (g : unitCircle → ℂ),
      eCircleBGVar (β • g) ≤ (‖β‖₊ : ℝ≥0∞) * eCircleBGVar g := by
    intro β g
    refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
    calc ∑ i ∈ Finset.range n,
          edist ((β • g) (circleExp (u (i + 1)))) ((β • g) (circleExp (u i)))
        = ∑ i ∈ Finset.range n,
            (‖β‖₊ : ℝ≥0∞) * edist (g (circleExp (u (i + 1)))) (g (circleExp (u i))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Pi.smul_apply, Pi.smul_apply, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
            smul_eq_mul, smul_eq_mul, ← mul_sub, norm_mul, ENNReal.ofReal_mul (norm_nonneg _),
            show ENNReal.ofReal ‖β‖ = (‖β‖₊ : ℝ≥0∞) from by
              rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg β)]; rfl]
      _ = (‖β‖₊ : ℝ≥0∞) *
            ∑ i ∈ Finset.range n, edist (g (circleExp (u (i + 1)))) (g (circleExp (u i))) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (‖β‖₊ : ℝ≥0∞) * eCircleBGVar g :=
          mul_le_mul_right (eVariationOn.sum_le (f := fun θ ↦ g (circleExp θ)) hu hus) _
  rcases eq_or_ne α 0 with rfl | hα
  · rw [zero_smul, nnNorm_zero, ENNReal.coe_zero, zero_mul, eCircleBGVar_def,
      eVariationOn.constant_on (subsingleton_of_forall_eq (0 : ℂ) (by rintro _ ⟨_, _, rfl⟩; rfl))]
  · refine le_antisymm (hle α f) ?_
    have h1 := hle α⁻¹ (α • f)
    rw [inv_smul_smul₀ hα] at h1
    calc (‖α‖₊ : ℝ≥0∞) * eCircleBGVar f
        ≤ (‖α‖₊ : ℝ≥0∞) * ((‖α⁻¹‖₊ : ℝ≥0∞) * eCircleBGVar (α • f)) := mul_le_mul_right h1 _
      _ = (‖α * α⁻¹‖₊ : ℝ≥0∞) * eCircleBGVar (α • f) := by
            rw [← mul_assoc, ← ENNReal.coe_mul, ← nnNorm_mul]
      _ = eCircleBGVar (α • f) := by rw [mul_inv_cancel₀ hα, nnNorm_one, ENNReal.coe_one, one_mul]

theorem eCircleBGVar_mul_le (f g : unitCircle → ℂ) (hf : eSupNorm (σ := unitCircle) f < ⊤)
    (hg : eSupNorm (σ := unitCircle) g < ⊤) :
    eCircleBGVar (f * g) ≤
      eSupNorm (σ := unitCircle) f * eCircleBGVar g +
        eSupNorm (σ := unitCircle) g * eCircleBGVar f := by
  let Cf : ℝ := (eSupNorm (σ := unitCircle) f).toReal
  let Cg : ℝ := (eSupNorm (σ := unitCircle) g).toReal
  have hCf0 : 0 ≤ Cf := ENNReal.toReal_nonneg
  have hCg0 : 0 ≤ Cg := ENNReal.toReal_nonneg
  have hfz : ∀ z, ‖f z‖ ≤ Cf := fun z ↦ by
    simpa using ENNReal.toReal_mono hf.ne (coe_nnnorm_le_eSupNorm (σ := unitCircle) f z)
  have hgz : ∀ z, ‖g z‖ ≤ Cg := fun z ↦ by
    simpa using ENNReal.toReal_mono hg.ne (coe_nnnorm_le_eSupNorm (σ := unitCircle) g z)
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  calc ∑ i ∈ Finset.range n, edist ((f * g) (circleExp (u (i + 1)))) ((f * g) (circleExp (u i)))
      ≤ ∑ i ∈ Finset.range n,
          (ENNReal.ofReal Cf * edist (g (circleExp (u (i + 1)))) (g (circleExp (u i))) +
            ENNReal.ofReal Cg * edist (f (circleExp (u (i + 1)))) (f (circleExp (u i)))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hdecomp : f (circleExp (u (i + 1))) * g (circleExp (u (i + 1))) -
            f (circleExp (u i)) * g (circleExp (u i)) =
            f (circleExp (u (i + 1))) * (g (circleExp (u (i + 1))) - g (circleExp (u i))) +
              (f (circleExp (u (i + 1))) - f (circleExp (u i))) * g (circleExp (u i)) := by ring
        have hnorm : dist ((f * g) (circleExp (u (i + 1)))) ((f * g) (circleExp (u i))) ≤
            Cf * dist (g (circleExp (u (i + 1)))) (g (circleExp (u i))) +
              Cg * dist (f (circleExp (u (i + 1)))) (f (circleExp (u i))) := by
          rw [Pi.mul_apply, Pi.mul_apply, dist_eq_norm, dist_eq_norm, dist_eq_norm, hdecomp]
          refine ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))).trans ?_
          rw [mul_comm ‖f (circleExp (u (i + 1))) - f (circleExp (u i))‖]
          exact add_le_add (mul_le_mul_of_nonneg_right (hfz _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (hgz _) (norm_nonneg _))
        rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_mul hCf0,
          ← ENNReal.ofReal_mul hCg0, ← ENNReal.ofReal_add (mul_nonneg hCf0 dist_nonneg)
            (mul_nonneg hCg0 dist_nonneg)]
        exact ENNReal.ofReal_le_ofReal hnorm
    _ = ENNReal.ofReal Cf *
          (∑ i ∈ Finset.range n, edist (g (circleExp (u (i + 1)))) (g (circleExp (u i)))) +
          ENNReal.ofReal Cg *
          (∑ i ∈ Finset.range n, edist (f (circleExp (u (i + 1)))) (f (circleExp (u i)))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ eSupNorm (σ := unitCircle) f * eCircleBGVar g +
          eSupNorm (σ := unitCircle) g * eCircleBGVar f := by
        rw [ENNReal.ofReal_toReal hf.ne, ENNReal.ofReal_toReal hg.ne]
        exact add_le_add
          (mul_le_mul_right (eVariationOn.sum_le (f := fun θ ↦ g (circleExp θ)) hu hus) _)
          (mul_le_mul_right (eVariationOn.sum_le (f := fun θ ↦ f (circleExp θ)) hu hus) _)

/-- The Berkson--Gillespie normed commutative `ℂ`-algebra `BV_{BG}(𝕋)` of circle functions with
norm `‖f‖ = ‖f‖_∞ + var_𝕋(f)`. -/
structure CircleBVBG where
  /-- Underlying function `𝕋 → ℂ`. -/
  toFun : unitCircle → ℂ
  /-- Membership condition `eSupNorm toFun < ⊤ ∧ eCircleBGVar toFun < ⊤`. -/
  memCircleBVBG' : MemCircleBVBG toFun

namespace CircleBVBG

instance instFunLike : DFunLike CircleBVBG unitCircle (fun _ ↦ ℂ) where
  coe := CircleBVBG.toFun
  coe_injective := fun f g h ↦ by cases f; cases g; congr

@[ext]
theorem ext {f g : CircleBVBG} (h : ∀ z : unitCircle, f z = g z) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem mk_apply (f : unitCircle → ℂ) (hf : MemCircleBVBG f) (z : unitCircle) :
    (⟨f, hf⟩ : CircleBVBG) z = f z := rfl

theorem memCircleBVBG (f : CircleBVBG) : MemCircleBVBG (f : unitCircle → ℂ) := f.memCircleBVBG'

theorem eSupNorm_ne_top (f : CircleBVBG) : eSupNorm (σ := unitCircle) f ≠ ⊤ :=
  f.memCircleBVBG.1.ne

theorem eCircleBGVar_ne_top (f : CircleBVBG) : eCircleBGVar f ≠ ⊤ :=
  f.memCircleBVBG.2.ne

/-- Uniform supremum norm `‖f‖_∞` of `f : CircleBVBG`. -/
def supNorm (f : CircleBVBG) : ℝ :=
  (eSupNorm (σ := unitCircle) f).toReal

/-- Berkson--Gillespie circle variation `var_𝕋(f)` of `f : CircleBVBG`. -/
def variation (f : CircleBVBG) : ℝ :=
  (eCircleBGVar f).toReal

theorem supNorm_def (f : CircleBVBG) : f.supNorm = (eSupNorm (σ := unitCircle) f).toReal := rfl

theorem variation_def (f : CircleBVBG) : f.variation = (eCircleBGVar f).toReal := rfl

theorem supNorm_nonneg (f : CircleBVBG) : 0 ≤ f.supNorm := ENNReal.toReal_nonneg

theorem variation_nonneg (f : CircleBVBG) : 0 ≤ f.variation := ENNReal.toReal_nonneg

theorem norm_apply_le_supNorm (f : CircleBVBG) (z : unitCircle) : ‖f z‖ ≤ f.supNorm := by
  rw [supNorm_def]
  simpa using ENNReal.toReal_mono f.eSupNorm_ne_top (coe_nnnorm_le_eSupNorm (σ := unitCircle) f z)

/-- Constant circle function in `CircleBVBG`. -/
def const (c : ℂ) : CircleBVBG where
  toFun _ := c
  memCircleBVBG' := memCircleBVBG_const c

@[simp, grind =]
theorem const_apply (c : ℂ) (z : unitCircle) : const c z = c := rfl

@[simp, grind =]
theorem variation_const (c : ℂ) : (const c).variation = 0 := by
  rw [variation_def]
  change (eCircleBGVar (fun _ : unitCircle ↦ c)).toReal = 0
  rw [eCircleBGVar_def, eVariationOn.constant_on (subsingleton_of_forall_eq c (by
    rintro _ ⟨_, _, rfl⟩; rfl)), ENNReal.toReal_zero]

instance instZero : Zero CircleBVBG := ⟨const 0⟩
instance instOne : One CircleBVBG := ⟨const 1⟩

instance instAdd : Add CircleBVBG where
  add f g := ⟨⇑f + ⇑g,
    ⟨(eSupNorm_add_le (σ := unitCircle) f g).trans_lt
        (ENNReal.add_lt_top.mpr ⟨f.memCircleBVBG.1, g.memCircleBVBG.1⟩),
      (eCircleBGVar_add_le f g).trans_lt
        (ENNReal.add_lt_top.mpr ⟨f.memCircleBVBG.2, g.memCircleBVBG.2⟩)⟩⟩

instance instNeg : Neg CircleBVBG where
  neg f := ⟨-⇑f, by
    refine ⟨?_, ?_⟩
    · rw [eSupNorm_neg]; exact f.memCircleBVBG.1
    · rw [eCircleBGVar_neg]; exact f.memCircleBVBG.2⟩

instance instSub : Sub CircleBVBG := ⟨fun f g ↦ f + -g⟩

instance instMul : Mul CircleBVBG where
  mul f g := ⟨⇑f * ⇑g,
    ⟨(eSupNorm_mul_le (σ := unitCircle) f g).trans_lt
        (ENNReal.mul_lt_top f.memCircleBVBG.1 g.memCircleBVBG.1),
      (eCircleBGVar_mul_le f g f.memCircleBVBG.1 g.memCircleBVBG.1).trans_lt
        (ENNReal.add_lt_top.mpr
          ⟨ENNReal.mul_lt_top f.memCircleBVBG.1 g.memCircleBVBG.2,
            ENNReal.mul_lt_top g.memCircleBVBG.1 f.memCircleBVBG.2⟩)⟩⟩

instance instSMulComplex : SMul ℂ CircleBVBG where
  smul α f := ⟨α • ⇑f,
    ⟨by rw [eSupNorm_smul]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top f.memCircleBVBG.1,
      by rw [eCircleBGVar_smul]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top f.memCircleBVBG.2⟩⟩

instance instSMulReal : SMul ℝ CircleBVBG where
  smul r f := (r : ℂ) • f

instance instSMulNat : SMul ℕ CircleBVBG where
  smul n f := (n : ℂ) • f

instance instSMulInt : SMul ℤ CircleBVBG where
  smul n f := (n : ℂ) • f

instance instNatCast : NatCast CircleBVBG := ⟨fun n ↦ const n⟩
instance instIntCast : IntCast CircleBVBG := ⟨fun n ↦ const n⟩
instance instPow : Pow CircleBVBG ℕ := ⟨fun f n ↦ npowRec n f⟩

@[simp, grind =] theorem zero_apply (z : unitCircle) : (0 : CircleBVBG) z = 0 := rfl
@[simp, grind =] theorem one_apply (z : unitCircle) : (1 : CircleBVBG) z = 1 := rfl
@[simp, grind =] theorem add_apply (f g : CircleBVBG) (z : unitCircle) :
    (f + g) z = f z + g z := rfl
@[simp, grind =] theorem neg_apply (f : CircleBVBG) (z : unitCircle) : (-f) z = -f z := rfl
@[simp, grind =] theorem sub_apply (f g : CircleBVBG) (z : unitCircle) :
    (f - g) z = f z - g z := rfl
@[simp, grind =] theorem mul_apply (f g : CircleBVBG) (z : unitCircle) :
    (f * g) z = f z * g z := rfl
@[simp, grind =] theorem smul_apply (α : ℂ) (f : CircleBVBG) (z : unitCircle) :
    (α • f) z = α * f z := rfl
@[simp, grind =] theorem real_smul_apply (r : ℝ) (f : CircleBVBG) (z : unitCircle) :
    (r • f) z = (r : ℂ) * f z := rfl
@[simp, grind =] theorem nsmul_apply (n : ℕ) (f : CircleBVBG) (z : unitCircle) :
    (n • f) z = (n : ℂ) * f z := rfl
@[simp, grind =] theorem zsmul_apply (n : ℤ) (f : CircleBVBG) (z : unitCircle) :
    (n • f) z = (n : ℂ) * f z := rfl
@[simp, grind =] theorem natCast_apply (n : ℕ) (z : unitCircle) : (n : CircleBVBG) z = n := rfl
@[simp, grind =] theorem intCast_apply (n : ℤ) (z : unitCircle) : (n : CircleBVBG) z = n := rfl

@[simp, grind =]
theorem pow_apply (f : CircleBVBG) (n : ℕ) (z : unitCircle) : (f ^ n) z = f z ^ n := by
  induction n with
  | zero => change (1 : CircleBVBG) z = f z ^ 0; simp
  | succ k ih => change (f ^ k * f) z = f z ^ (k + 1); rw [mul_apply, ih, pow_succ]

/-- Commutative ring structure on `CircleBVBG`. -/
instance instCommRing : CommRing CircleBVBG :=
  DFunLike.coe_injective.commRing _ rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun n f ↦ funext fun z ↦ by rw [nsmul_apply, Pi.smul_apply, nsmul_eq_mul])
    (fun n f ↦ funext fun z ↦ by rw [zsmul_apply, Pi.smul_apply, zsmul_eq_mul])
    (fun f n ↦ funext (pow_apply f n)) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Norm `‖f‖ = f.supNorm + f.variation` on `CircleBVBG`. -/
instance instNorm : Norm CircleBVBG where
  norm f := f.supNorm + f.variation

theorem norm_def (f : CircleBVBG) : ‖f‖ = f.supNorm + f.variation := rfl

@[simp, grind =]
theorem supNorm_zero : (0 : CircleBVBG).supNorm = 0 := by
  simp [supNorm, show ⇑(0 : CircleBVBG) = 0 from rfl]

@[simp, grind =]
theorem variation_zero : (0 : CircleBVBG).variation = 0 := variation_const 0

@[simp, grind =]
theorem supNorm_neg (f : CircleBVBG) : (-f).supNorm = f.supNorm := by
  simp [supNorm, show ⇑(-f) = -⇑f from rfl]

@[simp, grind =]
theorem variation_neg (f : CircleBVBG) : (-f).variation = f.variation := by
  rw [variation_def, variation_def]
  change (eCircleBGVar (-⇑f)).toReal = (eCircleBGVar ⇑f).toReal
  rw [eCircleBGVar_neg]

theorem supNorm_add_le (f g : CircleBVBG) : (f + g).supNorm ≤ f.supNorm + g.supNorm := by
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨f.eSupNorm_ne_top, g.eSupNorm_ne_top⟩)
    (eSupNorm_add_le (σ := unitCircle) f g)
  rwa [ENNReal.toReal_add f.eSupNorm_ne_top g.eSupNorm_ne_top] at h

theorem variation_add_le (f g : CircleBVBG) : (f + g).variation ≤ f.variation + g.variation := by
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨f.eCircleBGVar_ne_top, g.eCircleBGVar_ne_top⟩)
    (eCircleBGVar_add_le (f : unitCircle → ℂ) g)
  rwa [ENNReal.toReal_add f.eCircleBGVar_ne_top g.eCircleBGVar_ne_top] at h

theorem supNorm_mul_le (f g : CircleBVBG) : (f * g).supNorm ≤ f.supNorm * g.supNorm := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top f.eSupNorm_ne_top g.eSupNorm_ne_top)
    (eSupNorm_mul_le (σ := unitCircle) f g)
  rwa [ENNReal.toReal_mul] at h

theorem variation_mul_le (f g : CircleBVBG) :
    (f * g).variation ≤ f.supNorm * g.variation + g.supNorm * f.variation := by
  have h1 : eSupNorm (σ := unitCircle) f * eCircleBGVar g ≠ ⊤ :=
    ENNReal.mul_ne_top f.eSupNorm_ne_top g.eCircleBGVar_ne_top
  have h2 : eSupNorm (σ := unitCircle) g * eCircleBGVar f ≠ ⊤ :=
    ENNReal.mul_ne_top g.eSupNorm_ne_top f.eCircleBGVar_ne_top
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
    (eCircleBGVar_mul_le f g f.memCircleBVBG.1 g.memCircleBVBG.1)
  rwa [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul] at h

theorem norm_mul_le (f g : CircleBVBG) : ‖f * g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [norm_def, norm_def, norm_def]
  nlinarith [supNorm_mul_le f g, variation_mul_le f g, f.variation_nonneg, g.variation_nonneg]

@[simp, grind =]
theorem supNorm_smul (α : ℂ) (f : CircleBVBG) : (α • f).supNorm = ‖α‖ * f.supNorm := by
  rw [supNorm_def, supNorm_def]
  change (eSupNorm (σ := unitCircle) (α • ⇑f)).toReal = _
  rw [eSupNorm_smul, ENNReal.toReal_mul]; simp

@[simp, grind =]
theorem variation_smul (α : ℂ) (f : CircleBVBG) : (α • f).variation = ‖α‖ * f.variation := by
  rw [variation_def, variation_def]
  change (eCircleBGVar (α • ⇑f)).toReal = _
  rw [eCircleBGVar_smul, ENNReal.toReal_mul]; simp

/-- Normed commutative ring structure on `CircleBVBG`. -/
instance instNormedCommRing : NormedCommRing CircleBVBG where
  __ := instCommRing
  dist f g := ‖f - g‖
  dist_self f := by rw [sub_self, norm_def, supNorm_zero, variation_zero, add_zero]
  dist_comm f g := by rw [← neg_sub g f, norm_def, norm_def, supNorm_neg, variation_neg]
  dist_triangle f g h := by
    rw [show f - h = (f - g) + (g - h) by abel, norm_def, norm_def, norm_def]
    linarith [supNorm_add_le (f - g) (g - h), variation_add_le (f - g) (g - h)]
  dist_eq f g := by
    change ‖f - g‖ = ‖-f + g‖
    rw [show -f + g = -(f - g) by abel, norm_def, norm_def, supNorm_neg, variation_neg]
  edist_dist f g := rfl
  eq_of_dist_eq_zero {f g} h := by
    rw [norm_def] at h
    have hsup : (f - g).supNorm = 0 := by
      linarith [(f - g).supNorm_nonneg, (f - g).variation_nonneg]
    ext z
    have hz := (f - g).norm_apply_le_supNorm z
    rw [hsup, sub_apply, norm_le_zero_iff, sub_eq_zero] at hz
    exact hz
  norm_mul_le f g := norm_mul_le f g
  mul_comm := instCommRing.mul_comm

/-- Real module structure on `CircleBVBG`. -/
instance instModuleReal : Module ℝ CircleBVBG :=
  DFunLike.coe_injective.module ℝ
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun r f ↦ funext fun z ↦ by
      change (r • f) z = r • f z
      rw [real_smul_apply, Complex.real_smul])

/-- Complex module structure on `CircleBVBG`. -/
instance instModuleComplex : Module ℂ CircleBVBG :=
  DFunLike.coe_injective.module ℂ
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

/-- `ℂ`-algebra structure on `CircleBVBG`. -/
instance instAlgebraComplex : Algebra ℂ CircleBVBG where
  algebraMap :=
    { toFun := const, map_one' := rfl,
      map_mul' := fun _ _ ↦ ext fun _ ↦ rfl,
      map_zero' := rfl,
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl }
  commutes' _ _ := mul_comm _ _
  smul_def' α f := ext fun z ↦ by
    change α * f z = const α z * f z
    rw [const_apply]

/-- `ℝ`-algebra structure on `CircleBVBG`. -/
instance instAlgebraReal : Algebra ℝ CircleBVBG where
  algebraMap := RingHom.comp
    { toFun := const, map_one' := rfl,
      map_mul' := fun _ _ ↦ ext fun _ ↦ rfl,
      map_zero' := rfl,
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl }
    (algebraMap ℝ ℂ)
  commutes' _ _ := mul_comm _ _
  smul_def' r f := ext fun z ↦ by
    change (r : ℂ) * f z = const (r : ℂ) z * f z
    rw [const_apply]

/-- Scalar tower compatibility `ℝ → ℂ → CircleBVBG`. -/
instance instIsScalarTower : IsScalarTower ℝ ℂ CircleBVBG where
  smul_assoc r α f := ext fun z ↦ by
    change ((r : ℂ) * α) * f z = (r : ℂ) * (α * f z)
    ring

/-- `CircleBVBG` is a normed `ℂ`-algebra. -/
instance instNormedAlgebraComplex : NormedAlgebra ℂ CircleBVBG where
  norm_smul_le α f := by
    change (α • f).supNorm + (α • f).variation ≤ ‖α‖ * (f.supNorm + f.variation)
    rw [supNorm_smul, variation_smul, mul_add]

/-- `CircleBVBG` is a normed `ℝ`-algebra. -/
instance instNormedAlgebraReal : NormedAlgebra ℝ CircleBVBG where
  norm_smul_le r f := by
    change ‖r • f‖ ≤ ‖r‖ * ‖f‖
    rw [show r • f = (r : ℂ) • f from rfl, norm_smul, Complex.norm_real]

/-- `‖(1 : CircleBVBG)‖ = 1`. -/
instance instNormOneClass : NormOneClass CircleBVBG where
  norm_one := by
    have : Nonempty unitCircle := ⟨circleExp 0⟩
    rw [norm_def]
    have h1 : (1 : CircleBVBG).supNorm = 1 := by
      simp [supNorm, show ⇑(1 : CircleBVBG) = fun _ ↦ (1 : ℂ) from rfl, eSupNorm_const]
    have h2 : (1 : CircleBVBG).variation = 0 := variation_const 1
    linarith

end CircleBVBG

/-- An orientation-preserving continuous bijection `τ : 𝕋 → 𝕋` (a reparametrization of `𝕋` in
Section 2.5): a homeomorphism `τ : unitCircle ≃ₜ unitCircle` whose lift to `ℝ` is strictly
increasing with period increment `2π`. -/
def IsCircleReparam (τ : unitCircle ≃ₜ unitCircle) : Prop :=
  ∃ ψ : ℝ → ℝ, StrictMono ψ ∧ Continuous ψ ∧ (∀ t, ψ (t + 2 * Real.pi) = ψ t + 2 * Real.pi) ∧
    ∀ t, τ (circleExp t) = circleExp (ψ t)

/-- A compact subset `σ ⊆ ℂ` is a strictly convex closed curve (Section 2.5) if `σ` is the
boundary of a compact convex body `K ⊆ ℂ` with nonempty interior such that `K` is strictly convex
(every open segment between distinct points of `K` lies in `interior K`). -/
def IsStrictlyConvexClosedCurve (σ : Set ℂ) : Prop :=
  ∃ K : Set ℂ, IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
    (∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      a • x + b • y ∈ interior K) ∧
    σ = frontier K

/-- A finite tuple `z : Fin m → ℂ` lists the vertices of a convex polygon in anticlockwise order
around its boundary (Section 2.6) if `3 ≤ m`, `z` is injective, the vertices are distinct extreme
points of `K = convexHull ℝ (Set.range z)`, and around some interior basepoint `c ∈ interior K`
the arguments of `z i - c` advance strictly counterclockwise around `𝕋`. -/
def IsAnticlockwiseConvexPolygon {m : ℕ} (z : Fin m → ℂ) : Prop :=
  ∃ hm : 3 ≤ m, Function.Injective z ∧
    (∀ i : Fin m, z i ∉ convexHull ℝ (z '' {j | j ≠ i})) ∧
    ∃ c ∈ interior (convexHull ℝ (Set.range z)),
      ∃ θ : Fin m → ℝ, StrictMono θ ∧ θ ⟨m - 1, by omega⟩ - θ ⟨0, by omega⟩ < 2 * Real.pi ∧
        ∀ i : Fin m, z i = c + (‖z i - c‖ : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I)

/-! ### Polynomial subalgebra `𝒫₂(σ)`, `AC(σ)`, convex joining, Lipschitz, `Cᵏ`, admissibility -/

private lemma sum_abs_sub_le_range_mul_crossing {m : ℕ} (x : Fin (m + 1) → ℝ)
    (a b : ℝ) (ha : ∀ i, a ≤ x i) (hb : ∀ i, x i ≤ b) (hab : a ≤ b)
    (K : ℕ) (hcross : ∀ r ∈ Set.Ioo a b,
      (Finset.univ.filter fun j : Fin m ↦ (x j.castSucc - r) * (x j.succ - r) < 0).card ≤ K) :
    ∑ j : Fin m, |x j.succ - x j.castSucc| ≤ (b - a) * K := by
  classical
  let pts : Finset ℝ := {a, b} ∪ Finset.univ.image x
  let L : List ℝ := pts.sort (· ≤ ·)
  have hL_sorted : L.SortedLT := pts.sortedLT_sort
  have hL_ne : L ≠ [] := by
    intro hnil
    have hmem : a ∈ L := (pts.mem_sort (· ≤ ·)).mpr (Finset.mem_union_left _ (by simp))
    rw [hnil] at hmem; simp at hmem
  have hL_len : 0 < L.length := List.length_pos_of_ne_nil hL_ne
  have hL0 : L[0] = a := by
    have ha_mem : a ∈ pts := Finset.mem_union_left _ (by simp)
    have h0 := Finset.sorted_zero_eq_min' (s := pts) (h := hL_len)
    have hmin : pts.min' (Finset.card_pos.1 <| by rwa [Finset.length_sort] at hL_len) = a := by
      refine le_antisymm (Finset.min'_le _ _ ha_mem) ?_
      rw [Finset.le_min'_iff]
      intro y hy
      simp only [pts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at hy
      rcases hy with (rfl | rfl) | ⟨i, rfl⟩
      · exact le_rfl
      · exact hab
      · exact ha i
    exact h0.trans hmin
  have hL_last : L[L.length - 1] = b := by
    have hb_mem : b ∈ pts := Finset.mem_union_left _ (by simp)
    have hlast_pos : L.length - 1 < L.length := Nat.sub_lt hL_len Nat.one_pos
    have hlast := Finset.sorted_last_eq_max' (s := pts) (h := hlast_pos)
    have hmax : pts.max' (by
        rw [Finset.length_sort] at hlast_pos
        exact Finset.card_pos.1 (lt_of_le_of_lt bot_le hlast_pos)) = b := by
      refine le_antisymm ?_ (Finset.le_max' _ _ hb_mem)
      rw [Finset.max'_le_iff]
      intro y hy
      simp only [pts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at hy
      rcases hy with (rfl | rfl) | ⟨i, rfl⟩
      · exact hab
      · exact le_rfl
      · exact hb i
    exact hlast.trans hmax
  have hL_strict : ∀ ⦃p q : Fin L.length⦄, p < q → L[p.val] < L[q.val] :=
    fun p q hpq ↦ hL_sorted.pairwise.rel_get_of_lt hpq
  have hL_mono : ∀ ⦃p q : Fin L.length⦄, p ≤ q → L[p.val] ≤ L[q.val] :=
    fun p q hpq ↦ by
      rcases eq_or_lt_of_le hpq with rfl | hlt
      · exact le_rfl
      · exact (hL_strict hlt).le
  have hL_mem : ∀ y ∈ pts, ∃ p : Fin L.length, L[p.val] = y := fun y hy ↦ by
    have hyL : y ∈ L := (pts.mem_sort (· ≤ ·)).mpr hy
    obtain ⟨p, hp, hpy⟩ := List.getElem_of_mem hyL
    exact ⟨⟨p, hp⟩, hpy⟩
  have h_seg_eq : ∀ j : Fin m, |x j.succ - x j.castSucc| =
      ∑ k : Fin (L.length - 1),
        if min (x j.castSucc) (x j.succ) ≤ L[k.val] ∧ L[k.val + 1] ≤ max (x j.castSucc) (x j.succ)
        then L[k.val + 1] - L[k.val] else 0 := by
    intro j
    let lo := min (x j.castSucc) (x j.succ)
    let hi := max (x j.castSucc) (x j.succ)
    have hlo_mem : lo ∈ pts := by
      rcases min_choice (x j.castSucc) (x j.succ) with h | h
      · change min (x j.castSucc) (x j.succ) ∈ pts
        rw [h]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · change min (x j.castSucc) (x j.succ) ∈ pts
        rw [h]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hhi_mem : hi ∈ pts := by
      rcases max_choice (x j.castSucc) (x j.succ) with h | h
      · change max (x j.castSucc) (x j.succ) ∈ pts
        rw [h]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · change max (x j.castSucc) (x j.succ) ∈ pts
        rw [h]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    obtain ⟨p, hp⟩ := hL_mem lo hlo_mem
    obtain ⟨q, hq⟩ := hL_mem hi hhi_mem
    have hpq : p.val ≤ q.val := by
      by_contra hlt
      have hqp : q < p := lt_of_not_ge hlt
      have : hi < lo := by rw [← hp, ← hq]; exact hL_strict hqp
      exact not_le_of_gt this min_le_max
    have hfilter : ∀ k : Fin (L.length - 1),
        (lo ≤ L[k.val] ∧ L[k.val + 1] ≤ hi) ↔ (p.val ≤ k.val ∧ k.val + 1 ≤ q.val) := by
      intro k
      constructor
      · intro ⟨h1, h2⟩
        constructor
        · by_contra hlt
          have hkp : (⟨k.val, by omega⟩ : Fin L.length) < p := by simp [Fin.lt_def]; omega
          have := hL_strict hkp
          linarith [hp]
        · by_contra hlt
          have hqk : q < ⟨k.val + 1, by omega⟩ := by simp [Fin.lt_def]; omega
          have := hL_strict hqk
          linarith [hq]
      · intro ⟨h1, h2⟩
        exact ⟨hp ▸ hL_mono (show p ≤ ⟨k.val, by omega⟩ from h1),
          hq ▸ hL_mono (show (⟨k.val + 1, by omega⟩ : Fin L.length) ≤ q from h2)⟩
    have hsum_val : ∀ (n : ℕ) (hn : n < L.length) (hn0 : p.val ≤ n),
        (∑ k : Fin (L.length - 1),
          if p.val ≤ k.val ∧ k.val + 1 ≤ n then L[k.val + 1] - L[k.val] else 0) =
          L[n] - L[p.val] := by
      intro n hn hn0
      induction n, hn0 using Nat.le_induction with
      | base =>
        simp only [sub_self]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [ite_eq_right_iff]
        intro ⟨hk1, hk2⟩; omega
      | succ n hpn ih =>
        have hn_prev : n < L.length := by omega
        have ih' := ih hn_prev
        have hsplit : ∀ k : Fin (L.length - 1),
            (if p.val ≤ k.val ∧ k.val + 1 ≤ n + 1 then L[k.val + 1] - L[k.val] else 0) =
              (if p.val ≤ k.val ∧ k.val + 1 ≤ n then L[k.val + 1] - L[k.val] else 0) +
                (if k.val = n then L[k.val + 1] - L[k.val] else 0) := by
          intro k
          by_cases hk : k.val = n
          · subst hk
            simp [hpn]
          · have hiff : (p.val ≤ k.val ∧ k.val + 1 ≤ n + 1) ↔
                (p.val ≤ k.val ∧ k.val + 1 ≤ n) := by omega
            simp only [hk, ↓reduceIte, add_zero]
            rw [ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)]
        simp_rw [hsplit, Finset.sum_add_distrib, ih']
        have hsingle : (∑ k : Fin (L.length - 1),
            if k.val = n then L[k.val + 1] - L[k.val] else 0) = L[n + 1] - L[n] := by
          have hn_lt : n < L.length - 1 := by omega
          rw [Finset.sum_eq_single ⟨n, hn_lt⟩]
          · simp
          · intro k _ hk
            have hne : k.val ≠ n := fun h ↦ hk (Fin.ext h)
            simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hsingle]; ring
    have hdiff : |x j.succ - x j.castSucc| = hi - lo := by
      rcases le_total (x j.castSucc) (x j.succ) with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        dsimp [hi, lo]
        rw [max_eq_right hle, min_eq_left hle]
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        dsimp [hi, lo]
        rw [max_eq_left hle, min_eq_right hle]
    rw [hdiff]
    calc (hi - lo)
        = (∑ k : Fin (L.length - 1),
            if p.val ≤ k.val ∧ k.val + 1 ≤ q.val then L[k.val + 1] - L[k.val] else 0) := by
          rw [hsum_val q.val q.isLt hpq, hq, hp]
      _ = ∑ k : Fin (L.length - 1),
            if lo ≤ L[k.val] ∧ L[k.val + 1] ≤ hi then L[k.val + 1] - L[k.val] else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp_rw [← hfilter k]
  calc ∑ j : Fin m, |x j.succ - x j.castSucc|
      = ∑ j : Fin m, ∑ k : Fin (L.length - 1),
          if min (x j.castSucc) (x j.succ) ≤ L[k.val] ∧
              L[k.val + 1] ≤ max (x j.castSucc) (x j.succ)
          then L[k.val + 1] - L[k.val] else 0 := Finset.sum_congr rfl fun j _ ↦ h_seg_eq j
    _ = ∑ k : Fin (L.length - 1), ∑ j : Fin m,
          if min (x j.castSucc) (x j.succ) ≤ L[k.val] ∧
              L[k.val + 1] ≤ max (x j.castSucc) (x j.succ)
          then L[k.val + 1] - L[k.val] else 0 := Finset.sum_comm
    _ = ∑ k : Fin (L.length - 1),
          ((Finset.univ.filter fun j : Fin m ↦
            min (x j.castSucc) (x j.succ) ≤ L[k.val] ∧
              L[k.val + 1] ≤ max (x j.castSucc) (x j.succ)).card : ℝ) *
            (L[k.val + 1] - L[k.val]) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k : Fin (L.length - 1), (K : ℝ) * (L[k.val + 1] - L[k.val]) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hk_lt : L[k.val] < L[k.val + 1] :=
          hL_strict (show (⟨k.val, by omega⟩ : Fin L.length) < ⟨k.val + 1, by omega⟩ by
            simp [Fin.lt_def])
        have ha_le : a ≤ L[k.val] :=
          hL0.symm.trans_le (hL_mono (show (⟨0, by omega⟩ : Fin L.length) ≤ ⟨k.val, by omega⟩ by
            simp [Fin.le_def]))
        have hb_ge : L[k.val + 1] ≤ b :=
          (hL_mono (show (⟨k.val + 1, by omega⟩ : Fin L.length) ≤
            ⟨L.length - 1, by omega⟩ by simp [Fin.le_def])).trans_eq hL_last
        let mid := (L[k.val] + L[k.val + 1]) / 2
        have hmid_mem : mid ∈ Set.Ioo a b :=
          ⟨show a < (L[k.val] + L[k.val + 1]) / 2 by linarith,
           show (L[k.val] + L[k.val + 1]) / 2 < b by linarith⟩
        have hsub : (Finset.univ.filter fun j : Fin m ↦
              min (x j.castSucc) (x j.succ) ≤ L[k.val] ∧
                L[k.val + 1] ≤ max (x j.castSucc) (x j.succ)) ⊆
            (Finset.univ.filter fun j : Fin m ↦
              (x j.castSucc - mid) * (x j.succ - mid) < 0) := by
          intro j hj
          rw [Finset.mem_filter] at hj ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have h1 := hj.2.1
          have h2 := hj.2.2
          have hmid1 : L[k.val] < mid := by dsimp [mid]; linarith
          have hmid2 : mid < L[k.val + 1] := by dsimp [mid]; linarith
          rcases le_total (x j.castSucc) (x j.succ) with hle | hle
          · rw [min_eq_left hle] at h1
            rw [max_eq_right hle] at h2
            exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
          · rw [min_eq_right hle] at h1
            rw [max_eq_left hle] at h2
            exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
        have hcard : (Finset.univ.filter fun j : Fin m ↦
            min (x j.castSucc) (x j.succ) ≤ L[k.val] ∧
              L[k.val + 1] ≤ max (x j.castSucc) (x j.succ)).card ≤ K :=
          (Finset.card_le_card hsub).trans (hcross mid hmid_mem)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sub_nonneg.mpr hk_lt.le)
    _ = (b - a) * K := by
        rw [← Finset.mul_sum, mul_comm]
        congr 1
        let g : ℕ → ℝ := fun k ↦ if hk : k < L.length then L[k]'hk else 0
        have hg : ∀ (k : ℕ) (hk : k < L.length), g k = L[k]'hk := fun k hk ↦ by simp [g, hk]
        have hsum_eq : (∑ k : Fin (L.length - 1), (L[k.val + 1] - L[k.val])) =
            ∑ k ∈ Finset.range (L.length - 1), (g (k + 1) - g k) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hg (k.val + 1) (by omega), hg k.val (by omega)]
        rw [hsum_eq, Finset.sum_range_sub g,
          hg (L.length - 1) (Nat.sub_lt hL_len Nat.one_pos), hg 0 hL_len, hL_last, hL0]

private lemma ePlanarVar_proj_coord_le {σ : Set ℂ} (hσ : Bornology.IsBounded σ)
    (proj : ℂ → ℝ) (hproj_norm : ∀ z : ℂ, |proj z| ≤ ‖z‖)
    (hline : ∀ r : ℝ, ∃ ℓ : PlanarLine,
      ∀ w w' : ℂ, ℓ.SOppSide w w' ↔ (proj w - r) * (proj w' - r) < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ eSupNorm (fun z : σ ↦ (proj z : ℂ)) ≤ ENNReal.ofReal C ∧
      ePlanarVar (fun z : σ ↦ (proj z : ℂ)) ≤ ENNReal.ofReal (2 * C) := by
  obtain ⟨R, hR⟩ := hσ.subset_closedBall 0
  let R' := max R 0
  have hR'0 : 0 ≤ R' := le_max_right R 0
  have hbound : ∀ z : σ, |proj z| ≤ R' := fun z ↦
    (hproj_norm z).trans ((mem_closedBall_zero_iff.mp (hR z.2)).trans (le_max_left R 0))
  refine ⟨R', hR'0, ?_, ?_⟩
  · refine eSupNorm_le_iff.mpr fun z ↦ ?_
    have hnz : ‖((proj z : ℝ) : ℂ)‖ ≤ R' := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hbound z
    rw [show (‖((proj z : ℝ) : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖((proj z : ℝ) : ℂ)‖ from by
      rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl]
    exact ENNReal.ofReal_le_ofReal hnz
  · classical
    refine ePlanarVar_le_iff.mpr fun S hS ↦ ?_
    rcases S with _ | ⟨x₀, rest⟩
    · exact absurd rfl hS
    · rcases rest with _ | ⟨x₁, tail⟩
      · simp
      · set S' : List σ := x₀ :: x₁ :: tail
        let m : ℕ := S'.length - 1
        have hm_eq : S'.length = m + 1 := by simp [S', m]
        let x : Fin (m + 1) → ℝ := fun i ↦ proj (S'[i.val]'(by omega) : ℂ)
        have ha : ∀ i, -R' ≤ x i := fun i ↦ (abs_le.mp (hbound _)).1
        have hb : ∀ i, x i ≤ R' := fun i ↦ (abs_le.mp (hbound _)).2
        have hcross : ∀ r ∈ Set.Ioo (-R') R',
            (Finset.univ.filter fun j : Fin m ↦ (x j.castSucc - r) * (x j.succ - r) < 0).card ≤
              vf (S'.map Subtype.val) := by
          intro r _
          obtain ⟨ℓ, hℓ⟩ := hline r
          have hcard : (Finset.univ.filter fun j : Fin m ↦
                (x j.castSucc - r) * (x j.succ - r) < 0).card ≤
              (Finset.univ.filter fun j : Fin ((S'.map Subtype.val).length - 1) ↦
                IsCrossingSegment (S'.map Subtype.val) ℓ j.val).card := by
            refine Finset.card_le_card_of_injOn
              (fun j ↦ (⟨j.val, by simp [S', m] at j ⊢; omega⟩ :
                Fin ((S'.map Subtype.val).length - 1))) ?_ ?_
            · intro j hj
              rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              have hj_lt : j.val + 1 < (S'.map Subtype.val).length := by
                simp [S', m] at j ⊢; omega
              refine ⟨hj_lt, Or.inl ?_⟩
              rw [hℓ]
              simpa [x] using hj.2
            · intro i _ j _ hij; exact Fin.ext (Fin.mk.inj hij)
          have hlen2 : 2 ≤ (S'.map Subtype.val).length := by simp [S']
          rw [← vfLine_eq_card_filter hlen2] at hcard
          exact hcard.trans (vfLine_le_vf _ ℓ)
        have hsum := sum_abs_sub_le_range_mul_crossing x (-R') R' ha hb (by linarith)
          (vf (S'.map Subtype.val)) hcross
        have hcvar : cvar (fun z : σ ↦ (proj z : ℂ)) S' ≤ 2 * R' * vf (S'.map Subtype.val) := by
          rw [cvar_def]
          have heq : (∑ i : Fin (S'.length - 1),
              ‖((proj (S'[i.val + 1] : ℂ) : ℂ)) - (proj (S'[i.val] : ℂ) : ℂ)‖) =
              ∑ j : Fin m, |x j.succ - x j.castSucc| := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            rfl
          rw [heq]
          linarith [hsum]
        have hvf_pos : (0 : ℝ) < vf (S'.map Subtype.val) := by
          exact_mod_cast vf_pos_of_ne_nil (by simp [S'])
        exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hvf_pos).mpr hcvar)

/-- The real-coordinate function `p_x(x + iy) = x` in `PlanarBV σ`. -/
def coordRe (σ : Set ℂ) (hσ : Bornology.IsBounded σ) : PlanarBV σ :=
  ⟨fun z ↦ ((z : ℂ).re : ℂ), by
    obtain ⟨C, _, hsup, hvar⟩ := ePlanarVar_proj_coord_le (σ := σ) hσ Complex.re
      Complex.abs_re_le_norm (fun r ↦ ⟨PlanarLine.vertical r, PlanarLine.vertical_sOppSide_iff r⟩)
    exact memPlanarBV_iff_lt_top.mpr
      ⟨hsup.trans_lt ENNReal.ofReal_lt_top, hvar.trans_lt ENNReal.ofReal_lt_top⟩⟩

/-- The imaginary-coordinate function `p_y(x + iy) = y` in `PlanarBV σ`. -/
def coordIm (σ : Set ℂ) (hσ : Bornology.IsBounded σ) : PlanarBV σ :=
  ⟨fun z ↦ ((z : ℂ).im : ℂ), by
    obtain ⟨C, _, hsup, hvar⟩ := ePlanarVar_proj_coord_le (σ := σ) hσ Complex.im
      Complex.abs_im_le_norm
      (fun r ↦ ⟨PlanarLine.horizontal r, PlanarLine.horizontal_sOppSide_iff r⟩)
    exact memPlanarBV_iff_lt_top.mpr
      ⟨hsup.trans_lt ENNReal.ofReal_lt_top, hvar.trans_lt ENNReal.ofReal_lt_top⟩⟩

/-- The coordinate identity function `ζ(z) = z` in `PlanarBV σ`. -/
def coordId (σ : Set ℂ) (hσ : Bornology.IsBounded σ) : PlanarBV σ :=
  coordRe σ hσ + Complex.I • coordIm σ hσ

@[simp, grind =]
theorem coordRe_apply (σ : Set ℂ) (hσ : Bornology.IsBounded σ) (z : σ) :
    coordRe σ hσ z = ((z : ℂ).re : ℂ) := rfl

@[simp, grind =]
theorem coordIm_apply (σ : Set ℂ) (hσ : Bornology.IsBounded σ) (z : σ) :
    coordIm σ hσ z = ((z : ℂ).im : ℂ) := rfl

@[simp, grind =]
theorem coordId_apply (σ : Set ℂ) (hσ : Bornology.IsBounded σ) (z : σ) :
    coordId σ hσ z = (z : ℂ) := by
  change ((z : ℂ).re : ℂ) + Complex.I * ((z : ℂ).im : ℂ) = (z : ℂ)
  rw [mul_comm Complex.I, Complex.re_add_im]

/-- The algebra `𝒫₂(σ)` of complex polynomials in `x` and `y` (`z` and `z̄`), generated over `ℂ` by
`coordRe σ hσ` and `coordIm σ hσ` inside `PlanarBV σ`. -/
def polySubalgebra (σ : Set ℂ) (hσ : Bornology.IsBounded σ) : Subalgebra ℂ (PlanarBV σ) :=
  Algebra.adjoin ℂ {coordRe σ hσ, coordIm σ hσ}

/-- The Banach algebra `AC(σ)` of absolutely continuous functions on `σ`, defined as the norm
closure of `𝒫₂(σ)` inside `PlanarBV σ`. -/
def planarAC (σ : Set ℂ) (hσ : Bornology.IsBounded σ) : Subalgebra ℂ (PlanarBV σ) :=
  (polySubalgebra σ hσ).topologicalClosure

/-- Two planar sets `σ₁, σ₂ ⊆ ℂ` join convexly if for every `x ∈ σ₁ \ σ₂` and `y ∈ σ₂ \ σ₁`,
the closed line segment `segment ℝ x y` intersects `σ₁ ∩ σ₂`. -/
def JoinsConvexly (σ₁ σ₂ : Set ℂ) : Prop :=
  ∀ x ∈ σ₁ \ σ₂, ∀ y ∈ σ₂ \ σ₁, ∃ w ∈ segment ℝ x y, w ∈ σ₁ ∩ σ₂

@[simp, grind =]
theorem joinsConvexly_iff {σ₁ σ₂ : Set ℂ} :
    JoinsConvexly σ₁ σ₂ ↔
      ∀ x ∈ σ₁ \ σ₂, ∀ y ∈ σ₂ \ σ₁, ∃ w ∈ segment ℝ x y, w ∈ σ₁ ∩ σ₂ := Iff.rfl

/-- Literal infinite-line variant of `JoinsConvexly` in which `segment ℝ x y` is replaced by the
full affine line `affineSpan ℝ {x, y}`. -/
def JoinsConvexlyAffineLine (σ₁ σ₂ : Set ℂ) : Prop :=
  ∀ x ∈ σ₁ \ σ₂, ∀ y ∈ σ₂ \ σ₁, ∃ w ∈ affineSpan ℝ ({x, y} : Set ℂ), w ∈ σ₁ ∩ σ₂

@[simp, grind =]
theorem joinsConvexlyAffineLine_iff {σ₁ σ₂ : Set ℂ} :
    JoinsConvexlyAffineLine σ₁ σ₂ ↔
      ∀ x ∈ σ₁ \ σ₂, ∀ y ∈ σ₂ \ σ₁, ∃ w ∈ affineSpan ℝ ({x, y} : Set ℂ), w ∈ σ₁ ∩ σ₂ := Iff.rfl

/-- `U` is a compact neighbourhood of `Z ⊆ σ` with respect to `σ` if `Z ⊆ σ` and
`U = σ ∩ closure V` for some open set `V ⊆ ℂ` containing `Z`. -/
def IsCompactSetNbhdIn (σ Z U : Set ℂ) : Prop :=
  Z ⊆ σ ∧ ∃ V : Set ℂ, IsOpen V ∧ Z ⊆ V ∧ U = σ ∩ closure V

@[simp, grind =]
theorem isCompactSetNbhdIn_iff {σ Z U : Set ℂ} :
    IsCompactSetNbhdIn σ Z U ↔ Z ⊆ σ ∧ ∃ V : Set ℂ, IsOpen V ∧ Z ⊆ V ∧ U = σ ∩ closure V :=
  Iff.rfl

theorem IsCompactSetNbhdIn.subset {σ Z U : Set ℂ} (hU : IsCompactSetNbhdIn σ Z U) :
    U ⊆ σ := by
  obtain ⟨_, _, _, _, rfl⟩ := isCompactSetNbhdIn_iff.mp hU
  exact Set.inter_subset_left

theorem IsCompactSetNbhdIn.isCompact {σ Z U : Set ℂ} (hσ : IsCompact σ)
    (hU : IsCompactSetNbhdIn σ Z U) : IsCompact U := by
  obtain ⟨_, _, _, _, rfl⟩ := isCompactSetNbhdIn_iff.mp hU
  exact hσ.inter_right isClosed_closure

/-- Per-set form of the open zero-set small-variation conjecture on a compact planar set `σ`
(Section 3.1): for every `f ∈ AC(σ)` and every `ε > 0`, there exists a compact relative
neighbourhood `U = σ ∩ closure V` of the zero locus `Z(f) = {z ∈ σ | f(z) = 0}` such that
`var(f, U) < ε`. -/
def ZeroSetSmallVariationConjectureOn (σ : Set ℂ) (hσ : IsCompact σ) : Prop :=
  ∀ f ∈ planarAC σ hσ.isBounded, ∀ ε : ℝ, 0 < ε →
    ∃ (U : Set ℂ) (hU : IsCompactSetNbhdIn σ {z : ℂ | ∃ hz : z ∈ σ, f ⟨z, hz⟩ = 0} U),
      ePlanarVar (σ := U) (fun w ↦ f ⟨w.1, hU.subset w.2⟩) < ENNReal.ofReal ε

@[simp, grind =]
theorem zeroSetSmallVariationConjectureOn_iff (σ : Set ℂ) (hσ : IsCompact σ) :
    ZeroSetSmallVariationConjectureOn σ hσ ↔
      ∀ f ∈ planarAC σ hσ.isBounded, ∀ ε : ℝ, 0 < ε →
        ∃ (U : Set ℂ) (hU : IsCompactSetNbhdIn σ {z : ℂ | ∃ hz : z ∈ σ, f ⟨z, hz⟩ = 0} U),
          ePlanarVar (σ := U) (fun w ↦ f ⟨w.1, hU.subset w.2⟩) < ENNReal.ofReal ε := Iff.rfl

/-- Open zero-set small-variation conjecture (Section 3.1): for every nonempty compact planar
set `σ ⊆ ℂ`, every `f ∈ AC(σ)`, and every `ε > 0`, there exists a compact relative
neighbourhood `U = σ ∩ closure V` of the zero locus `Z(f) = {z ∈ σ | f(z) = 0}` such that
`var(f, U) < ε`. -/
def ZeroSetSmallVariationConjecture : Prop :=
  ∀ (σ : Set ℂ), σ.Nonempty → ∀ (hσ : IsCompact σ), ZeroSetSmallVariationConjectureOn σ hσ

@[simp, grind =]
theorem zeroSetSmallVariationConjecture_iff :
    ZeroSetSmallVariationConjecture ↔
      ∀ (σ : Set ℂ), σ.Nonempty → ∀ (hσ : IsCompact σ),
        ∀ f ∈ planarAC σ hσ.isBounded, ∀ ε : ℝ, 0 < ε →
          ∃ (U : Set ℂ) (hU : IsCompactSetNbhdIn σ {z : ℂ | ∃ hz : z ∈ σ, f ⟨z, hz⟩ = 0} U),
            ePlanarVar (σ := U) (fun w ↦ f ⟨w.1, hU.subset w.2⟩) < ENNReal.ofReal ε := Iff.rfl

/-- Open problem (Section 3.1): for every compact `σ ⊆ ℂ`, is `AC_ℝ(σ)` (real-valued functions
in `AC(σ)`) closed under taking pointwise absolute values `z ↦ (‖f z‖ : ℂ)`? -/
def ACRealAbsClosedOpenProblem : Prop :=
  ∀ (σ : Set ℂ) (hσ : IsCompact σ) (f : PlanarBV σ),
    f ∈ planarAC σ hσ.isBounded → (∀ z : σ, (f z).im = 0) →
    ∃ g ∈ planarAC σ hσ.isBounded, ∀ z : σ, g z = (‖f z‖ : ℂ)

/-- Open problem (Section 3.1): for every compact `σ ⊆ ℂ`, is `AC_ℝ(σ)` (real-valued functions
in `AC(σ)`) a lattice under pointwise maximum and minimum? -/
def ACRealLatticeOpenProblem : Prop :=
  ∀ (σ : Set ℂ) (hσ : IsCompact σ) (f g : PlanarBV σ),
    f ∈ planarAC σ hσ.isBounded → (∀ z : σ, (f z).im = 0) →
    g ∈ planarAC σ hσ.isBounded → (∀ z : σ, (g z).im = 0) →
    (∃ hMax ∈ planarAC σ hσ.isBounded,
      ∀ z : σ, hMax z = ((max (f z).re (g z).re : ℝ) : ℂ)) ∧
      (∃ hMin ∈ planarAC σ hσ.isBounded,
        ∀ z : σ, hMin z = ((min (f z).re (g z).re : ℝ) : ℂ))

/-- The variation constant `C_σ = var(ζ, σ)` of a planar set `σ`. -/
def variationConstant (σ : Set ℂ) : ℝ≥0∞ :=
  ePlanarVar (fun z : σ ↦ (z : ℂ))

theorem variationConstant_def (σ : Set ℂ) :
    variationConstant σ = ePlanarVar (fun z : σ ↦ (z : ℂ)) := rfl

theorem variationConstant_eq_ofReal_variation (σ : Set ℂ) (hσ : Bornology.IsBounded σ) :
    variationConstant σ = ENNReal.ofReal (coordId σ hσ).variation := by
  rw [variationConstant_def, (coordId σ hσ).ofReal_variation]
  exact congrArg ePlanarVar (funext fun z ↦ (coordId_apply σ hσ z).symm)

/-- Extended Lipschitz constant `L_σ(f) = sup_{z ≠ w} |f z - f w| / |z - w|` in `ℝ≥0∞`
(`0` on singleton or empty domains since `0 / 0 = 0` in `ℝ≥0∞`). -/
def ePlanarLipConst {σ : Set ℂ} (f : σ → ℂ) : ℝ≥0∞ :=
  ⨆ z : σ, ⨆ w : σ, edist (f z) (f w) / edist z w

theorem ePlanarLipConst_def {σ : Set ℂ} (f : σ → ℂ) :
    ePlanarLipConst f = ⨆ z : σ, ⨆ w : σ, edist (f z) (f w) / edist z w := rfl

theorem edist_le_ePlanarLipConst_mul {σ : Set ℂ} (f : σ → ℂ) (z w : σ) :
    edist (f z) (f w) ≤ ePlanarLipConst f * edist z w := by
  rcases eq_or_ne z w with rfl | hzw
  · simp
  · have h0 : edist z w ≠ 0 := (edist_pos.mpr hzw).ne'
    have htop : edist z w ≠ ⊤ := by
      change edist (z : ℂ) (w : ℂ) ≠ ⊤
      exact edist_ne_top _ _
    have hdiv : edist (f z) (f w) / edist z w ≤ ePlanarLipConst f :=
      le_iSup₂ (f := fun u v : σ ↦ edist (f u) (f v) / edist u v) z w
    exact (ENNReal.div_le_iff h0 htop).mp hdiv

theorem ePlanarLipConst_le_iff {σ : Set ℂ} {f : σ → ℂ} {L : ℝ≥0∞} :
    ePlanarLipConst f ≤ L ↔ ∀ z w : σ, edist (f z) (f w) ≤ L * edist z w := by
  refine ⟨fun h z w ↦ (edist_le_ePlanarLipConst_mul f z w).trans (mul_le_mul' h le_rfl),
    fun h ↦ iSup₂_le fun z w ↦ ?_⟩
  rcases eq_or_ne z w with rfl | hzw
  · simp
  · have h0 : edist z w ≠ 0 := (edist_pos.mpr hzw).ne'
    have htop : edist z w ≠ ⊤ := by
      change edist (z : ℂ) (w : ℂ) ≠ ⊤
      exact edist_ne_top _ _
    exact (ENNReal.div_le_iff h0 htop).mpr (h z w)

/-- Membership in the planar Lipschitz algebra `Lip(σ)`. -/
def MemPlanarLip {σ : Set ℂ} (f : σ → ℂ) : Prop :=
  eSupNorm f < ⊤ ∧ ePlanarLipConst f < ⊤

@[simp, grind =]
theorem memPlanarLip_iff {σ : Set ℂ} {f : σ → ℂ} :
    MemPlanarLip f ↔ eSupNorm f < ⊤ ∧ ePlanarLipConst f < ⊤ := Iff.rfl

/-- The planar Lipschitz algebra `Lip(σ)` with norm `‖f‖_{Lip(σ)} = ‖f‖_∞ + L_σ(f)`. -/
structure PlanarLip (σ : Set ℂ) where
  /-- Underlying function `σ → ℂ`. -/
  toFun : σ → ℂ
  /-- Boundedness and finite Lipschitz constant. -/
  memPlanarLip' : MemPlanarLip toFun

namespace PlanarLip

variable {σ : Set ℂ}

instance instFunLike : DFunLike (PlanarLip σ) σ (fun _ ↦ ℂ) where
  coe := PlanarLip.toFun
  coe_injective := fun f g h ↦ by cases f; cases g; congr

@[ext]
theorem ext {f g : PlanarLip σ} (h : ∀ z : σ, f z = g z) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem mk_apply (f : σ → ℂ) (hf : MemPlanarLip f) (z : σ) :
    (⟨f, hf⟩ : PlanarLip σ) z = f z := rfl

theorem memPlanarLip (f : PlanarLip σ) : MemPlanarLip (f : σ → ℂ) := f.memPlanarLip'

theorem eSupNorm_ne_top (f : PlanarLip σ) : eSupNorm (f : σ → ℂ) ≠ ⊤ := f.memPlanarLip.1.ne

theorem ePlanarLipConst_ne_top (f : PlanarLip σ) : ePlanarLipConst (f : σ → ℂ) ≠ ⊤ :=
  f.memPlanarLip.2.ne

instance instZero : Zero (PlanarLip σ) :=
  ⟨⟨0, ⟨by rw [eSupNorm_zero]; exact ENNReal.zero_lt_top, by simp [ePlanarLipConst]⟩⟩⟩

instance instOne : One (PlanarLip σ) :=
  ⟨⟨1, ⟨(eSupNorm_le_iff.mpr fun _ ↦ le_rfl).trans_lt ENNReal.coe_lt_top,
    by simp [ePlanarLipConst]⟩⟩⟩

/-- Real-valued supremum norm `‖f‖_∞` on `PlanarLip σ`. -/
def supNorm (f : PlanarLip σ) : ℝ :=
  (eSupNorm (f : σ → ℂ)).toReal

/-- Real-valued Lipschitz constant `L_σ(f)` on `PlanarLip σ`. -/
def lipConst (f : PlanarLip σ) : ℝ :=
  (ePlanarLipConst (f : σ → ℂ)).toReal

theorem supNorm_def (f : PlanarLip σ) : f.supNorm = (eSupNorm (f : σ → ℂ)).toReal := rfl

theorem lipConst_def (f : PlanarLip σ) : f.lipConst = (ePlanarLipConst (f : σ → ℂ)).toReal := rfl

theorem supNorm_nonneg (f : PlanarLip σ) : 0 ≤ f.supNorm := ENNReal.toReal_nonneg

theorem lipConst_nonneg (f : PlanarLip σ) : 0 ≤ f.lipConst := ENNReal.toReal_nonneg

theorem norm_apply_le_supNorm (f : PlanarLip σ) (z : σ) : ‖f z‖ ≤ f.supNorm := by
  rw [supNorm_def]
  simpa using ENNReal.toReal_mono f.eSupNorm_ne_top (coe_nnnorm_le_eSupNorm (f : σ → ℂ) z)

theorem norm_sub_apply_le_lipConst_mul (f : PlanarLip σ) (z w : σ) :
    ‖f z - f w‖ ≤ f.lipConst * ‖(z : ℂ) - w‖ := by
  have h := edist_le_ePlanarLipConst_mul (f : σ → ℂ) z w
  have hw : edist z w = ENNReal.ofReal ‖(z : ℂ) - w‖ := by
    change edist (z : ℂ) (w : ℂ) = _
    rw [edist_dist, dist_eq_norm]
  have hf : edist (f z) (f w) = ENNReal.ofReal ‖f z - f w‖ := by
    rw [edist_dist, dist_eq_norm]
  have hL : ePlanarLipConst (f : σ → ℂ) = ENNReal.ofReal f.lipConst :=
    (ENNReal.ofReal_toReal f.ePlanarLipConst_ne_top).symm
  rw [hw, hf, hL, ← ENNReal.ofReal_mul f.lipConst_nonneg] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg f.lipConst_nonneg (norm_nonneg _))).mp h

instance instNorm : Norm (PlanarLip σ) where
  norm f := f.supNorm + f.lipConst

theorem norm_def (f : PlanarLip σ) : ‖f‖ = f.supNorm + f.lipConst := rfl

theorem cvar_le_lipConst_mul_coordId (hσ : Bornology.IsBounded σ) (f : PlanarLip σ)
    (S : List σ) : cvar f S ≤ f.lipConst * cvar (coordId σ hσ) S := by
  rw [cvar_def, cvar_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [coordId_apply, coordId_apply]
  exact f.norm_sub_apply_le_lipConst_mul S[i.val + 1] S[i.val]

/-- Every Lipschitz function on a bounded planar set `σ` has bounded planar variation. -/
def toPlanarBV (hσ : Bornology.IsBounded σ) (f : PlanarLip σ) : PlanarBV σ where
  toFun := f
  memPlanarBV' := by
    rw [memPlanarBV_iff_lt_top]
    refine ⟨f.memPlanarLip.1, ?_⟩
    have hvar : ePlanarVar (f : σ → ℂ) ≤
        ENNReal.ofReal (f.lipConst * (coordId σ hσ).variation) := by
      refine ePlanarVar_le_iff.mpr fun S hS ↦ ?_
      have hvf : 0 ≤ (vf (S.map Subtype.val) : ℝ) := Nat.cast_nonneg _
      have hdiv : cvar f S / (vf (S.map Subtype.val) : ℝ) ≤
          f.lipConst * (cvar (coordId σ hσ) S / (vf (S.map Subtype.val) : ℝ)) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (cvar_le_lipConst_mul_coordId hσ f S) hvf
      exact ENNReal.ofReal_le_ofReal (hdiv.trans (mul_le_mul_of_nonneg_left
        ((coordId σ hσ).cvar_div_vf_le_variation hS) f.lipConst_nonneg))
    exact hvar.trans_lt ENNReal.ofReal_lt_top

@[simp, grind =]
theorem toPlanarBV_apply (hσ : Bornology.IsBounded σ) (f : PlanarLip σ) (z : σ) :
    f.toPlanarBV hσ z = f z := rfl

@[simp, grind =]
theorem supNorm_toPlanarBV (hσ : Bornology.IsBounded σ) (f : PlanarLip σ) :
    (f.toPlanarBV hσ).supNorm = f.supNorm := rfl

theorem variation_toPlanarBV_le (hσ : Bornology.IsBounded σ) (f : PlanarLip σ) :
    (f.toPlanarBV hσ).variation ≤ f.lipConst * (coordId σ hσ).variation := by
  refine (PlanarBV.variation_le_iff
    (mul_nonneg f.lipConst_nonneg (coordId σ hσ).variation_nonneg)).mpr fun S hS ↦ ?_
  have hvf : 0 ≤ (vf (S.map Subtype.val) : ℝ) := Nat.cast_nonneg _
  calc cvar (f.toPlanarBV hσ) S / (vf (S.map Subtype.val) : ℝ)
      = cvar f S / (vf (S.map Subtype.val) : ℝ) := rfl
    _ ≤ (f.lipConst * cvar (coordId σ hσ) S) / (vf (S.map Subtype.val) : ℝ) :=
        div_le_div_of_nonneg_right (cvar_le_lipConst_mul_coordId hσ f S) hvf
    _ = f.lipConst * (cvar (coordId σ hσ) S / (vf (S.map Subtype.val) : ℝ)) :=
        mul_div_assoc _ _ _
    _ ≤ f.lipConst * (coordId σ hσ).variation :=
        mul_le_mul_of_nonneg_left ((coordId σ hσ).cvar_div_vf_le_variation hS) f.lipConst_nonneg

/-- Norm estimate `‖f‖_{BV(σ)} ≤ max(1, C_σ) ‖f‖_{Lip(σ)}`. -/
theorem norm_toPlanarBV_le (hσ : Bornology.IsBounded σ) (f : PlanarLip σ) :
    ‖f.toPlanarBV hσ‖ ≤ max 1 (coordId σ hσ).variation * ‖f‖ := by
  rw [PlanarBV.norm_def, norm_def, supNorm_toPlanarBV]
  have h1 : 1 ≤ max 1 (coordId σ hσ).variation := le_max_left _ _
  have h2 : (coordId σ hσ).variation ≤ max 1 (coordId σ hσ).variation := le_max_right _ _
  nlinarith [variation_toPlanarBV_le hσ f, f.supNorm_nonneg, f.lipConst_nonneg]

end PlanarLip

/-- Membership in `C^k(σ)`: `f : σ → ℂ` is the restriction to `σ` of a `k`-times continuously
real-differentiable function on an open neighbourhood of `σ` in `ℂ`. -/
def MemCkExt (k : ℕ∞) {σ : Set ℂ} (f : σ → ℂ) : Prop :=
  ∃ (U : Set ℂ) (g : ℂ → ℂ), IsOpen U ∧ σ ⊆ U ∧ ContDiffOn ℝ k g U ∧
    ∀ z : σ, f z = g z

/-- A closed axis-aligned rectangle `[a, b] × [c, d]` in `ℂ`. -/
def IsClosedRectangle (R : Set ℂ) : Prop :=
  ∃ a b c d : ℝ, a ≤ b ∧ c ≤ d ∧
    R = {z : ℂ | z.re ∈ Set.Icc a b ∧ z.im ∈ Set.Icc c d}

/-- A closed rectangle in the plane `ℂ` (possibly rotated and translated): the image of an
axis-aligned closed rectangle `[a, b] × [c, d]` under an isometric real affine equivalence
`e : ℂ ≃ᵃ[ℝ] ℂ`. -/
def IsPlanarRectangle (R : Set ℂ) : Prop :=
  ∃ (e : ℂ ≃ᵃ[ℝ] ℂ) (R₀ : Set ℂ), IsClosedRectangle R₀ ∧ Isometry e ∧ R = e '' R₀

@[simp, grind =]
theorem isPlanarRectangle_iff {R : Set ℂ} :
    IsPlanarRectangle R ↔
      ∃ (e : ℂ ≃ᵃ[ℝ] ℂ) (R₀ : Set ℂ), IsClosedRectangle R₀ ∧ Isometry e ∧ R = e '' R₀ :=
  Iff.rfl

theorem IsClosedRectangle.isPlanarRectangle {R : Set ℂ} (hR : IsClosedRectangle R) :
    IsPlanarRectangle R :=
  ⟨AffineEquiv.refl ℝ ℂ, R, hR, fun _ _ ↦ rfl, by simp⟩

/-- `U` is a compact neighbourhood of `x ∈ σ` with respect to `σ` if `x ∈ σ` and
`U = σ ∩ closure V` for some open set `V ⊆ ℂ` containing `x`. -/
def IsCompactNbhdIn (σ : Set ℂ) (x : ℂ) (U : Set ℂ) : Prop :=
  x ∈ σ ∧ ∃ V : Set ℂ, IsOpen V ∧ x ∈ V ∧ U = σ ∩ closure V

@[simp, grind =]
theorem isCompactNbhdIn_iff {σ : Set ℂ} {x : ℂ} {U : Set ℂ} :
    IsCompactNbhdIn σ x U ↔ x ∈ σ ∧ ∃ V : Set ℂ, IsOpen V ∧ x ∈ V ∧ U = σ ∩ closure V :=
  Iff.rfl

theorem IsCompactNbhdIn.isCompactSetNbhdIn {σ U : Set ℂ} {x : ℂ} (hU : IsCompactNbhdIn σ x U) :
    IsCompactSetNbhdIn σ {x} U := by
  obtain ⟨hxσ, V, hV, hxV, rfl⟩ := isCompactNbhdIn_iff.mp hU
  exact ⟨Set.singleton_subset_iff.mpr hxσ, V, hV, Set.singleton_subset_iff.mpr hxV, rfl⟩

/-- Resolvent quotient `f_ξ(z) = f(z) / (ξ - z)` for `z ≠ ξ` and `0` for `z = ξ`. -/
def resolventQuotient {Ω : Set ℂ} (f : Ω → ℂ) (ξ : ℂ) (z : Ω) : ℂ :=
  if (z : ℂ) = ξ then 0 else f z / (ξ - (z : ℂ))

theorem resolventQuotient_def {Ω : Set ℂ} (f : Ω → ℂ) (ξ : ℂ) (z : Ω) :
    resolventQuotient f ξ z = if (z : ℂ) = ξ then 0 else f z / (ξ - (z : ℂ)) := rfl

@[simp, grind =]
theorem resolventQuotient_of_eq {Ω : Set ℂ} (f : Ω → ℂ) {ξ : ℂ} {z : Ω} (hz : (z : ℂ) = ξ) :
    resolventQuotient f ξ z = 0 := by simp [resolventQuotient, hz]

theorem resolventQuotient_of_ne {Ω : Set ℂ} (f : Ω → ℂ) {ξ : ℂ} {z : Ω} (hz : (z : ℂ) ≠ ξ) :
    resolventQuotient f ξ z = f z / (ξ - (z : ℂ)) := by simp [resolventQuotient, hz]

/-- A `ℂ`-subalgebra `U` of functions on `Ω ⊆ ℂ` is normal if every finite open cover `{V_i}` of
`Ω` admits a subordinate `[0, 1]`-valued partition of unity `{f_i} ⊆ U` with `tsupport (f_i) ⊆ V_i`
and `∑ i, f_i = 1` on `Ω`. -/
def IsNormalSubalgebra {Ω : Set ℂ} (U : Subalgebra ℂ (Ω → ℂ)) : Prop :=
  ∀ (n : ℕ) (V : Fin n → Set Ω), (∀ i, IsOpen (V i)) → (⋃ i, V i) = Set.univ →
    ∃ f : Fin n → (Ω → ℂ), (∀ i, f i ∈ U) ∧
      (∀ i z, ∃ r : ℝ, r ∈ Set.Icc 0 1 ∧ f i z = (r : ℂ)) ∧
      (∀ i, tsupport (f i) ⊆ V i) ∧
      (∀ z : Ω, ∑ i, f i z = 1)

/-- A `ℂ`-subalgebra `U` of functions on `Ω ⊆ ℂ` is admissible if it is normal, contains the
coordinate function `ζ(z) = z` (as well as `1`, since `U` is a unital subalgebra), and contains
`resolventQuotient f ξ` whenever `f ∈ U` and `ξ ∉ Subtype.val '' tsupport f`. -/
def IsAdmissibleSubalgebra {Ω : Set ℂ} (U : Subalgebra ℂ (Ω → ℂ)) : Prop :=
  IsNormalSubalgebra U ∧
    ((fun _ : Ω ↦ (1 : ℂ)) ∈ U) ∧
    ((fun z : Ω ↦ (z : ℂ)) ∈ U) ∧
    ∀ f ∈ U, ∀ ξ : ℂ, ξ ∉ Subtype.val '' tsupport f → resolventQuotient f ξ ∈ U

/-- A `ℂ`-subalgebra `U` of functions on `Ω ⊆ ℂ` is inverse closed if `z ↦ (f z)⁻¹` belongs to `U`
whenever `f ∈ U` and `f z ≠ 0` for all `z ∈ Ω`. -/
def IsInverseClosedSubalgebra {Ω : Set ℂ} (U : Subalgebra ℂ (Ω → ℂ)) : Prop :=
  ∀ f ∈ U, (∀ z : Ω, f z ≠ 0) → (fun z : Ω ↦ (f z)⁻¹) ∈ U

/-- Topological admissibility of a `ℂ`-algebra `A` equipped with a uniform structure and embedded as
a subalgebra of `C(Ω, ℂ)` via `ι`:
1. `ι` is injective and its image in `Ω → ℂ` is an admissible algebra;
2. `A` is a locally convex topological `ℂ`-vector space (`IsUniformAddGroup A`,
   `ContinuousSMul ℂ A`, and `LocallyConvexSpace ℝ A`) in which every Cauchy sequence converging
   pointwise to `0` on `Ω` converges to `0` in `A`;
3. for every `f : A`, the map `ξ ↦ f_ξ` into `A` is continuous on
   `ℂ \ Subtype.val '' tsupport f`. -/
def IsTopologicallyAdmissible {Ω : Set ℂ} {A : Type*} [CommRing A] [Algebra ℂ A]
    [Module ℝ A] [UniformSpace A] (ι : A →ₐ[ℂ] C(Ω, ℂ)) : Prop :=
  Function.Injective ι ∧
    IsAdmissibleSubalgebra ((ContinuousMap.coeFnAlgHom ℂ).comp ι).range ∧
    IsUniformAddGroup A ∧
    ContinuousSMul ℂ A ∧
    LocallyConvexSpace ℝ A ∧
    (∀ u : ℕ → A, CauchySeq u →
      (∀ z : Ω, Tendsto (fun n ↦ ι (u n) z) atTop (𝓝 0)) →
      Tendsto u atTop (𝓝 0)) ∧
    ∀ f : A, ∃ r : ℂ → A,
      (∀ ξ ∉ Subtype.val '' tsupport (ι f : Ω → ℂ),
        (ι (r ξ) : Ω → ℂ) = resolventQuotient (ι f) ξ) ∧
      ContinuousOn r (Subtype.val '' tsupport (ι f : Ω → ℂ))ᶜ

end

end Papers.arxiv_2206_00986

