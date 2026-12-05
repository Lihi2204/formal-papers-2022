module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Akemann, Sung-Soo Byun, Markus Ebke,
   "Universality of the Number Variance in Rotational Invariant Two-Dimensional Coulomb Gases",
   arXiv:2206.08815, https://arxiv.org/abs/2206.08815, DOI:
   https://doi.org/10.1007/s10955-022-03005-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Integral.PolarCoord

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Planar Coulomb Gas Ensembles, Radial Moments, and Rotating-Trap Ground States

This module formalizes under standard Lean axioms the foundational ensemble objects and
identities for rotationally invariant two-dimensional complex ($\beta = 2$) and symplectic
($\beta = 4$) Coulomb gases:

- Normalized planar area measure $dA(z) = \pi^{-1}\,d^2z$, $N$-point configuration measure, and
  conjugation invariance on radially symmetric domains;
- Extended-real radial external potentials $Q(z) = g(|z|)$, Boltzmann weights $e^{-N g(|z|)}$,
  full and truncated radial moments $h_j$, $h_{j,1}(a)$, $h_{j,2}(a)$, polar-coordinate radial
  representations, and complex angular monomial orthogonality;
- The rotating harmonic trap Hamiltonian identity, lowest Landau level spectrum non-degeneracy, and
  Slater determinant factorization via the Vandermonde determinant;
- Complex and symplectic Coulomb gas Gibbs weights, partition functions, probability measures, and
  Vandermonde determinant factorizations.

## Main declarations

- `Papers.arxiv_2206_08815.planarAreaMeasure`, `Papers.arxiv_2206_08815.configAreaMeasure`
- `Papers.arxiv_2206_08815.radialPotential`, `Papers.arxiv_2206_08815.radialWeight`,
  `Papers.arxiv_2206_08815.boltzmannWeight`, `Papers.arxiv_2206_08815.halfBoltzmannWeight`
- `Papers.arxiv_2206_08815.planarMoment`, `Papers.arxiv_2206_08815.lowerTruncMoment`,
  `Papers.arxiv_2206_08815.upperTruncMoment`, `Papers.arxiv_2206_08815.HasFiniteMoments`
- `Papers.arxiv_2206_08815.integral_disc_pow_mul_conj_pow`,
  `Papers.arxiv_2206_08815.integral_ext_pow_mul_conj_pow`,
  `Papers.arxiv_2206_08815.integral_univ_pow_mul_conj_pow`
- `Papers.arxiv_2206_08815.rotatingTrapHamiltonian_eq`, `Papers.arxiv_2206_08815.landauEnergy`,
  `Papers.arxiv_2206_08815.lllWaveFun`, `Papers.arxiv_2206_08815.det_lllWaveFun_eq_vandermonde`
- `Papers.arxiv_2206_08815.complexGibbsWeight`, `Papers.arxiv_2206_08815.complexPartitionFun`,
  `Papers.arxiv_2206_08815.complexCoulombMeasure`,
  `Papers.arxiv_2206_08815.prod_norm_sub_sq_eq_norm_det_vandermonde_sq`
- `Papers.arxiv_2206_08815.symplecticGibbsWeight`,
  `Papers.arxiv_2206_08815.symplecticPartitionFun`,
  `Papers.arxiv_2206_08815.symplecticCoulombMeasure`,
  `Papers.arxiv_2206_08815.symplecticPairTuple`

## Source correspondence

- `ABEv2.tex`, Section 1.1 (`\subsection{Basic setup}`,
  lines 267–365), Section 1.2 (lines 380–399), and Section 2.1 (`\subsection{Correlation
  kernels}`, lines 875–895 and 1020–1028).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Matrix
open scoped Real ENNReal ComplexConjugate

namespace Papers.arxiv_2206_08815

/-! ### 1. Planar area measure and radial `EReal` potentials -/

/-- Normalized planar area measure $dA(z) = \pi^{-1}\,d^2z$ on $\mathbb{C}$. -/
def planarAreaMeasure : Measure ℂ := ENNReal.ofReal Real.pi⁻¹ • (volume : Measure ℂ)

theorem planarAreaMeasure_def :
    planarAreaMeasure = ENNReal.ofReal Real.pi⁻¹ • (volume : Measure ℂ) := by rfl

instance : SigmaFinite planarAreaMeasure := by
  have heq : planarAreaMeasure = Real.pi⁻¹.toNNReal • (volume : Measure ℂ) := by
    ext s; simp [planarAreaMeasure_def, ENNReal.ofReal]
  rw [heq]; infer_instance

theorem integral_planarAreaMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) : ∫ z, f z ∂planarAreaMeasure = Real.pi⁻¹ • ∫ z, f z := by
  rw [planarAreaMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_nonneg)]

theorem setIntegral_planarAreaMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set ℂ) (f : ℂ → E) : ∫ z in S, f z ∂planarAreaMeasure = Real.pi⁻¹ • ∫ z in S, f z := by
  rw [planarAreaMeasure_def, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_nonneg)]

/-- Product area measure $\prod_{j=1}^N dA(z_j)$ on $N$-point configurations in $\mathbb{C}^N$. -/
def configAreaMeasure (N : ℕ) : Measure (Fin N → ℂ) := Measure.pi fun _ : Fin N ↦ planarAreaMeasure

theorem configAreaMeasure_def (N : ℕ) :
    configAreaMeasure N = Measure.pi fun _ : Fin N ↦ planarAreaMeasure := by rfl

instance (N : ℕ) : SigmaFinite (configAreaMeasure N) := by
  rw [configAreaMeasure_def]; infer_instance

/-- Radially symmetric external potential $Q(z) = g(|z|)$ with extended-real values. -/
def radialPotential (g : ℝ → EReal) (z : ℂ) : EReal := g ‖z‖

theorem radialPotential_def (g : ℝ → EReal) : radialPotential g = fun z ↦ g ‖z‖ := by rfl

@[simp, grind =]
theorem radialPotential_apply (g : ℝ → EReal) (z : ℂ) : radialPotential g z = g ‖z‖ := by rfl

theorem radialPotential_conj (g : ℝ → EReal) (z : ℂ) :
    radialPotential g (starRingEnd ℂ z) = radialPotential g z := by simp

/-- One-dimensional radial Boltzmann factor $e^{-N g(r)}$ evaluated via `EReal.exp`. -/
def radialWeight (N : ℕ) (g : ℝ → EReal) (r : ℝ) : ℝ := (EReal.exp (-(N : EReal) * g r)).toReal

theorem radialWeight_def (N : ℕ) (g : ℝ → EReal) (r : ℝ) :
    radialWeight N g r = (EReal.exp (-(N : EReal) * g r)).toReal := by rfl

theorem radialWeight_nonneg (N : ℕ) (g : ℝ → EReal) (r : ℝ) : 0 ≤ radialWeight N g r :=
  ENNReal.toReal_nonneg

@[simp, grind =]
theorem radialWeight_top {N : ℕ} (hN : 0 < N) (r : ℝ) : radialWeight N (fun _ ↦ ⊤) r = 0 := by
  have hneg : (-(N : EReal)) < 0 := by
    rw [show (-(N : EReal)) = ((-(N : ℝ) : ℝ) : EReal) by push_cast; rfl]
    exact_mod_cast neg_lt_zero.mpr (Nat.cast_pos.mpr hN)
  simp [radialWeight, EReal.mul_top_of_neg hneg]

theorem radialWeight_eq_zero_of_eq_top {N : ℕ} {g : ℝ → EReal} {r : ℝ} (hN : 0 < N)
    (hg : g r = ⊤) : radialWeight N g r = 0 := by
  have hneg : (-(N : EReal)) < 0 := by
    rw [show (-(N : EReal)) = ((-(N : ℝ) : ℝ) : EReal) by push_cast; rfl]
    exact_mod_cast neg_lt_zero.mpr (Nat.cast_pos.mpr hN)
  simp [radialWeight, hg, EReal.mul_top_of_neg hneg]

theorem radialWeight_coe {N : ℕ} {g : ℝ → EReal} {r q : ℝ} (hg : g r = (q : EReal)) :
    radialWeight N g r = Real.exp (-(N : ℝ) * q) := by
  rw [radialWeight, hg, show (-(N : EReal)) * (q : EReal) = ((-(N : ℝ) * q : ℝ) : EReal) by
    push_cast; rfl, EReal.exp_coe, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

theorem measurable_radialWeight {N : ℕ} {g : ℝ → EReal} (hg : Measurable g) :
    Measurable (radialWeight N g) :=
  ENNReal.measurable_toReal.comp
    (EReal.expHomeomorph.continuous.measurable.comp (measurable_const.mul hg))

/-- Planar Boltzmann weight $w_N(z) = e^{-N g(|z|)}$ on $\mathbb{C}$. -/
def boltzmannWeight (N : ℕ) (g : ℝ → EReal) (z : ℂ) : ℝ := radialWeight N g ‖z‖

theorem boltzmannWeight_def (N : ℕ) (g : ℝ → EReal) (z : ℂ) :
    boltzmannWeight N g z = radialWeight N g ‖z‖ := by rfl

theorem boltzmannWeight_nonneg (N : ℕ) (g : ℝ → EReal) (z : ℂ) : 0 ≤ boltzmannWeight N g z :=
  radialWeight_nonneg N g ‖z‖

@[simp, grind =]
theorem boltzmannWeight_conj (N : ℕ) (g : ℝ → EReal) (z : ℂ) :
    boltzmannWeight N g (starRingEnd ℂ z) = boltzmannWeight N g z := by simp [boltzmannWeight]

theorem boltzmannWeight_coe {N : ℕ} {g : ℝ → EReal} {z : ℂ} {q : ℝ} (hg : g ‖z‖ = (q : EReal)) :
    boltzmannWeight N g z = Real.exp (-(N : ℝ) * q) := radialWeight_coe hg

theorem measurable_boltzmannWeight {N : ℕ} {g : ℝ → EReal} (hg : Measurable g) :
    Measurable (boltzmannWeight N g) :=
  (measurable_radialWeight hg).comp continuous_norm.measurable

/-- Square-root Boltzmann weight $e^{-\frac{N}{2} g(|z|)}$ appearing in correlation kernels. -/
def halfBoltzmannWeight (N : ℕ) (g : ℝ → EReal) (z : ℂ) : ℝ := Real.sqrt (boltzmannWeight N g z)

theorem halfBoltzmannWeight_def (N : ℕ) (g : ℝ → EReal) (z : ℂ) :
    halfBoltzmannWeight N g z = Real.sqrt (boltzmannWeight N g z) := by rfl

theorem halfBoltzmannWeight_nonneg (N : ℕ) (g : ℝ → EReal) (z : ℂ) :
    0 ≤ halfBoltzmannWeight N g z := Real.sqrt_nonneg _

@[simp, grind =]
theorem sq_halfBoltzmannWeight (N : ℕ) (g : ℝ → EReal) (z : ℂ) :
    halfBoltzmannWeight N g z ^ 2 = boltzmannWeight N g z :=
  Real.sq_sqrt (boltzmannWeight_nonneg N g z)

theorem mul_self_halfBoltzmannWeight (N : ℕ) (g : ℝ → EReal) (z : ℂ) :
    halfBoltzmannWeight N g z * halfBoltzmannWeight N g z = boltzmannWeight N g z :=
  Real.mul_self_sqrt (boltzmannWeight_nonneg N g z)

@[simp, grind =]
theorem halfBoltzmannWeight_conj (N : ℕ) (g : ℝ → EReal) (z : ℂ) :
    halfBoltzmannWeight N g (starRingEnd ℂ z) = halfBoltzmannWeight N g z := by
  simp [halfBoltzmannWeight]

theorem halfBoltzmannWeight_coe {N : ℕ} {g : ℝ → EReal} {z : ℂ} {q : ℝ}
    (hg : g ‖z‖ = (q : EReal)) : halfBoltzmannWeight N g z = Real.exp (-(N : ℝ) / 2 * q) := by
  rw [halfBoltzmannWeight, boltzmannWeight_coe hg,
    show Real.exp (-(N : ℝ) * q) = Real.exp (-(N : ℝ) / 2 * q) ^ 2 by
      rw [sq, ← Real.exp_add]; congr 1; ring,
    Real.sqrt_sq (Real.exp_nonneg _)]

theorem measurable_halfBoltzmannWeight {N : ℕ} {g : ℝ → EReal} (hg : Measurable g) :
    Measurable (halfBoltzmannWeight N g) :=
  Real.continuous_sqrt.measurable.comp (measurable_boltzmannWeight hg)

/-! ### 2. Conjugation invariance, planar moments, and polar angular orthogonality -/

/-- Any circle $\{z \in \mathbb{C} : \|z\| = a\}$ has zero Lebesgue area measure. -/
theorem volume_circle (a : ℝ) : (volume : Measure ℂ) {z : ℂ | ‖z‖ = a} = 0 := by
  rw [show {z : ℂ | ‖z‖ = a} = Metric.sphere (0 : ℂ) a by ext z; simp]
  exact Measure.addHaar_sphere (volume : Measure ℂ) (0 : ℂ) a

/-- Any circle $\{z \in \mathbb{C} : \|z\| = a\}$ has zero normalized planar area measure. -/
theorem planarAreaMeasure_circle (a : ℝ) : planarAreaMeasure {z : ℂ | ‖z‖ = a} = 0 := by
  rw [planarAreaMeasure_def, smul_apply, volume_circle, smul_zero]

/-- Complex conjugation preserves `planarAreaMeasure`. -/
theorem measurePreserving_conj_planarAreaMeasure :
    MeasurePreserving (starRingEnd ℂ : ℂ → ℂ) planarAreaMeasure planarAreaMeasure := by
  have hprod : MeasurePreserving (Prod.map (id : ℝ → ℝ) Neg.neg)
      (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have hcomp := (Complex.volume_preserving_equiv_real_prod.symm.comp hprod).comp
    Complex.volume_preserving_equiv_real_prod
  have hfun : (Complex.measurableEquivRealProd.symm ∘ Prod.map id Neg.neg ∘
      Complex.measurableEquivRealProd : ℂ → ℂ) = starRingEnd ℂ := by
    ext z; rfl
  have hvol : MeasurePreserving (starRingEnd ℂ : ℂ → ℂ) (volume : Measure ℂ)
      (volume : Measure ℂ) := by simpa [Function.comp_assoc, hfun] using hcomp
  refine ⟨hvol.measurable, ?_⟩
  rw [planarAreaMeasure_def, Measure.map_smul _ hvol.measurable.aemeasurable, hvol.map_eq]

/-- Change of variables $z \mapsto \bar{z}$ on $\mathbb{C}$ with respect to `planarAreaMeasure`. -/
theorem integral_conj_planarAreaMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) : ∫ z, f (starRingEnd ℂ z) ∂planarAreaMeasure = ∫ z, f z ∂planarAreaMeasure := by
  let e : ℂ ≃ᵐ ℂ := Complex.conjLIE.toHomeomorph.toMeasurableEquiv
  have he : (e : ℂ → ℂ) = starRingEnd ℂ := by ext z; simp [e]
  have hmp : MeasurePreserving e planarAreaMeasure planarAreaMeasure := by
    simpa [he] using measurePreserving_conj_planarAreaMeasure
  simpa [he] using hmp.integral_comp e.measurableEmbedding f

/-- Change of variables $z \mapsto \bar{z}$ on any conjugation-invariant subset of $\mathbb{C}$. -/
theorem setIntegral_conj_planarAreaMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set ℂ} (hS : ∀ z, starRingEnd ℂ z ∈ S ↔ z ∈ S) (f : ℂ → E) :
    ∫ z in S, f (starRingEnd ℂ z) ∂planarAreaMeasure = ∫ z in S, f z ∂planarAreaMeasure := by
  let e : ℂ ≃ᵐ ℂ := Complex.conjLIE.toHomeomorph.toMeasurableEquiv
  have he : (e : ℂ → ℂ) = starRingEnd ℂ := by ext z; simp [e]
  have hpre : e ⁻¹' S = S := by ext z; simpa [he] using hS z
  have hmp : MeasurePreserving e planarAreaMeasure planarAreaMeasure := by
    simpa [he] using measurePreserving_conj_planarAreaMeasure
  have h := hmp.setIntegral_preimage_emb e.measurableEmbedding f S
  rwa [hpre, he] at h

theorem integral_disc_conj_planarAreaMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (f : ℂ → E) :
    ∫ z in {z : ℂ | ‖z‖ < a}, f (starRingEnd ℂ z) ∂planarAreaMeasure =
      ∫ z in {z : ℂ | ‖z‖ < a}, f z ∂planarAreaMeasure :=
  setIntegral_conj_planarAreaMeasure (fun _ ↦ by simp) f

theorem integral_ext_conj_planarAreaMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (f : ℂ → E) :
    ∫ z in {z : ℂ | a < ‖z‖}, f (starRingEnd ℂ z) ∂planarAreaMeasure =
      ∫ z in {z : ℂ | a < ‖z‖}, f z ∂planarAreaMeasure :=
  setIntegral_conj_planarAreaMeasure (fun _ ↦ by simp) f

/-- Full planar radial moment $h_j = \int_{\mathbb{C}} |z|^{2j} e^{-N g(|z|)}\,dA(z)$. -/
def planarMoment (N : ℕ) (g : ℝ → EReal) (j : ℕ) : ℝ :=
  ∫ z : ℂ, ‖z‖ ^ (2 * j) * boltzmannWeight N g z ∂planarAreaMeasure

theorem planarMoment_def (N : ℕ) (g : ℝ → EReal) (j : ℕ) :
    planarMoment N g j = ∫ z : ℂ, ‖z‖ ^ (2 * j) * boltzmannWeight N g z ∂planarAreaMeasure := by rfl

theorem planarMoment_nonneg (N : ℕ) (g : ℝ → EReal) (j : ℕ) : 0 ≤ planarMoment N g j :=
  integral_nonneg fun z ↦ mul_nonneg (pow_nonneg (norm_nonneg z) _) (boltzmannWeight_nonneg N g z)

/-- Lower truncated moment $h_{j,1}(a) = \int_{|z| < a} |z|^{2j} e^{-N g(|z|)}\,dA(z)$. -/
def lowerTruncMoment (N : ℕ) (g : ℝ → EReal) (j : ℕ) (a : ℝ) : ℝ :=
  ∫ z in {z : ℂ | ‖z‖ < a}, ‖z‖ ^ (2 * j) * boltzmannWeight N g z ∂planarAreaMeasure

theorem lowerTruncMoment_def (N : ℕ) (g : ℝ → EReal) (j : ℕ) (a : ℝ) :
    lowerTruncMoment N g j a =
      ∫ z in {z : ℂ | ‖z‖ < a}, ‖z‖ ^ (2 * j) * boltzmannWeight N g z ∂planarAreaMeasure := by rfl

theorem lowerTruncMoment_nonneg (N : ℕ) (g : ℝ → EReal) (j : ℕ) (a : ℝ) :
    0 ≤ lowerTruncMoment N g j a :=
  integral_nonneg fun z ↦ mul_nonneg (pow_nonneg (norm_nonneg z) _) (boltzmannWeight_nonneg N g z)

/-- Upper truncated moment $h_{j,2}(a) = \int_{|z| > a} |z|^{2j} e^{-N g(|z|)}\,dA(z)$. -/
def upperTruncMoment (N : ℕ) (g : ℝ → EReal) (j : ℕ) (a : ℝ) : ℝ :=
  ∫ z in {z : ℂ | a < ‖z‖}, ‖z‖ ^ (2 * j) * boltzmannWeight N g z ∂planarAreaMeasure

theorem upperTruncMoment_def (N : ℕ) (g : ℝ → EReal) (j : ℕ) (a : ℝ) :
    upperTruncMoment N g j a =
      ∫ z in {z : ℂ | a < ‖z‖}, ‖z‖ ^ (2 * j) * boltzmannWeight N g z ∂planarAreaMeasure := by rfl

theorem upperTruncMoment_nonneg (N : ℕ) (g : ℝ → EReal) (j : ℕ) (a : ℝ) :
    0 ≤ upperTruncMoment N g j a :=
  integral_nonneg fun z ↦ mul_nonneg (pow_nonneg (norm_nonneg z) _) (boltzmannWeight_nonneg N g z)

/-- Standing finiteness and positivity hypothesis for the first $M$ radial moments of $g$. -/
def HasFiniteMoments (N M : ℕ) (g : ℝ → EReal) : Prop :=
  Measurable g ∧ ∀ j < M,
    IntegrableOn (fun r : ℝ ↦ r ^ (2 * j + 1) * radialWeight N g r) (Set.Ioi 0) volume ∧
      0 < ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * j + 1) * radialWeight N g r

theorem hasFiniteMoments_iff (N M : ℕ) (g : ℝ → EReal) :
    HasFiniteMoments N M g ↔
      Measurable g ∧ ∀ j < M,
        IntegrableOn (fun r : ℝ ↦ r ^ (2 * j + 1) * radialWeight N g r) (Set.Ioi 0) volume ∧
          0 < ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * j + 1) * radialWeight N g r := by rfl

theorem HasFiniteMoments.mono {N M₁ M₂ : ℕ} {g : ℝ → EReal} (h : HasFiniteMoments N M₂ g)
    (hle : M₁ ≤ M₂) : HasFiniteMoments N M₁ g :=
  ⟨h.1, fun j hj ↦ h.2 j (lt_of_lt_of_le hj hle)⟩

private theorem setIntegral_radialSet_polar {L : Type*} [RCLike L]
    {R : Set ℝ} (hR : MeasurableSet R) (F : ℂ → L) (frad : ℝ → L) (fang : ℝ → L)
    (hsep : ∀ r > 0, ∀ θ ∈ Ioo (-π) π,
      (r : ℝ) • F (Complex.polarCoord.symm (r, θ)) = frad r * fang θ) :
    ∫ z in {z : ℂ | ‖z‖ ∈ R}, F z ∂planarAreaMeasure =
      Real.pi⁻¹ • ((∫ r in Ioi (0 : ℝ) ∩ R, frad r) * ∫ θ in Ioo (-π) π, fang θ) := by
  have hS : MeasurableSet {z : ℂ | ‖z‖ ∈ R} := hR.preimage continuous_norm.measurable
  rw [setIntegral_planarAreaMeasure, ← integral_indicator hS,
    ← Complex.integral_comp_polarCoord_symm]
  have hEq : EqOn
      (fun p : ℝ × ℝ ↦ p.1 • ({z : ℂ | ‖z‖ ∈ R}.indicator F (Complex.polarCoord.symm p)))
      ((R ×ˢ (univ : Set ℝ)).indicator (fun p : ℝ × ℝ ↦ frad p.1 * fang p.2))
      _root_.polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    change r • ({z : ℂ | ‖z‖ ∈ R}.indicator F (Complex.polarCoord.symm (r, θ))) =
      (R ×ˢ (univ : Set ℝ)).indicator (fun p : ℝ × ℝ ↦ frad p.1 * fang p.2) (r, θ)
    have hr' : 0 < r := hr
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr']
    by_cases hrR : r ∈ R
    · rw [indicator_of_mem (by change ‖Complex.polarCoord.symm (r, θ)‖ ∈ R; rwa [hnorm]),
        indicator_of_mem (Set.mk_mem_prod hrR (mem_univ θ))]
      exact hsep r hr' θ hθ
    · rw [indicator_of_notMem (by change ‖Complex.polarCoord.symm (r, θ)‖ ∉ R; rwa [hnorm]),
        indicator_of_notMem (fun h ↦ hrR (Set.mem_prod.mp h).1), smul_zero]
  rw [setIntegral_congr_fun _root_.polarCoord.open_target.measurableSet hEq,
    setIntegral_indicator (hR.prod MeasurableSet.univ),
    show _root_.polarCoord.target ∩ R ×ˢ (univ : Set ℝ) = (Ioi (0 : ℝ) ∩ R) ×ˢ Ioo (-π) π by
      ext ⟨r, θ⟩; simp only [_root_.polarCoord_target, mem_inter_iff, mem_prod, mem_univ]; tauto,
    Measure.volume_eq_prod, setIntegral_prod_mul]

private theorem integral_Ioo_neg_pi_pi_one : ∫ _θ in Ioo (-π) π, (1 : ℝ) = 2 * π := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
    intervalIntegral.integral_const]
  simp; ring

private theorem polarCoord_symm_eq_mul_exp (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  simp [Complex.polarCoord_symm_apply, Complex.exp_mul_I]

private theorem conj_polarCoord_symm_eq_mul_exp (r θ : ℝ) :
    starRingEnd ℂ (Complex.polarCoord.symm (r, θ)) =
      (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
  rw [polarCoord_symm_eq_mul_exp, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  simp [mul_comm]

private theorem integral_Ioo_exp_sub_mul_I (j k : ℕ) :
    (∫ θ in Ioo (-π) π, Complex.exp (((j : ℂ) - (k : ℂ)) * (θ : ℂ) * Complex.I)) =
      if j = k then (2 * π : ℂ) else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
  split_ifs with hjk
  · subst hjk
    simp only [sub_self, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul]
    push_cast; ring
  · let m : ℤ := (j : ℤ) - (k : ℤ)
    let c : ℂ := (m : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast hjk)))
      Complex.I_ne_zero
    rw [show (fun θ : ℝ ↦ Complex.exp (((j : ℂ) - (k : ℂ)) * (θ : ℂ) * Complex.I)) =
        fun θ : ℝ ↦ Complex.exp (c * θ) by ext θ; dsimp [c, m]; push_cast; ring_nf,
      integral_exp_mul_complex hc,
      show c * (π : ℂ) = c * (↑(-π) : ℂ) + (m : ℂ) * (2 * π * Complex.I) by
        dsimp [c]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

/-- Polar-coordinate representation $h_j = 2 \int_0^\infty r^{2j+1} e^{-N g(r)}\,dr$. -/
theorem planarMoment_eq_radial (N : ℕ) (g : ℝ → EReal) (j : ℕ) :
    planarMoment N g j = 2 * ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * j + 1) * radialWeight N g r := by
  rw [planarMoment_def, ← setIntegral_univ,
    show (univ : Set ℂ) = {z : ℂ | ‖z‖ ∈ (univ : Set ℝ)} by ext; simp,
    setIntegral_radialSet_polar MeasurableSet.univ (fun z ↦ ‖z‖ ^ (2 * j) * boltzmannWeight N g z)
      (fun r ↦ r ^ (2 * j + 1) * radialWeight N g r) (fun _ ↦ (1 : ℝ))]
  · rw [inter_univ, integral_Ioo_neg_pi_pi_one, smul_eq_mul]; field_simp [Real.pi_ne_zero]
  · intro r hr θ _; rw [boltzmannWeight, Complex.norm_polarCoord_symm, abs_of_pos hr]
    simp only [smul_eq_mul, mul_one]; ring

private theorem lowerTruncMoment_eq_radial_all (N : ℕ) (g : ℝ → EReal) (j : ℕ) (a : ℝ) :
    lowerTruncMoment N g j a =
      2 * ∫ r in Set.Ioo (0 : ℝ) a, r ^ (2 * j + 1) * radialWeight N g r := by
  rw [lowerTruncMoment_def, show {z : ℂ | ‖z‖ < a} = {z : ℂ | ‖z‖ ∈ Iio a} from rfl,
    setIntegral_radialSet_polar measurableSet_Iio (fun z ↦ ‖z‖ ^ (2 * j) * boltzmannWeight N g z)
      (fun r ↦ r ^ (2 * j + 1) * radialWeight N g r) (fun _ ↦ (1 : ℝ))]
  · rw [Ioi_inter_Iio, integral_Ioo_neg_pi_pi_one, smul_eq_mul]; field_simp [Real.pi_ne_zero]
  · intro r hr θ _; rw [boltzmannWeight, Complex.norm_polarCoord_symm, abs_of_pos hr]
    simp only [smul_eq_mul, mul_one]; ring

/-- Polar-coordinate representation $h_{j,1}(a) = 2 \int_0^a r^{2j+1} e^{-N g(r)}\,dr$. -/
theorem lowerTruncMoment_eq_radial (N : ℕ) (g : ℝ → EReal) (j : ℕ) (a : ℝ) :
    lowerTruncMoment N g j a =
      2 * ∫ r in Set.Ioo (0 : ℝ) a, r ^ (2 * j + 1) * radialWeight N g r :=
  lowerTruncMoment_eq_radial_all N g j a

/-- Interval-integral form of $h_{j,1}(a)$ for $a \ge 0$. -/
theorem lowerTruncMoment_eq_intervalIntegral (N : ℕ) (g : ℝ → EReal) (j : ℕ) {a : ℝ}
    (ha : 0 ≤ a) :
    lowerTruncMoment N g j a = 2 * ∫ r in (0 : ℝ)..a, r ^ (2 * j + 1) * radialWeight N g r := by
  rw [lowerTruncMoment_eq_radial_all, ← integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le ha]

private theorem upperTruncMoment_eq_radial_inter (N : ℕ) (g : ℝ → EReal) (j : ℕ) (a : ℝ) :
    upperTruncMoment N g j a =
      2 * ∫ r in Set.Ioi (0 : ℝ) ∩ Set.Ioi a, r ^ (2 * j + 1) * radialWeight N g r := by
  rw [upperTruncMoment_def, show {z : ℂ | a < ‖z‖} = {z : ℂ | ‖z‖ ∈ Ioi a} from rfl,
    setIntegral_radialSet_polar measurableSet_Ioi (fun z ↦ ‖z‖ ^ (2 * j) * boltzmannWeight N g z)
      (fun r ↦ r ^ (2 * j + 1) * radialWeight N g r) (fun _ ↦ (1 : ℝ))]
  · rw [integral_Ioo_neg_pi_pi_one, smul_eq_mul]; field_simp [Real.pi_ne_zero]
  · intro r hr θ _; rw [boltzmannWeight, Complex.norm_polarCoord_symm, abs_of_pos hr]
    simp only [smul_eq_mul, mul_one]; ring

/-- Polar-coordinate representation $h_{j,2}(a) = 2 \int_a^\infty r^{2j+1} e^{-N g(r)}\,dr$
for $a \ge 0$. -/
theorem upperTruncMoment_eq_radial (N : ℕ) (g : ℝ → EReal) (j : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    upperTruncMoment N g j a =
      2 * ∫ r in Set.Ioi a, r ^ (2 * j + 1) * radialWeight N g r := by
  rw [upperTruncMoment_eq_radial_inter, inter_eq_right.mpr (Ioi_subset_Ioi ha)]

/-- Decomposition $h_j = h_{j,1}(a) + h_{j,2}(a)$ for $a \ge 0$ under radial integrability. -/
theorem planarMoment_eq_lowerTruncMoment_add_upperTruncMoment {N : ℕ} {g : ℝ → EReal} {j : ℕ}
    {a : ℝ} (ha : 0 ≤ a)
    (hint : IntegrableOn (fun r : ℝ ↦ r ^ (2 * j + 1) * radialWeight N g r) (Set.Ioi 0) volume) :
    planarMoment N g j = lowerTruncMoment N g j a + upperTruncMoment N g j a := by
  rw [planarMoment_eq_radial, lowerTruncMoment_eq_radial N g j a,
    upperTruncMoment_eq_radial N g j ha, ← integral_Ioc_eq_integral_Ioo, ← mul_add]
  congr 1
  have hdisj : Disjoint (Ioc (0 : ℝ) a) (Ioi a) :=
    Set.disjoint_left.mpr fun _ hr₁ hr₂ ↦ not_lt_of_ge hr₁.2 hr₂
  rw [← setIntegral_union hdisj measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self)
    (hint.mono_set (Ioi_subset_Ioi ha)), Ioc_union_Ioi_eq_Ioi ha]

theorem HasFiniteMoments.planarMoment_pos {N M : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N M g) {j : ℕ} (hj : j < M) : 0 < planarMoment N g j := by
  rw [planarMoment_eq_radial]; exact mul_pos zero_lt_two (h.2 j hj).2

theorem HasFiniteMoments.planarMoment_ne_zero {N M : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N M g) {j : ℕ} (hj : j < M) : planarMoment N g j ≠ 0 :=
  (h.planarMoment_pos hj).ne'

theorem HasFiniteMoments.integrableOn_pow_radialWeight {N M : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N M g) {d : ℕ} (hd₁ : 1 ≤ d) (hd₂ : d < 2 * M) :
    IntegrableOn (fun r : ℝ ↦ r ^ d * radialWeight N g r) (Set.Ioi 0) volume := by
  have hM : 0 < M := by omega
  have hjM : M - 1 < M := Nat.sub_lt hM zero_lt_one
  refine ((h.2 0 hM).1.add (h.2 (M - 1) hjM).1).mono'
    (((continuous_pow d).measurable.mul (measurable_radialWeight h.1)).aestronglyMeasurable) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
  have hr_pos : 0 < r := hr
  have hw : 0 ≤ radialWeight N g r := radialWeight_nonneg N g r
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr_pos.le _) hw)]
  dsimp only [Pi.add_apply]
  rcases le_or_gt r 1 with hr1 | hr1
  · have hle1 := mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_of_le_one hr_pos.le hr1 hd₁ : r ^ d ≤ r ^ (2 * 0 + 1)) hw
    linarith [mul_nonneg (pow_nonneg hr_pos.le (2 * (M - 1) + 1)) hw]
  · have hle2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hr1.le (by omega : d ≤ 2 * (M - 1) + 1)) hw
    linarith [mul_nonneg (pow_nonneg hr_pos.le (2 * 0 + 1)) hw]

/-- Planar integrability of $z^m \bar{z}^l e^{-N g(|z|)}$ from radial integrability of
$r^{m+l+1} e^{-N g(r)}$. -/
theorem integrable_pow_mul_conj_pow_of_radial {N : ℕ} {g : ℝ → EReal} (hg : Measurable g)
    (m l : ℕ)
    (hint : IntegrableOn (fun r : ℝ ↦ r ^ (m + l + 1) * radialWeight N g r) (Set.Ioi 0) volume) :
    Integrable (fun z : ℂ ↦ z ^ m * (starRingEnd ℂ z) ^ l * (boltzmannWeight N g z : ℂ))
      planarAreaMeasure := by
  rw [planarAreaMeasure_def]
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  refine ⟨((((continuous_pow m).measurable.mul
      ((continuous_pow l).comp Complex.continuous_conj).measurable).mul
      (Complex.continuous_ofReal.measurable.comp
        (measurable_boltzmannWeight hg)))).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← Complex.lintegral_comp_polarCoord_symm]
  have hEq : EqOn
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
        ‖Complex.polarCoord.symm p ^ m * (starRingEnd ℂ (Complex.polarCoord.symm p)) ^ l *
          (boltzmannWeight N g (Complex.polarCoord.symm p) : ℂ)‖ₑ)
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 ^ (m + l + 1) * radialWeight N g p.1) * (1 : ℝ≥0∞))
      _root_.polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    have hr' : 0 < r := hr
    dsimp only
    rw [← ofReal_norm]
    simp only [norm_mul, norm_pow, RCLike.norm_conj, Complex.norm_real, boltzmannWeight,
      Complex.norm_polarCoord_symm, abs_of_pos hr',
      Real.norm_of_nonneg (radialWeight_nonneg N g r), smul_eq_mul, mul_one,
      ← ENNReal.ofReal_mul hr'.le]
    congr 1; rw [pow_add, pow_add, pow_one]; ring
  rw [setLIntegral_congr_fun _root_.polarCoord.open_target.measurableSet hEq,
    _root_.polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
  let f1 : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (r ^ (m + l + 1) * radialWeight N g r)
  have hf1 : AEMeasurable f1 (volume.restrict (Ioi 0)) :=
    (ENNReal.measurable_ofReal.comp
      ((continuous_pow _).measurable.mul (measurable_radialWeight hg))).aemeasurable
  have hprod := lintegral_prod_mul (μ := volume.restrict (Ioi 0))
    (ν := volume.restrict (Ioo (-π) π))
    hf1 (aemeasurable_const : AEMeasurable (fun _ : ℝ ↦ (1 : ℝ≥0∞)) _)
  simp only [f1, lintegral_const, one_mul] at hprod ⊢
  rw [hprod]
  exact ENNReal.mul_lt_top
    (lt_of_le_of_lt (lintegral_ofReal_le_lintegral_eNorm _) hint.hasFiniteIntegral)
    (by simp [Real.volume_Ioo])

theorem HasFiniteMoments.integrable_pow_mul_conj_pow {N M : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N M g) {m l : ℕ} (hml : m + l + 1 < 2 * M) :
    Integrable (fun z : ℂ ↦ z ^ m * (starRingEnd ℂ z) ^ l * (boltzmannWeight N g z : ℂ))
      planarAreaMeasure :=
  integrable_pow_mul_conj_pow_of_radial h.1 m l
    (h.integrableOn_pow_radialWeight (by omega) hml)

private theorem sep_pow_mul_conj_pow (N : ℕ) (g : ℝ → EReal) (j k : ℕ) {r : ℝ} (hr : 0 < r)
    (θ : ℝ) :
    (r : ℝ) •
      (Complex.polarCoord.symm (r, θ) ^ j * (starRingEnd ℂ (Complex.polarCoord.symm (r, θ))) ^ k *
        (boltzmannWeight N g (Complex.polarCoord.symm (r, θ)) : ℂ)) =
      ((r ^ (j + k + 1) * radialWeight N g r : ℝ) : ℂ) *
        Complex.exp (((j : ℂ) - (k : ℂ)) * (θ : ℂ) * Complex.I) := by
  rw [boltzmannWeight, Complex.norm_polarCoord_symm, abs_of_pos hr, conj_polarCoord_symm_eq_mul_exp,
    polarCoord_symm_eq_mul_exp, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    Complex.real_smul]
  have hexp :
      Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I)) *
        Complex.exp ((k : ℂ) * (-(θ : ℂ) * Complex.I)) =
      Complex.exp (((j : ℂ) - (k : ℂ)) * (θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  push_cast
  calc
    (r : ℂ) * ((r : ℂ) ^ j * Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I)) *
        ((r : ℂ) ^ k * Complex.exp ((k : ℂ) * (-(θ : ℂ) * Complex.I))) *
        (radialWeight N g r : ℂ))
      = ((r : ℂ) ^ j * (r : ℂ) ^ k * (r : ℂ) * (radialWeight N g r : ℂ)) *
          (Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I)) *
            Complex.exp ((k : ℂ) * (-(θ : ℂ) * Complex.I))) := by ring
    _ = (r : ℂ) ^ (j + k + 1) * (radialWeight N g r : ℂ) *
          Complex.exp (((j : ℂ) - (k : ℂ)) * (θ : ℂ) * Complex.I) := by
        rw [hexp, pow_add, pow_add, pow_one]

/-- Angular orthogonality of $z^j \bar{z}^k e^{-N g(|z|)}$ on the disc $\{|z| < a\}$. -/
theorem integral_disc_pow_mul_conj_pow (N : ℕ) (g : ℝ → EReal) (j k : ℕ) (a : ℝ) :
    ∫ z in {z : ℂ | ‖z‖ < a},
      z ^ j * (starRingEnd ℂ z) ^ k * (boltzmannWeight N g z : ℂ) ∂planarAreaMeasure =
      if j = k then (lowerTruncMoment N g j a : ℂ) else 0 := by
  rw [show {z : ℂ | ‖z‖ < a} = {z : ℂ | ‖z‖ ∈ Iio a} from rfl,
    setIntegral_radialSet_polar measurableSet_Iio _
      (fun r ↦ ((r ^ (j + k + 1) * radialWeight N g r : ℝ) : ℂ))
      (fun θ ↦ Complex.exp (((j : ℂ) - (k : ℂ)) * (θ : ℂ) * Complex.I))
      (fun r hr θ _ ↦ sep_pow_mul_conj_pow N g j k hr θ), integral_Ioo_exp_sub_mul_I]
  split_ifs with hjk
  · subst hjk
    rw [Ioi_inter_Iio, show j + j + 1 = 2 * j + 1 by omega, integral_complex_ofReal,
      lowerTruncMoment_eq_radial_all, Complex.real_smul]
    push_cast; field_simp [Real.pi_ne_zero]
  · simp

/-- Angular orthogonality of $z^j \bar{z}^k e^{-N g(|z|)}$ on the exterior $\{|z| > a\}$. -/
theorem integral_ext_pow_mul_conj_pow (N : ℕ) (g : ℝ → EReal) (j k : ℕ) (a : ℝ) :
    ∫ z in {z : ℂ | a < ‖z‖},
      z ^ j * (starRingEnd ℂ z) ^ k * (boltzmannWeight N g z : ℂ) ∂planarAreaMeasure =
      if j = k then (upperTruncMoment N g j a : ℂ) else 0 := by
  rw [show {z : ℂ | a < ‖z‖} = {z : ℂ | ‖z‖ ∈ Ioi a} from rfl,
    setIntegral_radialSet_polar measurableSet_Ioi _
      (fun r ↦ ((r ^ (j + k + 1) * radialWeight N g r : ℝ) : ℂ))
      (fun θ ↦ Complex.exp (((j : ℂ) - (k : ℂ)) * (θ : ℂ) * Complex.I))
      (fun r hr θ _ ↦ sep_pow_mul_conj_pow N g j k hr θ), integral_Ioo_exp_sub_mul_I]
  split_ifs with hjk
  · subst hjk
    rw [show j + j + 1 = 2 * j + 1 by omega, integral_complex_ofReal,
      upperTruncMoment_eq_radial_inter, Complex.real_smul]
    push_cast; field_simp [Real.pi_ne_zero]
  · simp

/-- Angular orthogonality of $z^j \bar{z}^k e^{-N g(|z|)}$ on $\mathbb{C}$. -/
theorem integral_univ_pow_mul_conj_pow (N : ℕ) (g : ℝ → EReal) (j k : ℕ) :
    ∫ z : ℂ, z ^ j * (starRingEnd ℂ z) ^ k * (boltzmannWeight N g z : ℂ) ∂planarAreaMeasure =
      if j = k then (planarMoment N g j : ℂ) else 0 := by
  rw [← setIntegral_univ, show (univ : Set ℂ) = {z : ℂ | ‖z‖ ∈ (univ : Set ℝ)} by ext; simp,
    setIntegral_radialSet_polar MeasurableSet.univ _
      (fun r ↦ ((r ^ (j + k + 1) * radialWeight N g r : ℝ) : ℂ))
      (fun θ ↦ Complex.exp (((j : ℂ) - (k : ℂ)) * (θ : ℂ) * Complex.I))
      (fun r hr θ _ ↦ sep_pow_mul_conj_pow N g j k hr θ), integral_Ioo_exp_sub_mul_I]
  split_ifs with hjk
  · subst hjk
    rw [inter_univ, show j + j + 1 = 2 * j + 1 by omega, integral_complex_ofReal,
      planarMoment_eq_radial, Complex.real_smul]
    push_cast; field_simp [Real.pi_ne_zero]
  · simp

/-! ### 3. Rotating trap Hamiltonian and Lowest Landau Level Slater determinant -/

/-- Completing-the-square identity for the single-particle Hamiltonian in a two-dimensional
harmonic trap of frequency $\omega$ rotating at angular velocity $\Omega$. -/
theorem rotatingTrapHamiltonian_eq (m ω Ω p₁ p₂ r₁ r₂ : ℝ) (hm : m ≠ 0) :
    (p₁ ^ 2 + p₂ ^ 2) / (2 * m) + m * ω ^ 2 / 2 * (r₁ ^ 2 + r₂ ^ 2) -
      Ω * (r₁ * p₂ - r₂ * p₁) =
      ((p₁ + m * ω * r₂) ^ 2 + (p₂ - m * ω * r₁) ^ 2) / (2 * m) +
        (ω - Ω) * (r₁ * p₂ - r₂ * p₁) := by
  field_simp [hm]; ring

/-- Single-particle energy levels $E_{n_1, n_2} = 1 + (1 - \Omega) n_1 + (1 + \Omega) n_2$
of the rotating harmonic trap in dimensionless units $\hbar = m = \omega = 1$. -/
def landauEnergy (Ω : ℝ) (n₁ n₂ : ℕ) : ℝ := 1 + (1 - Ω) * (n₁ : ℝ) + (1 + Ω) * (n₂ : ℝ)

theorem landauEnergy_def (Ω : ℝ) (n₁ n₂ : ℕ) :
    landauEnergy Ω n₁ n₂ = 1 + (1 - Ω) * (n₁ : ℝ) + (1 + Ω) * (n₂ : ℝ) := by rfl

theorem landauEnergy_strictMono_left {Ω : ℝ} (hΩ : Ω < 1) :
    StrictMono fun n₁ : ℕ ↦ landauEnergy Ω n₁ 0 := by
  intro a b hab
  simp only [landauEnergy, Nat.cast_zero, mul_zero, add_zero]
  nlinarith [Nat.cast_lt (α := ℝ).mpr hab]

/-- Non-degeneracy of the $N$ lowest Landau states $(n_1, 0)$ ($n_1 < N$) when
$1 - 2/N < \Omega < 1$: every state with $n_2 \ge 1$ lies strictly above $(N - 1, 0)$. -/
theorem landauEnergy_lt_of_pos_right {N n₁ n₂ : ℕ} {Ω : ℝ}
    (hN : 0 < N) (hΩ₁ : 1 - 2 / (N : ℝ) < Ω) (hΩ₂ : Ω < 1) (hn₂ : 1 ≤ n₂) :
    landauEnergy Ω (N - 1) 0 < landauEnergy Ω n₁ n₂ := by
  simp only [landauEnergy, Nat.cast_zero, mul_zero, add_zero]
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 : (1 - Ω) * (N : ℝ) < 2 := (lt_div_iff₀ hNR).mp (by linarith)
  have hNsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    simpa using (Nat.cast_sub hN : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - ((1 : ℕ) : ℝ))
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hΩ_gt_neg1 : 0 < 1 + Ω := by
    have h2N : 2 / (N : ℝ) ≤ 2 := (div_le_iff₀ hNR).mpr (by linarith)
    linarith
  have hn₂R : (1 : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hn₂
  have hprod₂ : 1 + Ω ≤ (1 + Ω) * (n₂ : ℝ) := le_mul_of_one_le_right hΩ_gt_neg1.le hn₂R
  have hprod₁ : 0 ≤ (1 - Ω) * (n₁ : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg n₁)
  rw [hNsub]; nlinarith

/-- Unnormalized lowest Landau level single-particle eigenfunction
$\phi_k(z) = z^k e^{-|z|^2 / 2}$. -/
def lllWaveFun (k : ℕ) (z : ℂ) : ℂ := z ^ k * (Real.exp (-‖z‖ ^ 2 / 2) : ℂ)

theorem lllWaveFun_def (k : ℕ) (z : ℂ) :
    lllWaveFun k z = z ^ k * (Real.exp (-‖z‖ ^ 2 / 2) : ℂ) := by rfl

/-- The Slater determinant of the $N$ lowest Landau level wavefunctions factors into the
Vandermonde determinant times the Gaussian product $\prod_{j=1}^N e^{-|z_j|^2 / 2}$. -/
theorem det_lllWaveFun_eq_vandermonde {N : ℕ} (z : Fin N → ℂ) :
    Matrix.det (Matrix.of fun j k : Fin N ↦ lllWaveFun k.1 (z j)) =
      (Matrix.vandermonde z).det * ∏ j : Fin N, (Real.exp (-‖z j‖ ^ 2 / 2) : ℂ) := by
  rw [show (Matrix.of fun j k : Fin N ↦ lllWaveFun k.1 (z j)) =
      Matrix.of fun j k : Fin N ↦ (Real.exp (-‖z j‖ ^ 2 / 2) : ℂ) * Matrix.vandermonde z j k by
    ext j k; simp [lllWaveFun, Matrix.vandermonde_apply, mul_comm],
    Matrix.det_mul_column, mul_comm]

/-! ### 4. Coulomb gas Gibbs weights, partition functions, and probability measures -/

/-- Unnormalized Gibbs density $\prod_{j > k} |z_j - z_k|^2 \prod_{j=1}^N e^{-N g(|z_j|)}$
of the planar complex ($\beta = 2$) Coulomb gas ensemble. -/
def complexGibbsWeight (N : ℕ) (g : ℝ → EReal) (z : Fin N → ℂ) : ℝ :=
  (∏ j : Fin N, ∏ k ∈ Finset.Iio j, ‖z j - z k‖ ^ 2) * ∏ j : Fin N, boltzmannWeight N g (z j)

theorem complexGibbsWeight_def (N : ℕ) (g : ℝ → EReal) (z : Fin N → ℂ) :
    complexGibbsWeight N g z =
      (∏ j : Fin N, ∏ k ∈ Finset.Iio j, ‖z j - z k‖ ^ 2) *
        ∏ j : Fin N, boltzmannWeight N g (z j) := by rfl

theorem complexGibbsWeight_nonneg (N : ℕ) (g : ℝ → EReal) (z : Fin N → ℂ) :
    0 ≤ complexGibbsWeight N g z :=
  mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.prod_nonneg fun j _ ↦ boltzmannWeight_nonneg N g (z j))

private theorem prod_Ioi_eq_prod_Iio {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin n → Fin n → M) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j) = ∏ j : Fin n, ∏ i ∈ Finset.Iio j, f i j := by
  classical
  rw [Finset.prod_sigma', Finset.prod_sigma']
  refine Finset.prod_bij (fun p _ ↦ (⟨p.2, p.1⟩ : (_ : Fin n) × Fin n)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp; simpa using hp
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h; obtain rfl := eq_of_heq h2; rfl
  · rintro ⟨j, i⟩ hp; exact ⟨⟨i, j⟩, by simpa using hp, rfl⟩
  · rintro ⟨i, j⟩ _; rfl

/-- Squared modulus of the Vandermonde determinant equals $\prod_{j > k} |z_j - z_k|^2$. -/
theorem prod_norm_sub_sq_eq_norm_det_vandermonde_sq {N : ℕ} (z : Fin N → ℂ) :
    (∏ j : Fin N, ∏ k ∈ Finset.Iio j, ‖z j - z k‖ ^ 2) = ‖(Matrix.vandermonde z).det‖ ^ 2 := by
  rw [Matrix.det_vandermonde, prod_Ioi_eq_prod_Iio]; simp [norm_prod, Finset.prod_pow]

/-- Partition function $Z_N^{(2)}$ of the planar complex Coulomb gas ensemble. -/
def complexPartitionFun (N : ℕ) (g : ℝ → EReal) : ℝ :=
  ∫ z, complexGibbsWeight N g z ∂configAreaMeasure N

theorem complexPartitionFun_def (N : ℕ) (g : ℝ → EReal) :
    complexPartitionFun N g = ∫ z, complexGibbsWeight N g z ∂configAreaMeasure N := by rfl

/-- Joint probability measure $\mathbb{P}_N^{(2)}$ of the planar complex Coulomb gas ensemble. -/
def complexCoulombMeasure (N : ℕ) (g : ℝ → EReal) : Measure (Fin N → ℂ) :=
  (configAreaMeasure N).withDensity fun z ↦
    ENNReal.ofReal (complexGibbsWeight N g z / complexPartitionFun N g)

theorem complexCoulombMeasure_def (N : ℕ) (g : ℝ → EReal) :
    complexCoulombMeasure N g =
      (configAreaMeasure N).withDensity fun z ↦
        ENNReal.ofReal (complexGibbsWeight N g z / complexPartitionFun N g) := by rfl

/-- Unnormalized Gibbs density of the planar symplectic ($\beta = 4$) Coulomb gas ensemble. -/
def symplecticGibbsWeight (N : ℕ) (g : ℝ → EReal) (z : Fin N → ℂ) : ℝ :=
  (∏ j : Fin N, ∏ k ∈ Finset.Iio j, ‖z j - z k‖ ^ 2 * ‖z j - starRingEnd ℂ (z k)‖ ^ 2) *
    ∏ j : Fin N, ‖z j - starRingEnd ℂ (z j)‖ ^ 2 * boltzmannWeight N g (z j)

theorem symplecticGibbsWeight_def (N : ℕ) (g : ℝ → EReal) (z : Fin N → ℂ) :
    symplecticGibbsWeight N g z =
      (∏ j : Fin N, ∏ k ∈ Finset.Iio j, ‖z j - z k‖ ^ 2 * ‖z j - starRingEnd ℂ (z k)‖ ^ 2) *
        ∏ j : Fin N, ‖z j - starRingEnd ℂ (z j)‖ ^ 2 * boltzmannWeight N g (z j) := by rfl

theorem symplecticGibbsWeight_nonneg (N : ℕ) (g : ℝ → EReal) (z : Fin N → ℂ) :
    0 ≤ symplecticGibbsWeight N g z :=
  mul_nonneg
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
      mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (Finset.prod_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (boltzmannWeight_nonneg N g (z j)))

/-- Conjugation-paired $2N$-tuple $(z_0, \bar{z}_0, \dots, z_{N-1}, \bar{z}_{N-1})$ sending
$2j \mapsto z_j$ and $2j + 1 \mapsto \bar{z}_j$. -/
def symplecticPairTuple {N : ℕ} (z : Fin N → ℂ) : Fin (2 * N) → ℂ :=
  fun r ↦ if r.1 % 2 = 0 then z ⟨r.1 / 2, by omega⟩ else starRingEnd ℂ (z ⟨r.1 / 2, by omega⟩)

theorem symplecticPairTuple_def {N : ℕ} (z : Fin N → ℂ) (r : Fin (2 * N)) :
    symplecticPairTuple z r =
      if r.1 % 2 = 0 then z ⟨r.1 / 2, by omega⟩ else starRingEnd ℂ (z ⟨r.1 / 2, by omega⟩) := by rfl

@[simp, grind =]
theorem symplecticPairTuple_two_mul {N : ℕ} (z : Fin N → ℂ) (j : Fin N) :
    symplecticPairTuple z ⟨2 * j.1, by omega⟩ = z j := by
  have hdiv : (2 * j.1) / 2 = j.1 := by omega
  simp [symplecticPairTuple, hdiv]

@[simp, grind =]
theorem symplecticPairTuple_two_mul_add_one {N : ℕ} (z : Fin N → ℂ) (j : Fin N) :
    symplecticPairTuple z ⟨2 * j.1 + 1, by omega⟩ = starRingEnd ℂ (z j) := by
  have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
  simp [symplecticPairTuple, hdiv]

private theorem prod_fin_two_mul {M : Type*} [CommMonoid M] {N : ℕ} (f : Fin (2 * N) → M) :
    (∏ r : Fin (2 * N), f r) =
      ∏ j : Fin N, f ⟨2 * j.1, by omega⟩ * f ⟨2 * j.1 + 1, by omega⟩ := by
  induction N with
  | zero => simp
  | succ n ih =>
    let e : Fin (2 * n + 1 + 1) ≃ Fin (2 * (n + 1)) := finCongr (by omega)
    have hprev : (∏ i : Fin (2 * n), f (e (Fin.castSucc (Fin.castSucc i)))) =
        ∏ j : Fin n,
          f ⟨2 * (Fin.castSucc j).1, by omega⟩ * f ⟨2 * (Fin.castSucc j).1 + 1, by omega⟩ :=
      ih (fun i ↦ f ⟨i.1, by omega⟩)
    rw [← Equiv.prod_comp e, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, hprev, mul_assoc]
    conv_rhs => rw [Fin.prod_univ_castSucc]
    rfl

private theorem prod_Iio_fin_val {M : Type*} [CommMonoid M] {a b : ℕ} (u : Fin a) (v : Fin b)
    (huv : u.1 = v.1) (f : Fin a → M) (g : Fin b → M)
    (hfg : ∀ (x : Fin a) (y : Fin b), x.1 = y.1 → x.1 < u.1 → f x = g y) :
    (∏ x ∈ Finset.Iio u, f x) = ∏ y ∈ Finset.Iio v, g y := by
  have hv := v.2
  refine Finset.prod_bij
    (fun (x : Fin a) (hx : x ∈ Finset.Iio u) ↦
      (⟨x.1, by have h : x < u := Finset.mem_Iio.mp hx; exact Nat.lt_trans (huv ▸ h) hv⟩ : Fin b))
    (fun (x : Fin a) (hx : x ∈ Finset.Iio u) ↦ by
      have hxlt : x.1 < u.1 := Fin.lt_def.mp (Finset.mem_Iio.mp hx)
      exact Finset.mem_Iio.mpr (Fin.lt_def.mpr (by simpa [huv] using hxlt)))
    (fun (x₁ : Fin a) _ (x₂ : Fin a) _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun (y : Fin b) (hy : y ∈ Finset.Iio v) ↦
      ⟨⟨y.1, by have h : y < v := Finset.mem_Iio.mp hy; exact Nat.lt_trans (huv.symm ▸ h) u.2⟩,
        Finset.mem_Iio.mpr (Fin.lt_def.mpr
          (by simpa [huv] using Fin.lt_def.mp (Finset.mem_Iio.mp hy))),
        Fin.ext rfl⟩)
    (fun x hx ↦ hfg x ⟨x.1, _⟩ rfl (Fin.lt_def.mp (Finset.mem_Iio.mp hx)))

/-- Exact $2N \times 2N$ paired-Vandermonde determinant factorization for the symplectic Coulomb
gas interaction factor. -/
theorem prod_sub_conj_mul_det_vandermonde_symplecticPairTuple {N : ℕ} (z : Fin N → ℂ) :
    (∏ j : Fin N, (z j - starRingEnd ℂ (z j))) *
      (Matrix.vandermonde (symplecticPairTuple z)).det =
      (∏ j : Fin N, (‖z j - starRingEnd ℂ (z j)‖ ^ 2 : ℂ)) *
        ∏ j : Fin N, ∏ k ∈ Finset.Iio j,
          ((‖z j - z k‖ ^ 2 * ‖z j - starRingEnd ℂ (z k)‖ ^ 2 : ℝ) : ℂ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    let z' : Fin n → ℂ := z ∘ Fin.castSucc
    let zn : ℂ := z (Fin.last n)
    let e : Fin (2 * n + 1 + 1) ≃ Fin (2 * (n + 1)) := finCongr (by omega)
    have h_val {r : Fin (2 * (n + 1))} {i : Fin (2 * n)} (hri : r.1 = i.1) :
        symplecticPairTuple z r = symplecticPairTuple z' i := by
      simp only [symplecticPairTuple, hri]; split_ifs <;> rfl
    have h_2n : symplecticPairTuple z (e (Fin.castSucc (Fin.last (2 * n)))) = zn := by
      have hd : (2 * n) / 2 = n := by omega
      simp [symplecticPairTuple, zn, e, hd, Fin.last]
    have h_2n1 : symplecticPairTuple z (e (Fin.last (2 * n + 1))) = starRingEnd ℂ zn := by
      have hd : (2 * n + 1) / 2 = n := by omega
      simp [symplecticPairTuple, zn, e, hd, Fin.last]
    have hdet : (Matrix.vandermonde (symplecticPairTuple z)).det =
        (Matrix.vandermonde (symplecticPairTuple z')).det *
          (∏ r : Fin (2 * n), (zn - symplecticPairTuple z' r)) *
          ((starRingEnd ℂ zn - zn) *
            ∏ r : Fin (2 * n), (starRingEnd ℂ zn - symplecticPairTuple z' r)) := by
      rw [Matrix.det_vandermonde, prod_Ioi_eq_prod_Iio, ← Equiv.prod_comp e,
        Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      have hp1 : (∏ i : Fin (2 * n), ∏ r ∈ Finset.Iio (e (Fin.castSucc (Fin.castSucc i))),
          (symplecticPairTuple z (e (Fin.castSucc (Fin.castSucc i))) -
            symplecticPairTuple z r)) = (Matrix.vandermonde (symplecticPairTuple z')).det := by
        rw [Matrix.det_vandermonde, prod_Ioi_eq_prod_Iio]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [h_val (i := i) rfl]
        exact prod_Iio_fin_val (e (Fin.castSucc (Fin.castSucc i))) i rfl _ _
          fun r r' hrr' _ ↦ congrArg (symplecticPairTuple z' i - ·) (h_val hrr')
      have hp_univ (c : ℂ) : (∏ r ∈ Finset.Iio (e (Fin.castSucc (Fin.last (2 * n)))),
          (c - symplecticPairTuple z r)) = ∏ r' : Fin (2 * n), (c - symplecticPairTuple z' r') :=
        Finset.prod_bij
          (fun (r : Fin (2 * (n + 1))) (hr : r ∈ Finset.Iio (e (Fin.castSucc (Fin.last (2 * n))))) ↦
            (⟨r.1, Fin.lt_def.mp (Finset.mem_Iio.mp hr)⟩ : Fin (2 * n)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun r' _ ↦
            ⟨⟨r'.1, by omega⟩, Finset.mem_Iio.mpr (Fin.lt_def.mpr r'.2), Fin.ext rfl⟩)
          (fun (r : Fin (2 * (n + 1))) (hr : r ∈ Finset.Iio (e (Fin.castSucc (Fin.last (2 * n))))) ↦
            congrArg (c - ·)
              (h_val (i := ⟨r.1, Fin.lt_def.mp (Finset.mem_Iio.mp hr)⟩) rfl))
      have hp2 : (∏ r ∈ Finset.Iio (e (Fin.castSucc (Fin.last (2 * n)))),
          (symplecticPairTuple z (e (Fin.castSucc (Fin.last (2 * n)))) -
            symplecticPairTuple z r)) = ∏ r : Fin (2 * n), (zn - symplecticPairTuple z' r) := by
        rw [h_2n]; exact hp_univ zn
      have hp3 : (∏ r ∈ Finset.Iio (e (Fin.last (2 * n + 1))),
          (symplecticPairTuple z (e (Fin.last (2 * n + 1))) - symplecticPairTuple z r)) =
          (starRingEnd ℂ zn - zn) *
            ∏ r : Fin (2 * n), (starRingEnd ℂ zn - symplecticPairTuple z' r) := by
        have hIio : Finset.Iio (e (Fin.last (2 * n + 1))) =
            insert (e (Fin.castSucc (Fin.last (2 * n))))
              (Finset.Iio (e (Fin.castSucc (Fin.last (2 * n))))) := by
          ext r; simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, e,
            finCongr_apply, Fin.val_cast, Fin.val_last, Fin.val_castSucc]; omega
        rw [h_2n1, hIio, Finset.prod_insert (by simp), h_2n, hp_univ (starRingEnd ℂ zn)]
      rw [hp1, hp2, hp3]
    rw [Fin.prod_univ_castSucc (f := fun j : Fin (n + 1) ↦ z j - starRingEnd ℂ (z j)), hdet]
    have hlhs_rearr :
        ((∏ i : Fin n, (z' i - starRingEnd ℂ (z' i))) * (zn - starRingEnd ℂ zn)) *
          ((Matrix.vandermonde (symplecticPairTuple z')).det *
            (∏ r : Fin (2 * n), (zn - symplecticPairTuple z' r)) *
            ((starRingEnd ℂ zn - zn) *
              ∏ r : Fin (2 * n), (starRingEnd ℂ zn - symplecticPairTuple z' r))) =
        ((∏ i : Fin n, (z' i - starRingEnd ℂ (z' i))) *
          (Matrix.vandermonde (symplecticPairTuple z')).det) *
          ((zn - starRingEnd ℂ zn) * (starRingEnd ℂ zn - zn)) *
          ((∏ r : Fin (2 * n), (zn - symplecticPairTuple z' r)) *
            ∏ r : Fin (2 * n), (starRingEnd ℂ zn - symplecticPairTuple z' r)) := by ring
    change ((∏ i : Fin n, (z' i - starRingEnd ℂ (z' i))) * (zn - starRingEnd ℂ zn)) * _ = _
    rw [hlhs_rearr, ih z']
    have hdiag_last : (zn - starRingEnd ℂ zn) * (starRingEnd ℂ zn - zn) =
        (‖zn - starRingEnd ℂ zn‖ ^ 2 : ℂ) := by
      rw [← (by simp : starRingEnd ℂ (zn - starRingEnd ℂ zn) = starRingEnd ℂ zn - zn),
        Complex.mul_conj']
    have hoff_last :
        (∏ r : Fin (2 * n), (zn - symplecticPairTuple z' r)) *
          (∏ r : Fin (2 * n), (starRingEnd ℂ zn - symplecticPairTuple z' r)) =
        ∏ k : Fin n, ((‖zn - z' k‖ ^ 2 * ‖zn - starRingEnd ℂ (z' k)‖ ^ 2 : ℝ) : ℂ) := by
      rw [prod_fin_two_mul, prod_fin_two_mul, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp only [symplecticPairTuple_two_mul, symplecticPairTuple_two_mul_add_one]
      rw [(by simp : starRingEnd ℂ zn - starRingEnd ℂ (z' k) = starRingEnd ℂ (zn - z' k)),
        (by simp : starRingEnd ℂ zn - z' k = starRingEnd ℂ (zn - starRingEnd ℂ (z' k)))]
      calc
        (zn - z' k) * (zn - starRingEnd ℂ (z' k)) *
            (starRingEnd ℂ (zn - starRingEnd ℂ (z' k)) * starRingEnd ℂ (zn - z' k))
          = ((zn - z' k) * starRingEnd ℂ (zn - z' k)) *
              ((zn - starRingEnd ℂ (z' k)) * starRingEnd ℂ (zn - starRingEnd ℂ (z' k))) := by ring
        _ = ((‖zn - z' k‖ ^ 2 * ‖zn - starRingEnd ℂ (z' k)‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj', Complex.mul_conj']; push_cast; rfl
    rw [hdiag_last, hoff_last,
      Fin.prod_univ_castSucc (f := fun j : Fin (n + 1) ↦ (‖z j - starRingEnd ℂ (z j)‖ ^ 2 : ℂ)),
      Fin.prod_univ_castSucc]
    have hIio_last : (∏ k ∈ Finset.Iio (Fin.last n),
        ((‖z (Fin.last n) - z k‖ ^ 2 * ‖z (Fin.last n) - starRingEnd ℂ (z k)‖ ^ 2 : ℝ) : ℂ)) =
        ∏ k : Fin n, ((‖zn - z' k‖ ^ 2 * ‖zn - starRingEnd ℂ (z' k)‖ ^ 2 : ℝ) : ℂ) :=
      Finset.prod_bij
        (fun (k : Fin (n + 1)) (hk : k ∈ Finset.Iio (Fin.last n)) ↦
          (⟨k.1, Fin.lt_def.mp (Finset.mem_Iio.mp hk)⟩ : Fin n))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun k' _ ↦ ⟨Fin.castSucc k', Finset.mem_Iio.mpr (Fin.castSucc_lt_last k'), Fin.ext rfl⟩)
        fun (k : Fin (n + 1)) (hk : k ∈ Finset.Iio (Fin.last n)) ↦ by
          have hkeq : k = Fin.castSucc ⟨k.1, Fin.lt_def.mp (Finset.mem_Iio.mp hk)⟩ := Fin.ext rfl
          dsimp only [zn, z', Function.comp_apply]; rw [← hkeq]
    have hIio_prev : (∏ i : Fin n, ∏ k ∈ Finset.Iio (Fin.castSucc i),
        ((‖z (Fin.castSucc i) - z k‖ ^ 2 *
          ‖z (Fin.castSucc i) - starRingEnd ℂ (z k)‖ ^ 2 : ℝ) : ℂ)) =
        ∏ i : Fin n, ∏ k ∈ Finset.Iio i,
          ((‖z' i - z' k‖ ^ 2 * ‖z' i - starRingEnd ℂ (z' k)‖ ^ 2 : ℝ) : ℂ) :=
      Finset.prod_congr rfl fun i _ ↦ prod_Iio_fin_val (Fin.castSucc i) i rfl _ _
        fun k k' hkk' _ ↦ by
          have hkcast : k = Fin.castSucc k' := Fin.ext hkk'
          dsimp only [z', Function.comp_apply]; rw [hkcast]
    rw [hIio_last, hIio_prev]; dsimp [z', zn]; ring

/-- Partition function $Z_N^{(4)}$ of the planar symplectic Coulomb gas ensemble. -/
def symplecticPartitionFun (N : ℕ) (g : ℝ → EReal) : ℝ :=
  ∫ z, symplecticGibbsWeight N g z ∂configAreaMeasure N

theorem symplecticPartitionFun_def (N : ℕ) (g : ℝ → EReal) :
    symplecticPartitionFun N g = ∫ z, symplecticGibbsWeight N g z ∂configAreaMeasure N := by rfl

/-- Joint probability measure $\mathbb{P}_N^{(4)}$ of the planar symplectic Coulomb gas ensemble. -/
def symplecticCoulombMeasure (N : ℕ) (g : ℝ → EReal) : Measure (Fin N → ℂ) :=
  (configAreaMeasure N).withDensity fun z ↦
    ENNReal.ofReal (symplecticGibbsWeight N g z / symplecticPartitionFun N g)

theorem symplecticCoulombMeasure_def (N : ℕ) (g : ℝ → EReal) :
    symplecticCoulombMeasure N g =
      (configAreaMeasure N).withDensity fun z ↦
        ENNReal.ofReal (symplecticGibbsWeight N g z / symplecticPartitionFun N g) := by rfl

end Papers.arxiv_2206_08815
