module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. B. Drissi, S. Lounis, E. H. Saidi,
   "Higher order topological matter and fractional chiral states", arXiv:2211.02362 (v1),
   https://arxiv.org/abs/2211.02362, DOI: https://doi.org/10.1140/epjp/s13360-022-02975-2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Papers.arxiv_2211_02362.ContinuumDirac

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Real-Space Evanescent Corner Zero Modes

Formalizes Section 4.2 (*Chiral zero modes* and *Solving the zero mode eq*, `eqs. (1007)`–`(ch)`,
Figure 3 `oc1.eps`) of L. B. Drissi, S. Lounis, and E. H. Saidi, *Higher order topological matter
and fractional chiral states* (`arXiv:2211.02362v1`).

## Main declarations

- `realSpaceDiracOp`, `realSpaceDiracOp_const_smul`: real-space covariant Dirac operator
  `-i ∑_i Υ_i (∂_i + g_i C_i)` (`eqs. (1007), (kh), (3d)`).
- `evanescentWave`, `realSpaceDiracOp_evanescentWave_eq_zero`: evanescent corner wave functions
  `exp(-m · (r - r₀)) Ω` and exact annihilation on simultaneous `C_i`-eigenstates (`eq. (wf)`).
- `spatialOctant`, `octantRay`, `integrableOn_evanescentWave_norm_sq_iff`,
  `integral_evanescentWave_norm_sq`: spatial octants `O_ε(r₀)`, exact `L²` integrability criterion
  `0 < ε_i m_i`, and closed-form octant integral `‖Ω‖² / (8 |m_x m_y m_z|)`.
- `normalizedCornerState`, `matrixExpCornerWave`, `matrixExpCornerWave_eq_normalizedCornerState`,
  `integral_normalizedCornerState_norm_sq`, `integral_univ_indicator_normalizedCornerState_norm_sq`,
  `realSpaceDiracOp_normalizedCornerState_eq_zero`, `gamma7_mulVec_normalizedCornerState`:
  unit-normalized corner states with prefactor `√(8 |m_x m_y m_z|)` (`eqs. (om), (rl)`).
- `chiralEigenvalue`, `cornerWaveOfCharge`, `realSpaceDiracOp_cornerWaveOfCharge_eq_zero`,
  `gamma7_mulVec_cornerWaveOfCharge`: normalized corner modes parameterized by `q : Fin 3 → Bool`
  (`eqs. (3q), (ch)`).

## Source correspondence

- `1Manuscript.tex`: Section 4.2, eqs. `(1007)`, `(wf)`, `(kh)`,
  `(3d)`, `(om)`, `(1103)`, `(1112)`, `(rl)`, `(ch)`, and Figure 3 (`oc1.eps`).

## Formalization notes

See `Papers/arxiv-2211.02362/README.md` (`## Formalization Notes`)
for the sign in `D_i = ∂_i + φ_i` (`eq. (3d)`) and the `L²` normalization factor
`√(8 |m_x m_y m_z|)` (`L1123`, `L1291`, `L1396`, `eq. (rl)`).
-/

public section

namespace Papers.arxiv_2211_02362

open Matrix Complex MeasureTheory Set Filter
open scoped Topology

section RealSpaceCornerZeroModes

/-- Real-space Dirac operator `H₀ = -i ∑_i Υ_i (∂_i + g_i C_i)` (`eqs. (1007), (kh), (3d)`). -/
noncomputable def realSpaceDiracOp (g : Fin 3 → ℝ) (Ψ : (Fin 3 → ℝ) → SpinorVec)
    (r : Fin 3 → ℝ) : SpinorVec :=
  (-I) • ∑ i : Fin 3,
    upsilon i *ᵥ (deriv (fun t ↦ Ψ (Function.update r i t)) (r i) +
      (g i : ℂ) • (chiralOp i *ᵥ Ψ r))

/-- Definitional unfolding of `realSpaceDiracOp`. -/
theorem realSpaceDiracOp_def (g : Fin 3 → ℝ) (Ψ : (Fin 3 → ℝ) → SpinorVec)
    (r : Fin 3 → ℝ) :
    realSpaceDiracOp g Ψ r =
      (-I) • ∑ i : Fin 3,
        upsilon i *ᵥ (deriv (fun t ↦ Ψ (Function.update r i t)) (r i) +
          (g i : ℂ) • (chiralOp i *ᵥ Ψ r)) := by rfl

/-- Constant scalar homogeneity of `realSpaceDiracOp`. -/
theorem realSpaceDiracOp_const_smul (g : Fin 3 → ℝ) (c : ℂ) (ψ : (Fin 3 → ℝ) → SpinorVec)
    (hψ : ∀ i r, DifferentiableAt ℝ (fun t ↦ ψ (Function.update r i t)) (r i)) (r : Fin 3 → ℝ) :
    realSpaceDiracOp g (fun r' ↦ c • ψ r') r = c • realSpaceDiracOp g ψ r := by
  rw [realSpaceDiracOp_def, realSpaceDiracOp_def]
  have hderiv : ∀ i : Fin 3,
      deriv (fun t ↦ c • ψ (Function.update r i t)) (r i) =
        c • deriv (fun t ↦ ψ (Function.update r i t)) (r i) := fun i ↦
    deriv_const_smul c (hψ i r)
  have hsum : (∑ i : Fin 3, upsilon i *ᵥ
      (deriv (fun t ↦ c • ψ (Function.update r i t)) (r i) +
        (g i : ℂ) • (chiralOp i *ᵥ (c • ψ r)))) =
      c • ∑ i : Fin 3, upsilon i *ᵥ
        (deriv (fun t ↦ ψ (Function.update r i t)) (r i) +
          (g i : ℂ) • (chiralOp i *ᵥ ψ r)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hderiv i, mulVec_smul, smul_comm (g i : ℂ) c, ← smul_add, ← smul_mulVec]
    exact mulVec_smul (upsilon i) c _
  rw [hsum, smul_comm (-I) c]

/-- Evanescent corner wave function `exp(-m · (r - r₀)) Ω` (`eqs. (wf), (om), (1112)`). -/
noncomputable def evanescentWave (m r₀ : Fin 3 → ℝ) (Ω : SpinorVec) (r : Fin 3 → ℝ) :
    SpinorVec :=
  (Real.exp (-∑ i : Fin 3, m i * (r i - r₀ i)) : ℂ) • Ω

/-- Definitional unfolding of `evanescentWave`. -/
theorem evanescentWave_def (m r₀ : Fin 3 → ℝ) (Ω : SpinorVec) (r : Fin 3 → ℝ) :
    evanescentWave m r₀ Ω r = (Real.exp (-∑ i : Fin 3, m i * (r i - r₀ i)) : ℂ) • Ω := by rfl

/-- Coordinate derivative of `evanescentWave m r₀ Ω` along axis `i`. -/
theorem hasDerivAt_evanescentWave_coord (m r₀ : Fin 3 → ℝ) (Ω : SpinorVec)
    (r : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ evanescentWave m r₀ Ω (Function.update r i t))
      (((-m i : ℝ) : ℂ) • evanescentWave m r₀ Ω r) (r i) := by
  let rest : ℝ := ∑ j ∈ Finset.univ.erase i, m j * (r j - r₀ j)
  have hsum : ∀ t : ℝ, (∑ j : Fin 3, m j * (Function.update r i t j - r₀ j)) =
      m i * (t - r₀ i) + rest := fun t ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  have hd_lin : HasDerivAt (fun t : ℝ ↦ -(m i * (t - r₀ i) + rest)) (-m i) (r i) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - r₀ i) 1 (r i) := (hasDerivAt_id (r i)).sub_const _
    have h2 : HasDerivAt (fun t : ℝ ↦ m i * (t - r₀ i) + rest) (m i) (r i) := by
      simpa using (h1.const_mul (m i)).add_const rest
    exact h2.neg
  have hd_c : HasDerivAt
      (fun t : ℝ ↦ (Real.exp (-(m i * (t - r₀ i) + rest)) : ℂ) • Ω)
      (((Real.exp (-(m i * (r i - r₀ i) + rest)) * (-m i) : ℝ) : ℂ) • Ω) (r i) :=
    (hd_lin.exp.ofReal_comp).smul_const Ω
  have hfun : (fun t : ℝ ↦ evanescentWave m r₀ Ω (Function.update r i t)) =
      (fun t : ℝ ↦ (Real.exp (-(m i * (t - r₀ i) + rest)) : ℂ) • Ω) :=
    funext fun t ↦ by simp [evanescentWave_def, hsum t]
  rw [hfun]
  convert hd_c using 1
  have h0 : (∑ j : Fin 3, m j * (r j - r₀ j)) = m i * (r i - r₀ i) + rest := by
    simpa [Function.update_eq_self] using hsum (r i)
  rw [evanescentWave_def, Complex.ofReal_mul, mul_comm, smul_smul]
  congr 2
  exact congrArg Complex.ofReal (congrArg Real.exp (congrArg Neg.neg h0))

/-- Evanescent waves polarized by a simultaneous `C_i`-eigenstate `Ω` with decay vector
`m_i = θ_i g_i` are exact zero modes of `realSpaceDiracOp g` everywhere on `ℝ³`
(`eqs. (wf), (1112)`). -/
theorem realSpaceDiracOp_evanescentWave_eq_zero (g θ r₀ : Fin 3 → ℝ) (Ω : SpinorVec)
    {m : Fin 3 → ℝ} (hm : m = fun i ↦ θ i * g i)
    (hΩ : ∀ i : Fin 3, chiralOp i *ᵥ Ω = (θ i : ℂ) • Ω) (r : Fin 3 → ℝ) :
    realSpaceDiracOp g (evanescentWave m r₀ Ω) r = 0 := by
  rw [realSpaceDiracOp_def]
  suffices h : ∀ i : Fin 3,
      deriv (fun t ↦ evanescentWave m r₀ Ω (Function.update r i t)) (r i) +
        (g i : ℂ) • (chiralOp i *ᵥ evanescentWave m r₀ Ω r) = 0 by
    simp only [h, mulVec_zero, Finset.sum_const_zero, smul_zero]
  intro i
  rw [(hasDerivAt_evanescentWave_coord m r₀ Ω r i).deriv]
  have hch : chiralOp i *ᵥ evanescentWave m r₀ Ω r = (θ i : ℂ) • evanescentWave m r₀ Ω r := by
    simp only [evanescentWave_def, mulVec_smul, hΩ i, smul_smul, mul_comm]
  have hzero : -m i + g i * θ i = 0 := by rw [hm]; dsimp; ring
  rw [hch, smul_smul, ← Complex.ofReal_mul, ← add_smul, ← Complex.ofReal_add, hzero,
    Complex.ofReal_zero, zero_smul]

/-- Spatial octant `O_ε(r₀) = {r ∈ ℝ³ | ∀ i, 0 < ε_i (r_i - r_{0,i})}` with corner `r₀`
(`Fig. 3`, `L1127-1131`). -/
def spatialOctant (ε r₀ : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {r | ∀ i : Fin 3, 0 < ε i * (r i - r₀ i)}

/-- Membership characterization for `spatialOctant`. -/
@[simp]
theorem mem_spatialOctant_iff (ε r₀ r : Fin 3 → ℝ) :
    r ∈ spatialOctant ε r₀ ↔ ∀ i : Fin 3, 0 < ε i * (r i - r₀ i) := Iff.rfl

/-- Coordinate half-line `{x : ℝ | 0 < s * (x - c)}` determined by sign `s` and basepoint `c`. -/
def octantRay (s c : ℝ) : Set ℝ := {x : ℝ | 0 < s * (x - c)}

/-- Membership characterization for `octantRay`. -/
@[simp]
theorem mem_octantRay_iff (s c x : ℝ) : x ∈ octantRay s c ↔ 0 < s * (x - c) := Iff.rfl

/-- For `s > 0`, `octantRay s c = Ioi c`. -/
theorem octantRay_eq_Ioi {s c : ℝ} (hs : 0 < s) : octantRay s c = Ioi c := by
  ext x; simp [mem_octantRay_iff, mul_pos_iff_of_pos_left hs, sub_pos]

/-- For `s < 0`, `octantRay s c = Iio c`. -/
theorem octantRay_eq_Iio {s c : ℝ} (hs : s < 0) : octantRay s c = Iio c := by
  ext x; simp only [mem_octantRay_iff, mem_Iio]
  exact ⟨fun h ↦ sub_neg.mp (neg_of_mul_pos_right h hs.le),
    fun h ↦ mul_pos_of_neg_of_neg hs (sub_neg.mpr h)⟩

/-- Every `octantRay s c` is measurable. -/
theorem measurableSet_octantRay (s c : ℝ) : MeasurableSet (octantRay s c) :=
  measurableSet_lt measurable_const (measurable_const.mul (measurable_id.sub measurable_const))

/-- A spatial octant `spatialOctant ε r₀` is the Cartesian product of the three coordinate
half-lines `octantRay (ε i) (r₀ i)`. -/
theorem spatialOctant_eq_pi_octantRay (ε r₀ : Fin 3 → ℝ) :
    spatialOctant ε r₀ = Set.univ.pi (fun i ↦ octantRay (ε i) (r₀ i)) := by
  ext r; simp [mem_spatialOctant_iff, mem_octantRay_iff]

/-- Every spatial octant `spatialOctant ε r₀` is measurable in `ℝ³`. -/
theorem measurableSet_spatialOctant (ε r₀ : Fin 3 → ℝ) :
    MeasurableSet (spatialOctant ε r₀) := by
  rw [spatialOctant_eq_pi_octantRay]
  exact MeasurableSet.univ_pi fun i ↦ measurableSet_octantRay (ε i) (r₀ i)

/-- Euclidean `ℓ²` norm squared on `SpinorSpace` equals `(star v ⬝ᵥ v).re`. -/
theorem spinorSpace_norm_sq_eq (v : SpinorVec) :
    ‖(WithLp.toLp 2 v : SpinorSpace)‖ ^ 2 = (star v ⬝ᵥ v).re := by
  simp [EuclideanSpace.norm_sq_eq, dotProduct, Complex.sq_norm, Complex.normSq_apply]

/-- Pointwise `ℓ²` norm squared of `evanescentWave m r₀ Ω r`. -/
theorem norm_sq_evanescentWave (m r₀ : Fin 3 → ℝ) (Ω : SpinorVec) (r : Fin 3 → ℝ) :
    ‖(WithLp.toLp 2 (evanescentWave m r₀ Ω r) : SpinorSpace)‖ ^ 2 =
      Real.exp (-2 * ∑ i : Fin 3, m i * (r i - r₀ i)) * (star Ω ⬝ᵥ Ω).re := by
  rw [spinorSpace_norm_sq_eq]
  have hexp : Real.exp (-2 * ∑ i : Fin 3, m i * (r i - r₀ i)) =
      Real.exp (-∑ i : Fin 3, m i * (r i - r₀ i)) *
        Real.exp (-∑ i : Fin 3, m i * (r i - r₀ i)) := by rw [← Real.exp_add]; ring_nf
  simp only [evanescentWave_def, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
    Complex.star_def, map_mul, Complex.conj_ofReal, Complex.re_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  calc ((Real.exp (-∑ i : Fin 3, m i * (r i - r₀ i)) : ℂ) * starRingEnd ℂ (Ω α) *
          ((Real.exp (-∑ i : Fin 3, m i * (r i - r₀ i)) : ℂ) * Ω α)).re
      = (((Real.exp (-∑ i : Fin 3, m i * (r i - r₀ i)) *
            Real.exp (-∑ i : Fin 3, m i * (r i - r₀ i)) : ℝ) : ℂ) *
          (starRingEnd ℂ (Ω α) * Ω α)).re := by rw [Complex.ofReal_mul]; ring_nf
    _ = Real.exp (-2 * ∑ i : Fin 3, m i * (r i - r₀ i)) *
          (starRingEnd ℂ (Ω α) * Ω α).re := by rw [Complex.re_ofReal_mul, ← hexp]

private lemma volume_octantRay_eq_top {s c : ℝ} (hs : s ≠ 0) : volume (octantRay s c) = ⊤ := by
  rcases lt_trichotomy s 0 with h | h | h
  · rw [octantRay_eq_Iio h]; exact Real.volume_Iio
  · exact absurd h hs
  · rw [octantRay_eq_Ioi h]; exact Real.volume_Ioi

private lemma integrableOn_exp_octantRay {s μ c : ℝ} (h : 0 < s * μ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-2 * μ * (x - c))) (octantRay s c) := by
  have hs : s ≠ 0 := left_ne_zero_of_mul h.ne'
  rcases lt_trichotomy s 0 with hs_neg | hs_zero | hs_pos
  · have hμ : μ < 0 := neg_of_mul_pos_right h hs_neg.le
    rw [octantRay_eq_Iio hs_neg]
    have heq : (fun x : ℝ ↦ Real.exp (-2 * μ * (x - c))) =
        (fun x : ℝ ↦ Real.exp (2 * μ * c) * Real.exp ((-2 * μ) * x)) :=
      funext fun x ↦ by rw [← Real.exp_add]; ring_nf
    rw [heq]
    exact ((integrableOn_exp_mul_Iic (by linarith : 0 < -2 * μ) c).mono_set
      Iio_subset_Iic_self).const_mul _
  · exact absurd hs_zero hs
  · have hμ : 0 < μ := pos_of_mul_pos_right h hs_pos.le
    rw [octantRay_eq_Ioi hs_pos]
    have heq : (fun x : ℝ ↦ Real.exp (-2 * μ * (x - c))) =
        (fun x : ℝ ↦ Real.exp (2 * μ * c) * Real.exp ((-2 * μ) * x)) :=
      funext fun x ↦ by rw [← Real.exp_add]; ring_nf
    rw [heq]
    exact (integrableOn_exp_mul_Ioi (by linarith : -2 * μ < 0) c).const_mul _

/-- Exact 1D improper integral of `exp(-2 μ (x - c))` over `octantRay s c` when `0 < s μ`. -/
theorem integral_exp_octantRay {s μ c : ℝ} (h : 0 < s * μ) :
    (∫ x : ℝ in octantRay s c, Real.exp (-2 * μ * (x - c))) = 1 / (2 * |μ|) := by
  have hs : s ≠ 0 := left_ne_zero_of_mul h.ne'
  rcases lt_trichotomy s 0 with hs_neg | hs_zero | hs_pos
  · have hμ : μ < 0 := neg_of_mul_pos_right h hs_neg.le
    rw [octantRay_eq_Iio hs_neg, abs_of_neg hμ]
    have heq : (∫ x : ℝ in Iio c, Real.exp (-2 * μ * (x - c))) =
        ∫ x : ℝ in Iio c, Real.exp (2 * μ * c) * Real.exp ((-2 * μ) * x) :=
      setIntegral_congr_fun measurableSet_Iio fun x _ ↦ by rw [← Real.exp_add]; ring_nf
    rw [heq, integral_const_mul, setIntegral_congr_set Iio_ae_eq_Iic,
      integral_exp_mul_Iic (by linarith : 0 < -2 * μ) c]
    calc Real.exp (2 * μ * c) * (Real.exp (-2 * μ * c) / (-2 * μ))
        = Real.exp (2 * μ * c + -2 * μ * c) / (-2 * μ) := by rw [Real.exp_add]; ring
      _ = 1 / (2 * -μ) := by norm_num
  · exact absurd hs_zero hs
  · have hμ : 0 < μ := pos_of_mul_pos_right h hs_pos.le
    rw [octantRay_eq_Ioi hs_pos, abs_of_pos hμ]
    have heq : (∫ x : ℝ in Ioi c, Real.exp (-2 * μ * (x - c))) =
        ∫ x : ℝ in Ioi c, Real.exp (2 * μ * c) * Real.exp ((-2 * μ) * x) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [← Real.exp_add]; ring_nf
    rw [heq, integral_const_mul, integral_exp_mul_Ioi (by linarith : -2 * μ < 0) c]
    calc Real.exp (2 * μ * c) * (-Real.exp (-2 * μ * c) / (-2 * μ))
        = Real.exp (2 * μ * c + -2 * μ * c) / (2 * μ) := by rw [Real.exp_add]; ring
      _ = 1 / (2 * μ) := by norm_num

private lemma dotProduct_star_re_pos_of_ne_zero {Ω : SpinorVec} (hΩ : Ω ≠ 0) :
    0 < (star Ω ⬝ᵥ Ω).re := by
  rw [← spinorSpace_norm_sq_eq]
  exact sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hΩ (congrArg WithLp.ofLp h))

/-- Fubini factorization of `∫ exp(-2 ∑ m_i (r_i - r₀,i))` over a measurable 3D box
`Set.univ.pi B`. -/
theorem integral_pi_box_exp (m r₀ : Fin 3 → ℝ) (B : Fin 3 → Set ℝ)
    (hB : ∀ i : Fin 3, MeasurableSet (B i)) :
    (∫ r : Fin 3 → ℝ in Set.univ.pi B,
      Real.exp (-2 * ∑ i : Fin 3, m i * (r i - r₀ i))) =
      ∏ i : Fin 3, ∫ x : ℝ in B i, Real.exp (-2 * m i * (x - r₀ i)) := by
  rw [← integral_indicator (MeasurableSet.univ_pi hB)]
  have heq : (fun r : Fin 3 → ℝ ↦
      (Set.univ.pi B).indicator (fun r ↦ Real.exp (-2 * ∑ i : Fin 3, m i * (r i - r₀ i))) r) =
      (fun r : Fin 3 → ℝ ↦ ∏ i : Fin 3,
        (B i).indicator (fun x ↦ Real.exp (-2 * m i * (x - r₀ i))) (r i)) := by
    ext r
    by_cases hr : r ∈ Set.univ.pi B
    · have hri : ∀ i : Fin 3, r i ∈ B i := fun i ↦ hr i (mem_univ i)
      simp only [indicator_of_mem hr, indicator_of_mem (hri _), ← Real.exp_sum]
      congr 1; simp only [Finset.mul_sum]; ring_nf
    · rw [indicator_of_notMem hr]
      simp only [Set.mem_pi, mem_univ, forall_true_left, not_forall] at hr
      rcases hr with ⟨i, hri⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hri _)).symm
  rw [heq, integral_fintype_prod_volume_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ integral_indicator (hB i)

/-- Integrability of the exponential decay weight `exp(-2 m · (r - r₀))` on `spatialOctant ε r₀`
whenever `0 < ε_i m_i` for every coordinate `i`. -/
theorem integrableOn_exp_octant_of_pos {ε m r₀ : Fin 3 → ℝ}
    (hpos : ∀ i : Fin 3, 0 < ε i * m i) :
    IntegrableOn (fun r : Fin 3 → ℝ ↦ Real.exp (-2 * ∑ i : Fin 3, m i * (r i - r₀ i)))
      (spatialOctant ε r₀) := by
  have hmeas_oct : MeasurableSet (spatialOctant ε r₀) := measurableSet_spatialOctant ε r₀
  refine (integrable_indicator_iff hmeas_oct).mp ?_
  have hprod_int : Integrable
      (fun r : Fin 3 → ℝ ↦ ∏ i : Fin 3,
        (octantRay (ε i) (r₀ i)).indicator (fun x ↦ Real.exp (-2 * m i * (x - r₀ i))) (r i))
      volume :=
    Integrable.fintype_prod fun i ↦
      (integrable_indicator_iff (measurableSet_octantRay _ _)).mpr
        (integrableOn_exp_octantRay (hpos i))
  convert hprod_int using 1
  ext r
  by_cases hr : r ∈ spatialOctant ε r₀
  · have hri : ∀ i : Fin 3, r i ∈ octantRay (ε i) (r₀ i) := fun i ↦ hr i
    simp only [indicator_of_mem hr, indicator_of_mem (hri _), ← Real.exp_sum]
    congr 1; simp only [Finset.mul_sum]; ring_nf
  · rw [indicator_of_notMem hr]
    have hnot : ∃ i : Fin 3, r i ∉ octantRay (ε i) (r₀ i) := by
      simpa [mem_spatialOctant_iff, mem_octantRay_iff] using hr
    rcases hnot with ⟨i, hri⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hri _)).symm

private lemma not_integrableOn_exp_octant_of_nonpos {ε m r₀ : Fin 3 → ℝ}
    (hε : ∀ i : Fin 3, ε i ≠ 0) {i : Fin 3} (hle : ε i * m i ≤ 0) :
    ¬ IntegrableOn (fun r : Fin 3 → ℝ ↦ Real.exp (-2 * ∑ j : Fin 3, m j * (r j - r₀ j)))
      (spatialOctant ε r₀) := by
  intro hint
  let I : Fin 3 → Set ℝ := fun j ↦
    if j = i then octantRay (ε i) (r₀ i)
    else if 0 < ε j then Ioo (r₀ j) (r₀ j + 1)
    else Ioo (r₀ j - 1) (r₀ j)
  let S : Set (Fin 3 → ℝ) := Set.univ.pi I
  have hS_sub : S ⊆ spatialOctant ε r₀ := by
    intro r hr j; have hrj := hr j (mem_univ j); dsimp only [I] at hrj
    split_ifs at hrj with hji hεj
    · subst hji; exact hrj
    · simp only [mem_Ioo] at hrj; exact mul_pos hεj (sub_pos.mpr hrj.1)
    · have hεj_neg : ε j < 0 := lt_of_le_of_ne (not_lt.mp hεj) (hε j)
      simp only [mem_Ioo] at hrj; exact mul_pos_of_neg_of_neg hεj_neg (sub_neg.mpr hrj.2)
  have hS_meas : MeasurableSet S := by
    refine MeasurableSet.univ_pi fun j ↦ ?_; dsimp only [I]; split_ifs
    · exact measurableSet_octantRay _ _
    · exact measurableSet_Ioo
    · exact measurableSet_Ioo
  have hS_vol : volume S = ⊤ := by
    rw [volume_pi_pi]
    have hIi : volume (I i) = ⊤ := by simp [I, volume_octantRay_eq_top (hε i)]
    have h_ne_zero : ∀ j : Fin 3, volume (I j) ≠ 0 := by
      intro j; dsimp only [I]; split_ifs
      · rw [volume_octantRay_eq_top (hε i)]; exact ENNReal.top_ne_zero
      · rw [Real.volume_Ioo]; norm_num
      · rw [Real.volume_Ioo]; norm_num
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hIi]
    exact ENNReal.top_mul (Finset.prod_ne_zero_iff.mpr fun j _ ↦ h_ne_zero j)
  let c : ℝ := Real.exp (-2 * ∑ j : Fin 3, |m j|)
  have hc_pos : 0 < c := Real.exp_pos _
  have hbound : ∀ r ∈ S, c ≤ Real.exp (-2 * ∑ j : Fin 3, m j * (r j - r₀ j)) := by
    intro r hr
    refine Real.exp_le_exp.mpr ?_
    have hsum_le : (∑ j : Fin 3, m j * (r j - r₀ j)) ≤ ∑ j : Fin 3, |m j| := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hrj := hr j (mem_univ j); dsimp only [I] at hrj
      split_ifs at hrj with hji hεj
      · subst hji
        have hsign : m j * (r j - r₀ j) ≤ 0 := by
          have hmul : (ε j * m j) * (ε j * (r j - r₀ j)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hle hrj.le
          have hid : ε j ^ 2 * (m j * (r j - r₀ j)) =
              (ε j * m j) * (ε j * (r j - r₀ j)) := by ring
          exact nonpos_of_mul_nonpos_right (hid ▸ hmul) (sq_pos_of_ne_zero (hε j))
        exact hsign.trans (abs_nonneg _)
      · simp only [mem_Ioo] at hrj
        calc m j * (r j - r₀ j) ≤ |m j * (r j - r₀ j)| := le_abs_self _
          _ = |m j| * |r j - r₀ j| := abs_mul _ _
          _ ≤ |m j| * 1 := mul_le_mul_of_nonneg_left
              (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
          _ = |m j| := mul_one _
      · simp only [mem_Ioo] at hrj
        calc m j * (r j - r₀ j) ≤ |m j * (r j - r₀ j)| := le_abs_self _
          _ = |m j| * |r j - r₀ j| := abs_mul _ _
          _ ≤ |m j| * 1 := mul_le_mul_of_nonneg_left
              (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
          _ = |m j| := mul_one _
    linarith
  have hint_const : IntegrableOn (fun _ : Fin 3 → ℝ ↦ c) S :=
    (hint.mono_set hS_sub).mono' aestronglyMeasurable_const
      (ae_restrict_of_forall_mem hS_meas fun r hr ↦ by
        rw [Real.norm_of_nonneg hc_pos.le]; exact hbound r hr)
  rw [integrableOn_const_iff, hS_vol] at hint_const
  rcases hint_const with h0 | hlt
  · exact hc_pos.ne' (eNorm_eq_zero.mp h0)
  · exact lt_irrefl _ hlt

/-- Octant `L²` integrability criterion: for a nonzero spinor `Ω` and nondegenerate signs
`ε_i ≠ 0`, `evanescentWave m r₀ Ω` is square-integrable on `spatialOctant ε r₀` iff
`0 < ε_i m_i` for every axis `i` (`L1119-1122`, `L1286-1289`). -/
theorem integrableOn_evanescentWave_norm_sq_iff {ε m r₀ : Fin 3 → ℝ} {Ω : SpinorVec}
    (hΩ : Ω ≠ 0) (hε : ∀ i : Fin 3, ε i ≠ 0) :
    IntegrableOn (fun r ↦ ‖(WithLp.toLp 2 (evanescentWave m r₀ Ω r) : SpinorSpace)‖ ^ 2)
      (spatialOctant ε r₀) ↔ ∀ i : Fin 3, 0 < ε i * m i := by
  have hC : 0 < (star Ω ⬝ᵥ Ω).re := dotProduct_star_re_pos_of_ne_zero hΩ
  simp_rw [norm_sq_evanescentWave]
  constructor
  · intro hint i
    by_contra hle
    push Not at hle
    have hdiv : IntegrableOn (fun r : Fin 3 → ℝ ↦ Real.exp (-2 * ∑ j : Fin 3, m j * (r j - r₀ j)))
        (spatialOctant ε r₀) := by
      have h1 := hint.div_const (star Ω ⬝ᵥ Ω).re
      have hfn : (fun x : Fin 3 → ℝ ↦ Real.exp (-2 * ∑ i : Fin 3, m i * (x i - r₀ i)) *
          (star Ω ⬝ᵥ Ω).re / (star Ω ⬝ᵥ Ω).re) =
          (fun r : Fin 3 → ℝ ↦ Real.exp (-2 * ∑ j : Fin 3, m j * (r j - r₀ j))) :=
        funext fun r ↦ mul_div_cancel_right₀ _ hC.ne'
      rwa [hfn] at h1
    exact not_integrableOn_exp_octant_of_nonpos hε hle hdiv
  · intro hpos
    exact (integrableOn_exp_octant_of_pos hpos).mul_const (star Ω ⬝ᵥ Ω).re

/-- Exact `L²` integral of `evanescentWave m r₀ Ω` over the matching spatial octant
`spatialOctant (fun i ↦ Real.sign (m i)) r₀` (`L1122-1124`). -/
theorem integral_evanescentWave_norm_sq {m r₀ : Fin 3 → ℝ} (hm : ∀ i : Fin 3, m i ≠ 0)
    (Ω : SpinorVec) :
    (∫ r in spatialOctant (fun i ↦ Real.sign (m i)) r₀,
      ‖(WithLp.toLp 2 (evanescentWave m r₀ Ω r) : SpinorSpace)‖ ^ 2) =
      (star Ω ⬝ᵥ Ω).re / (8 * |m 0 * m 1 * m 2|) := by
  simp_rw [norm_sq_evanescentWave]
  rw [spatialOctant_eq_pi_octantRay, integral_mul_const,
    integral_pi_box_exp m r₀ _ (fun i ↦ measurableSet_octantRay _ _)]
  have h1d : ∀ i : Fin 3,
      (∫ x : ℝ in octantRay (Real.sign (m i)) (r₀ i), Real.exp (-2 * m i * (x - r₀ i))) =
      1 / (2 * |m i|) := by
    intro i
    refine integral_exp_octantRay ?_
    rcases lt_trichotomy (m i) 0 with h | h | h
    · rw [Real.sign_of_neg h]; nlinarith
    · exact absurd h (hm i)
    · rw [Real.sign_of_pos h]; nlinarith
  simp_rw [h1d]
  rw [Fin.prod_univ_three, abs_mul, abs_mul]
  field_simp
  ring

/-- `L²`-normalized evanescent corner zero mode `√(8 |m_x m_y m_z|) exp(-m · (r - r₀)) Ω`
(`eqs. (wf), (1112)`). -/
noncomputable def normalizedCornerState (m r₀ : Fin 3 → ℝ) (Ω : SpinorVec) (r : Fin 3 → ℝ) :
    SpinorVec :=
  (Real.sqrt (8 * |m 0 * m 1 * m 2|) : ℂ) • evanescentWave m r₀ Ω r

/-- Definitional unfolding of `normalizedCornerState`. -/
theorem normalizedCornerState_def (m r₀ : Fin 3 → ℝ) (Ω : SpinorVec) (r : Fin 3 → ℝ) :
    normalizedCornerState m r₀ Ω r =
      (Real.sqrt (8 * |m 0 * m 1 * m 2|) : ℂ) • evanescentWave m r₀ Ω r := by rfl

/-- Pointwise `ℓ²` norm squared of `normalizedCornerState`. -/
theorem norm_sq_normalizedCornerState (m r₀ : Fin 3 → ℝ) (Ω : SpinorVec) (r : Fin 3 → ℝ) :
    ‖(WithLp.toLp 2 (normalizedCornerState m r₀ Ω r) : SpinorSpace)‖ ^ 2 =
      (8 * |m 0 * m 1 * m 2|) *
        ‖(WithLp.toLp 2 (evanescentWave m r₀ Ω r) : SpinorSpace)‖ ^ 2 := by
  rw [normalizedCornerState_def, spinorSpace_norm_sq_eq, spinorSpace_norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.star_def,
    map_mul, Complex.conj_ofReal, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hsq : Real.sqrt (8 * |m 0 * m 1 * m 2|) * Real.sqrt (8 * |m 0 * m 1 * m 2|) =
      8 * |m 0 * m 1 * m 2| := Real.mul_self_sqrt (by positivity)
  have hre : ((Real.sqrt (8 * |m 0 * m 1 * m 2|) : ℂ) *
      (Real.sqrt (8 * |m 0 * m 1 * m 2|) : ℂ) *
      (starRingEnd ℂ (evanescentWave m r₀ Ω r α) * evanescentWave m r₀ Ω r α)).re =
      (8 * |m 0 * m 1 * m 2|) *
        (starRingEnd ℂ (evanescentWave m r₀ Ω r α) * evanescentWave m r₀ Ω r α).re := by
    rw [← Complex.ofReal_mul, hsq, Complex.re_ofReal_mul]
  calc ((Real.sqrt (8 * |m 0 * m 1 * m 2|) : ℂ) * starRingEnd ℂ (evanescentWave m r₀ Ω r α) *
          ((Real.sqrt (8 * |m 0 * m 1 * m 2|) : ℂ) * evanescentWave m r₀ Ω r α)).re
      = ((Real.sqrt (8 * |m 0 * m 1 * m 2|) : ℂ) *
          (Real.sqrt (8 * |m 0 * m 1 * m 2|) : ℂ) *
          (starRingEnd ℂ (evanescentWave m r₀ Ω r α) * evanescentWave m r₀ Ω r α)).re := by
        ring_nf
    _ = _ := hre

/-- Every `normalizedCornerState m r₀ Ω` has unit `L²` norm `1` on the matching octant
whenever `star Ω ⬝ᵥ Ω = 1` and `m 0 * m 1 * m 2 ≠ 0` (`L1103`, `L1123`). -/
theorem integral_normalizedCornerState_norm_sq {m r₀ : Fin 3 → ℝ}
    (hm : m 0 * m 1 * m 2 ≠ 0) {Ω : SpinorVec} (hΩ : star Ω ⬝ᵥ Ω = 1) :
    (∫ r in spatialOctant (fun i ↦ Real.sign (m i)) r₀,
      ‖(WithLp.toLp 2 (normalizedCornerState m r₀ Ω r) : SpinorSpace)‖ ^ 2) = 1 := by
  have hm_i : ∀ i : Fin 3, m i ≠ 0 := fun i hi ↦ by
    fin_cases i
    · change m 0 = 0 at hi; exact hm (by simp [hi])
    · change m 1 = 0 at hi; exact hm (by simp [hi])
    · change m 2 = 0 at hi; exact hm (by simp [hi])
  simp_rw [norm_sq_normalizedCornerState]
  rw [integral_const_mul, integral_evanescentWave_norm_sq hm_i Ω, hΩ, Complex.one_re]
  have habs : 8 * |m 0 * m 1 * m 2| ≠ 0 := by positivity
  field_simp

/-- Any `normalizedCornerState m r₀ Ω` polarized by a simultaneous `C_i`-eigenstate `Ω` with
decay vector `m_i = θ_i g_i` is an exact zero mode of `realSpaceDiracOp g` (`eqs. (1112), (rl)`). -/
theorem realSpaceDiracOp_normalizedCornerState_eq_zero (g θ r₀ : Fin 3 → ℝ) (Ω : SpinorVec)
    {m : Fin 3 → ℝ} (hm : m = fun i ↦ θ i * g i)
    (hΩ : ∀ i : Fin 3, chiralOp i *ᵥ Ω = (θ i : ℂ) • Ω) (r : Fin 3 → ℝ) :
    realSpaceDiracOp g (normalizedCornerState m r₀ Ω) r = 0 := by
  have h0 := realSpaceDiracOp_evanescentWave_eq_zero g θ r₀ Ω hm hΩ r
  have hfn : normalizedCornerState m r₀ Ω =
      fun r' ↦ (Real.sqrt (8 * |m 0 * m 1 * m 2|) : ℂ) • evanescentWave m r₀ Ω r' :=
    funext fun r' ↦ normalizedCornerState_def m r₀ Ω r'
  rw [hfn, realSpaceDiracOp_const_smul _ _ _ (fun i r' ↦
    (hasDerivAt_evanescentWave_coord m r₀ Ω r' i).differentiableAt), h0, smul_zero]

/-- Eigenvalue inheritance of `normalizedCornerState` under `Γ₇`. -/
theorem gamma7_mulVec_normalizedCornerState (m r₀ : Fin 3 → ℝ) {Ω : SpinorVec} {c : ℂ}
    (hΩ : gamma7 *ᵥ Ω = c • Ω) (r : Fin 3 → ℝ) :
    gamma7 *ᵥ normalizedCornerState m r₀ Ω r = c • normalizedCornerState m r₀ Ω r := by
  rw [normalizedCornerState_def, evanescentWave_def, mulVec_smul, mulVec_smul, hΩ,
    smul_comm _ c, smul_comm _ c]

/-- Fractional chiral charge vector `θ(q) = (-q_σ, q_τ q_σ, q_ϱ)` for `chargeEigenSpinor q`
(`eq. (3q)`). -/
def chiralEigenvalue (q : Fin 3 → Bool) : Fin 3 → ℝ :=
  ![-boolSignReal (q 2), boolSignReal (q 1) * boolSignReal (q 2), boolSignReal (q 0)]

/-- Normalized evanescent corner zero mode associated with the basis chiral eigenstate
`chargeEigenSpinor q` (`eqs. (1112), (rl)`). -/
noncomputable def cornerWaveOfCharge (q : Fin 3 → Bool) (g r₀ : Fin 3 → ℝ)
    (r : Fin 3 → ℝ) : SpinorVec :=
  normalizedCornerState (fun i ↦ chiralEigenvalue q i * g i) r₀ (chargeEigenSpinor q) r

/-- Definitional unfolding of `cornerWaveOfCharge`. -/
theorem cornerWaveOfCharge_def (q : Fin 3 → Bool) (g r₀ r : Fin 3 → ℝ) :
    cornerWaveOfCharge q g r₀ r =
      normalizedCornerState (fun i ↦ chiralEigenvalue q i * g i) r₀ (chargeEigenSpinor q) r := by
  rfl

/-- `cornerWaveOfCharge q g r₀` is an exact zero mode of `realSpaceDiracOp g` (`eq. (rl)`). -/
theorem realSpaceDiracOp_cornerWaveOfCharge_eq_zero (q : Fin 3 → Bool) (g r₀ r : Fin 3 → ℝ) :
    realSpaceDiracOp g (cornerWaveOfCharge q g r₀) r = 0 := by
  have hfn : cornerWaveOfCharge q g r₀ =
      normalizedCornerState (fun i ↦ chiralEigenvalue q i * g i) r₀ (chargeEigenSpinor q) :=
    funext fun r' ↦ cornerWaveOfCharge_def q g r₀ r'
  rw [hfn]
  refine realSpaceDiracOp_normalizedCornerState_eq_zero g (chiralEigenvalue q) r₀
    (chargeEigenSpinor q) rfl (fun i ↦ ?_) r
  rw [chiralOp_mulVec_chargeEigenSpinor]
  fin_cases i <;> simp [chiralEigenvalue, boolSignReal_coe]

/-- Chirality eigenvalue of `cornerWaveOfCharge q g r₀` under `Γ₇` (`eqs. (7), (ch)`). -/
theorem gamma7_mulVec_cornerWaveOfCharge (q : Fin 3 → Bool) (g r₀ r : Fin 3 → ℝ) :
    gamma7 *ᵥ cornerWaveOfCharge q g r₀ r =
      (-(boolSign (q 0) * boolSign (q 1))) • cornerWaveOfCharge q g r₀ r := by
  rw [cornerWaveOfCharge_def]
  exact gamma7_mulVec_normalizedCornerState _ r₀ (gamma7_mulVec_chargeEigenSpinor q) r

/-- Matrix-exponential representation of the normalized corner zero mode
`√(8 |m_x m_y m_z|) exp(-g_x (x - x₀) C_x) exp(-g_y (y - y₀) C_y) exp(-g_z (z - z₀) C_z) Ω`
(`eq. (om)`, `1Manuscript.tex:1089-1091`). -/
noncomputable def matrixExpCornerWave (g r₀ : Fin 3 → ℝ) (m : Fin 3 → ℝ) (Ω : SpinorVec)
    (r : Fin 3 → ℝ) : SpinorVec :=
  (Real.sqrt (8 * |m 0 * m 1 * m 2|) : ℂ) •
    ((NormedSpace.exp ((-(g 0 * (r 0 - r₀ 0)) : ℂ) • chiralOp 0) *
      NormedSpace.exp ((-(g 1 * (r 1 - r₀ 1)) : ℂ) • chiralOp 1) *
      NormedSpace.exp ((-(g 2 * (r 2 - r₀ 2)) : ℂ) • chiralOp 2)) *ᵥ Ω)

private lemma exp_smul_chiralOp_mulVec {i : Fin 3} {c : ℂ} {θ : ℝ} {Ω : SpinorVec}
    (hΩ : chiralOp i *ᵥ Ω = (θ : ℂ) • Ω) :
    NormedSpace.exp (c • chiralOp i) *ᵥ Ω = Complex.exp (c * (θ : ℂ)) • Ω := by
  have hpow : ∀ n : ℕ, (c • chiralOp i) ^ n *ᵥ Ω = (c * (θ : ℂ)) ^ n • Ω := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, smul_mulVec, hΩ, smul_smul,
        smul_smul, pow_succ']
      congr 1; ring
  have hcont : Continuous (fun A : Matrix SpinorIdx SpinorIdx ℂ ↦ A *ᵥ Ω) := by
    refine continuous_pi fun α ↦ ?_
    change Continuous (fun A : Matrix SpinorIdx SpinorIdx ℂ ↦ ∑ β : SpinorIdx, A α β * Ω β)
    refine continuous_finsetSum Finset.univ fun β _ ↦ ?_
    exact (continuous_id.matrix_elem α β).mul continuous_const
  have hsum : Summable (fun n : ℕ ↦ ((Nat.factorial n : ℂ)⁻¹) • (c • chiralOp i) ^ n) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.expSeries_summable' (𝕂 := ℂ) (c • chiralOp i)
  have hexp_mat : NormedSpace.exp (c • chiralOp i) =
      ∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹) • (c • chiralOp i) ^ n := by
    open scoped Matrix.Norms.Operator in
    exact congrFun (NormedSpace.exp_eq_tsum ℂ) (c • chiralOp i)
  rw [hexp_mat]
  have h1 : (∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹) • (c • chiralOp i) ^ n) *ᵥ Ω =
      ∑' n : ℕ, (((Nat.factorial n : ℂ)⁻¹) • (c • chiralOp i) ^ n) *ᵥ Ω := by
    let L : Matrix SpinorIdx SpinorIdx ℂ →L[ℂ] SpinorVec :=
      ⟨⟨⟨fun A ↦ A *ᵥ Ω, fun A B ↦ add_mulVec A B Ω⟩, fun s A ↦ smul_mulVec s A Ω⟩, hcont⟩
    exact L.map_tsum hsum
  have h2 : (fun n : ℕ ↦ (((Nat.factorial n : ℂ)⁻¹) • (c • chiralOp i) ^ n) *ᵥ Ω) =
      fun n : ℕ ↦ ((Nat.factorial n : ℂ)⁻¹ * (c * (θ : ℂ)) ^ n) • Ω := by
    ext n α
    simp [smul_mulVec, hpow n, mul_assoc]
  rw [h1, h2]
  have hsumc : Summable (fun n : ℕ ↦ (Nat.factorial n : ℂ)⁻¹ * (c * (θ : ℂ)) ^ n) := by
    simpa [div_eq_inv_mul] using NormedSpace.expSeries_div_summable (c * (θ : ℂ))
  have h3 : (∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹ * (c * (θ : ℂ)) ^ n) • Ω) =
      (∑' n : ℕ, (Nat.factorial n : ℂ)⁻¹ * (c * (θ : ℂ)) ^ n) • Ω := by
    let L : ℂ →L[ℂ] SpinorVec :=
      ⟨⟨⟨fun z ↦ z • Ω, fun a b ↦ add_smul a b Ω⟩, fun s a ↦ by simp [smul_smul]⟩,
        continuous_id.smul continuous_const⟩
    exact (L.map_tsum hsumc).symm
  rw [h3]
  congr 1
  rw [Complex.exp_eq_exp_ℂ, congrFun (NormedSpace.exp_eq_tsum ℂ) (c * (θ : ℂ))]
  simp [smul_eq_mul]

/-- The matrix-exponential corner wave `matrixExpCornerWave` (`eq. (om)`) equals the scalar
evanescent normalized corner state `normalizedCornerState` on every simultaneous `C_i`-eigenstate
`Ω` with eigenvalues `θ_i ∈ {±1}` and decay vector `m_i = θ_i g_i`. -/
theorem matrixExpCornerWave_eq_normalizedCornerState (g θ r₀ : Fin 3 → ℝ)
    {m : Fin 3 → ℝ} (hm : m = fun i ↦ θ i * g i)
    {Ω : SpinorVec} (hΩ : ∀ i : Fin 3, chiralOp i *ᵥ Ω = (θ i : ℂ) • Ω) (r : Fin 3 → ℝ) :
    matrixExpCornerWave g r₀ m Ω r = normalizedCornerState m r₀ Ω r := by
  rw [matrixExpCornerWave, normalizedCornerState_def, evanescentWave_def]
  congr 1
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  have h2 := exp_smul_chiralOp_mulVec (hΩ 2) (c := (-(g 2 * (r 2 - r₀ 2)) : ℂ))
  have h1 := exp_smul_chiralOp_mulVec (hΩ 1) (c := (-(g 1 * (r 1 - r₀ 1)) : ℂ))
  have h0 := exp_smul_chiralOp_mulVec (hΩ 0) (c := (-(g 0 * (r 0 - r₀ 0)) : ℂ))
  simp only [h2, mulVec_smul, h1, h0, smul_smul]
  congr 1
  rw [← Complex.exp_add, ← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  rw [hm]
  simp only [Fin.sum_univ_three]
  push_cast
  ring

/-- Global `L²(ℝ³)` normalization: integrating the squared norm of `normalizedCornerState`
supported by indicator on the matching spatial octant over all of `ℝ³` yields `1`
(`1Manuscript.tex:1103`). -/
theorem integral_univ_indicator_normalizedCornerState_norm_sq {m r₀ : Fin 3 → ℝ}
    (hm : m 0 * m 1 * m 2 ≠ 0) {Ω : SpinorVec} (hΩ : star Ω ⬝ᵥ Ω = 1) :
    (∫ r : Fin 3 → ℝ,
      ‖(WithLp.toLp 2 ((spatialOctant (fun i ↦ Real.sign (m i)) r₀).indicator
        (normalizedCornerState m r₀ Ω) r) : SpinorSpace)‖ ^ 2) = 1 := by
  have heq : (fun r : Fin 3 → ℝ ↦
      ‖(WithLp.toLp 2 ((spatialOctant (fun i ↦ Real.sign (m i)) r₀).indicator
        (normalizedCornerState m r₀ Ω) r) : SpinorSpace)‖ ^ 2) =
      (spatialOctant (fun i ↦ Real.sign (m i)) r₀).indicator
        (fun r ↦ ‖(WithLp.toLp 2 (normalizedCornerState m r₀ Ω r) : SpinorSpace)‖ ^ 2) := by
    ext r
    by_cases hr : r ∈ spatialOctant (fun i ↦ Real.sign (m i)) r₀ <;>
      simp [indicator_of_mem, indicator_of_notMem, hr]
  rw [heq, integral_indicator (measurableSet_spatialOctant _ _)]
  exact integral_normalizedCornerState_norm_sq hm hΩ

end RealSpaceCornerZeroModes

end Papers.arxiv_2211_02362
