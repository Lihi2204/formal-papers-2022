module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey McGregor, Andy T. S. Wan,
   "Improving sampling efficacy on high dimensional distributions with thin high density regions
   using Conservative Hamiltonian Monte Carlo", arXiv:2206.06901v2,
   https://arxiv.org/abs/2206.06901, DOI: https://doi.org/10.1093/pnasnexus/pgag178. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.Leapfrog.Basic
public import PaperLib.Probability.MonteCarlo.Leapfrog.Hamiltonian
public import Papers.arxiv_2206_06901.ImplicitJacobian
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Contracting
import Papers.arxiv_2206_06901.DMMScheme
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Average Vector Field (AVF) Discrete Gradient Scheme for Conservative HMC

Formalization of the Average Vector Field (AVF) discrete gradient integrator (`CHMC-main.tex`,
Section 1, and `SI.pdf`, Sections E.2, F Lemma 3, G Lemma 5, H Corollary 1, and I Lemma 6) on
Euclidean phase space `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`:

1. **AVF discrete gradient force (`SI.pdf`, Section E.2, Eq. (21))**:
   `avfForce U Q q = ∫ s in 0..1, gradient U (q + s • (Q - q))`, coordinatewise partial-derivative
   equivalence `avfForce_apply`, unconditional swap symmetry `avfForce_swap`, and exact
   line-integral telescoping identity `inner_sub_avfForce` (`⟪Q - q, avfForce U Q q⟫ = U Q - U q`).
2. **Implicit AVF step relation, energy preservation, and $R$-reversibility (`SI.pdf`, Lemmas 3
   and 5)**:
   `IsAVFStep`, coordinatewise characterization `isAVFStep_iff_forall_coord`, exact Hamiltonian
   conservation `separableHamiltonian_eq_of_isAVFStep`, momentum-flip reversibility
   `isAVFStep_momentumFlip_iff`, canonical map `avfMap`, and multi-step $R$-reversibility
   `momentumFlip_comp_iterate_avfMap_comp_momentumFlip_comp_iterate`.
3. **Fixed-point solvability, Jacobian determinant, and harmonic-oscillator witness**:
   `avfFixedPointStep`, `contractingWith_avfFixedPointStep`,
   `existsUnique_isAVFStep_of_lipschitzWith`, `det_fderiv_avfMap`, `contDiff_avfMap`, and
   `existsUnique_isAVFStep_one_halfSqPotential` (the global `C^∞` harmonic-oscillator witness).

## Source correspondence

* `CHMC-main.tex` (Section 1, line 99 & line 129) and `SI.pdf`:
  * Section E.2, Eq. (21): `avfForce`, `avfForce_apply`, `IsAVFStep`, `isAVFStep_iff_forall_coord`.
  * Section F, Lemma 3: `inner_sub_avfForce`, `separableHamiltonian_eq_of_isAVFStep`,
    `separableHamiltonian_avfMap`, `separableHamiltonian_iterate_avfMap`.
  * Section G, Lemma 5: `avfForce_swap`, `isAVFStep_momentumFlip_iff`,
    `momentumFlip_comp_avfMap_comp_momentumFlip_comp_avfMap`.
  * Section H, Corollary 1: `momentumFlip_comp_iterate_avfMap_comp_momentumFlip_comp_iterate`.
  * Section I, Lemma 6: `det_mul_det_fderiv_avfMap`, `det_fderiv_avfMap`, `contDiff_avfMap`.
-/

public section

open Filter InnerProductSpace MeasureTheory NNReal ProbabilityTheory Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2206_06901

local notation:max "PhaseSpace[" d "]" => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

/-! ### 1. Average Vector Field Discrete Gradient Force -/

section AVFForce

/-- Average Vector Field (AVF) discrete gradient force
$\boldsymbol{F}_{\mathrm{AVF}}(\boldsymbol{Q}, \boldsymbol{q}) =
\int_0^1 \nabla U(\boldsymbol{q} + s(\boldsymbol{Q} - \boldsymbol{q}))\,\mathrm{d}s$
(`SI.pdf`, Section E.2, Eq. (21)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def avfForce {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q q : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ s in (0 : ℝ)..1, gradient U (q + s • (Q - q))

/-- Definitional unfolding of `avfForce`. -/
theorem avfForce_def {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q q : EuclideanSpace ℝ (Fin d)) :
    avfForce U Q q = ∫ s in (0 : ℝ)..1, gradient U (q + s • (Q - q)) := rfl

private lemma continuous_gradient_of_contDiff {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ContDiff ℝ 1 U) : Continuous (gradient U) := by
  have hf : Continuous (fderiv ℝ U) := hU.continuous_fderiv one_ne_zero
  change Continuous (fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    (fderiv ℝ U x))
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp hf

private lemma intervalIntegrable_gradient_segment {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ContDiff ℝ 1 U) (Q q : EuclideanSpace ℝ (Fin d)) :
    IntervalIntegrable (fun s : ℝ ↦ gradient U (q + s • (Q - q))) volume 0 1 := by
  have hseg : Continuous (fun s : ℝ ↦ q + s • (Q - q)) := by fun_prop
  exact ((continuous_gradient_of_contDiff hU).comp hseg).intervalIntegrable 0 1

/-- Coordinatewise partial-derivative formula for `avfForce` when $U \in C^1$ (`SI.pdf`, Eq. (21)):
$F_{\mathrm{AVF}, i}(\boldsymbol{Q}, \boldsymbol{q}) =
\int_0^1 \frac{\partial U}{\partial q_i}(\boldsymbol{q} + s(\boldsymbol{Q} - \boldsymbol{q}))\,
\mathrm{d}s$. -/
theorem avfForce_apply {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 1 U)
    (Q q : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    avfForce U Q q i =
      ∫ s in (0 : ℝ)..1,
        deriv (fun t ↦ U (WithLp.toLp 2 (Function.update (q + s • (Q - q)).ofLp i t)))
          ((q + s • (Q - q)) i) := by
  let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i
  have hcomm := proj.intervalIntegral_comp_comm (intervalIntegrable_gradient_segment hU Q q)
  change proj (avfForce U Q q) = _
  rw [avfForce_def, ← hcomm]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hdiff : DifferentiableAt ℝ U (q + s • (Q - q)) :=
    (hU.differentiable one_ne_zero) (q + s • (Q - q))
  have hupd : HasDerivAt
      (fun t ↦ WithLp.toLp 2 (Function.update (q + s • (Q - q)).ofLp i t))
      (EuclideanSpace.single i (1 : ℝ)) ((q + s • (Q - q)) i) := by
    have hfun : (fun t ↦ WithLp.toLp 2 (Function.update (q + s • (Q - q)).ofLp i t)) =
        fun t ↦ (q + s • (Q - q)) + (t - (q + s • (Q - q)) i) • EuclideanSpace.single i 1 := by
      ext t j
      rcases eq_or_ne j i with rfl | hne
      · simp
      · simp [hne]
    rw [hfun]
    have hd := ((hasDerivAt_id ((q + s • (Q - q)) i)).sub_const ((q + s • (Q - q)) i)).smul_const
      (EuclideanSpace.single i (1 : ℝ))
    simpa using hd.const_add (q + s • (Q - q))
  have hpt : WithLp.toLp 2 (Function.update (q + s • (Q - q)).ofLp i ((q + s • (Q - q)) i)) =
      q + s • (Q - q) := by
    ext j; by_cases h : j = i <;> simp [h]
  have hdiff' : DifferentiableAt ℝ U
      (WithLp.toLp 2 (Function.update (q + s • (Q - q)).ofLp i ((q + s • (Q - q)) i))) := by
    rw [hpt]; exact hdiff
  have hcomp := (hdiff'.hasFDerivAt).comp_hasDerivAt ((q + s • (Q - q)) i) hupd
  rw [show (fun t ↦ U (WithLp.toLp 2 (Function.update (q + s • (Q - q)).ofLp i t))) =
      U ∘ fun t ↦ WithLp.toLp 2 (Function.update (q + s • (Q - q)).ofLp i t) from rfl,
    hcomp.deriv, hpt]
  change (gradient U (q + s • (Q - q))) i =
    (fderiv ℝ U (q + s • (Q - q))) (EuclideanSpace.single i 1)
  have heq : ⟪gradient U (q + s • (Q - q)), EuclideanSpace.single i (1 : ℝ)⟫ =
      (gradient U (q + s • (Q - q))) i := by
    rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  rw [← heq, gradient, InnerProductSpace.toDual_symm_apply]

/-- Unconditional endpoint-swap symmetry
$\boldsymbol{F}_{\mathrm{AVF}}(\boldsymbol{q}, \boldsymbol{Q})
= \boldsymbol{F}_{\mathrm{AVF}}(\boldsymbol{Q}, \boldsymbol{q})$ via the substitution
$u = 1 - s$ (`SI.pdf`, Lemma 5). -/
theorem avfForce_swap {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q q : EuclideanSpace ℝ (Fin d)) :
    avfForce U q Q = avfForce U Q q := by
  rw [avfForce_def, avfForce_def]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun s : ℝ ↦ gradient U (q + s • (Q - q))) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hpt : Q + s • (q - Q) = q + (1 - s) • (Q - q) := by
    ext i; simp; ring
  rw [hpt]

/-- Diagonal evaluation $\boldsymbol{F}_{\mathrm{AVF}}(\boldsymbol{q}, \boldsymbol{q}) =
\nabla U(\boldsymbol{q})$. -/
@[simp, grind =]
theorem avfForce_self {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) :
    avfForce U q q = gradient U q := by
  simp [avfForce_def]

/-- Exact line-integral telescoping identity
$\langle \boldsymbol{Q} - \boldsymbol{q}, \boldsymbol{F}_{\mathrm{AVF}}(\boldsymbol{Q},
\boldsymbol{q}) \rangle = U(\boldsymbol{Q}) - U(\boldsymbol{q})$ for any $C^1$ potential $U$
(`SI.pdf`, Section F, Lemma 3). -/
theorem inner_sub_avfForce {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 1 U)
    (Q q : EuclideanSpace ℝ (Fin d)) :
    ⟪Q - q, avfForce U Q q⟫ = U Q - U q := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ (Q - q)
  have hcomm := L.intervalIntegral_comp_comm (intervalIntegrable_gradient_segment hU Q q)
  have hL : ⟪Q - q, avfForce U Q q⟫ = L (avfForce U Q q) := rfl
  rw [hL, avfForce_def, ← hcomm]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ U (q + t • (Q - q)))
        (L (gradient U (q + s • (Q - q)))) s := by
    intro s _
    have hdiff : DifferentiableAt ℝ U (q + s • (Q - q)) :=
      (hU.differentiable one_ne_zero) (q + s • (Q - q))
    have hseg : HasDerivAt (fun t : ℝ ↦ q + t • (Q - q)) (Q - q) s := by
      simpa using ((hasDerivAt_id s).smul_const (Q - q)).const_add q
    have hcomp := (hdiff.hasFDerivAt).comp_hasDerivAt s hseg
    have hval : L (gradient U (q + s • (Q - q))) = (fderiv ℝ U (q + s • (Q - q))) (Q - q) := by
      change ⟪Q - q, gradient U (q + s • (Q - q))⟫ = _
      rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
    rw [hval]
    exact hcomp
  have hint : IntervalIntegrable (fun s : ℝ ↦ L (gradient U (q + s • (Q - q)))) volume 0 1 := by
    have hc : Continuous (fun s : ℝ ↦ L (gradient U (q + s • (Q - q)))) :=
      L.continuous.comp ((continuous_gradient_of_contDiff hU).comp (by fun_prop))
    exact hc.intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa using hftc

end AVFForce

/-! ### 2. Implicit AVF Step, Energy Conservation, and $R$-Reversibility -/

section AVFScheme

/-- Implicit one-step Average Vector Field (AVF) relation between
$z = (\boldsymbol{q}, \boldsymbol{p})$ and $Z = (\boldsymbol{Q}, \boldsymbol{P})$ with step size
$\tau \in \mathbb{R}$ (`SI.pdf`, Eq. (21)):
$\boldsymbol{Q} = \boldsymbol{q} + \frac{\tau}{2} M^{-1}(\boldsymbol{P} + \boldsymbol{p})$ and
$\boldsymbol{P} = \boldsymbol{p} - \tau \boldsymbol{F}_{\mathrm{AVF}}(\boldsymbol{Q},
\boldsymbol{q})$. -/
@[expose, nolint defsWithUnderscore]
def IsAVFStep {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) (z Z : PhaseSpace[d]) : Prop :=
  Z.1 = z.1 + (τ / 2) • M⁻¹.toEuclideanLin (Z.2 + z.2) ∧
    Z.2 = z.2 - τ • avfForce U Z.1 z.1

/-- Definitional unfolding of `IsAVFStep`. -/
theorem isAVFStep_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (z Z : PhaseSpace[d]) :
    IsAVFStep M U τ z Z =
      (Z.1 = z.1 + (τ / 2) • M⁻¹.toEuclideanLin (Z.2 + z.2) ∧
        Z.2 = z.2 - τ • avfForce U Z.1 z.1) := rfl

@[simp, grind =]
theorem isAVFStep_zero_iff {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (z Z : PhaseSpace[d]) :
    IsAVFStep M U 0 z Z ↔ Z = z := by
  constructor
  · rintro ⟨h1, h2⟩
    simp only [zero_div, zero_smul, add_zero, sub_zero] at h1 h2
    exact Prod.ext h1 h2
  · rintro rfl
    simp [IsAVFStep]

private lemma inner_toEuclideanLin_inv_symm_avf {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪M⁻¹.toEuclideanLin x, y⟫ = ⟪x, M⁻¹.toEuclideanLin y⟫ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.inv) x y

/-- Coordinatewise characterization of `IsAVFStep` matching `SI.pdf` Eq. (21) for symmetric $M$ and
$U \in C^1$. -/
theorem isAVFStep_iff_forall_coord {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 1 U) {τ : ℝ} {z Z : PhaseSpace[d]} :
    IsAVFStep M U τ z Z ↔
      ∀ i : Fin d,
        Z.1 i = z.1 i + (τ / 2) * ⟪Z.2 + z.2, M⁻¹.toEuclideanLin (EuclideanSpace.single i 1)⟫ ∧
          Z.2 i = z.2 i - τ * ∫ s in (0 : ℝ)..1,
            deriv (fun t ↦ U (WithLp.toLp 2 (Function.update (z.1 + s • (Z.1 - z.1)).ofLp i t)))
              ((z.1 + s • (Z.1 - z.1)) i) := by
  rw [isAVFStep_def, PiLp.ext_iff, PiLp.ext_iff, ← forall_and]
  refine forall_congr' fun i ↦ and_congr ?_ ?_
  · have hcoord : M⁻¹.toEuclideanLin (Z.2 + z.2) i =
        ⟪Z.2 + z.2, M⁻¹.toEuclideanLin (EuclideanSpace.single i 1)⟫ := by
      rw [← inner_toEuclideanLin_inv_symm_avf hM, EuclideanSpace.inner_single_right,
        conj_trivial, one_mul]
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hcoord]
  · rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, avfForce_apply hU]

/-- Exact energy preservation of the AVF discrete gradient scheme (`SI.pdf`, Section F, Lemma 3):
for symmetric $M$ and $U \in C^1$, any solution $Z$ of `IsAVFStep M U τ z Z` satisfies
$H_{M, U}(Z) = H_{M, U}(z)$. -/
theorem separableHamiltonian_eq_of_isAVFStep {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 1 U) {τ : ℝ}
    {z Z : PhaseSpace[d]} (h : IsAVFStep M U τ z Z) :
    separableHamiltonian M U Z = separableHamiltonian M U z := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · rw [isAVFStep_zero_iff] at h
    rw [h]
  · obtain ⟨hQ, hP⟩ := h
    have hQsub : Z.1 - z.1 = (τ / 2) • M⁻¹.toEuclideanLin (Z.2 + z.2) := by
      rw [hQ, add_sub_cancel_left]
    have hPsub : Z.2 - z.2 = -(τ • avfForce U Z.1 z.1) := by
      rw [hP, sub_sub_cancel_left]
    have hKdiff : hmcKineticEnergy M Z.2 - hmcKineticEnergy M z.2 =
        (1 / 2 : ℝ) * ⟪Z.2 - z.2, M⁻¹.toEuclideanLin (Z.2 + z.2)⟫ := by
      simp only [hmcKineticEnergy_def]
      have hsym : ⟪z.2, M⁻¹.toEuclideanLin Z.2⟫ = ⟪Z.2, M⁻¹.toEuclideanLin z.2⟫ := by
        rw [← inner_toEuclideanLin_inv_symm_avf hM, real_inner_comm]
      rw [inner_sub_left, map_add, inner_add_right, inner_add_right, hsym]
      ring
    have hKV : (1 / 2 : ℝ) * ⟪Z.2 - z.2, M⁻¹.toEuclideanLin (Z.2 + z.2)⟫ = -(U Z.1 - U z.1) := by
      rw [hPsub, inner_neg_left, inner_smul_left, conj_trivial]
      have hlin : M⁻¹.toEuclideanLin (Z.2 + z.2) = (2 / τ) • (Z.1 - z.1) := by
        rw [hQsub, smul_smul]
        have hmul : (2 / τ) * (τ / 2) = 1 := by field_simp [hτ]
        rw [hmul, one_smul]
      rw [hlin, inner_smul_right, real_inner_comm, inner_sub_avfForce hU Z.1 z.1]
      have hmul2 : (1 / 2 : ℝ) * -(τ * ((2 / τ) * (U Z.1 - U z.1))) = -(U Z.1 - U z.1) := by
        field_simp [hτ]
      exact hmul2
    rw [separableHamiltonian_def, separableHamiltonian_def]
    linarith

/-- Momentum-flip $R$-reversibility of the implicit AVF relation (`SI.pdf`, Section G, Lemma 5):
`IsAVFStep M U τ (momentumFlip Z) (momentumFlip z) ↔ IsAVFStep M U τ z Z`. -/
@[simp, grind =]
theorem isAVFStep_momentumFlip_iff {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) (z Z : PhaseSpace[d]) :
    IsAVFStep M U τ (momentumFlip Z) (momentumFlip z) ↔ IsAVFStep M U τ z Z := by
  simp only [IsAVFStep, momentumFlip_fst, momentumFlip_snd, avfForce_swap]
  have hlin : M⁻¹.toEuclideanLin (-z.2 + -Z.2) = -(M⁻¹.toEuclideanLin (Z.2 + z.2)) := by
    have hadd : (-z.2 + -Z.2) = -(Z.2 + z.2) := by abel
    rw [hadd, map_neg]
  rw [hlin, smul_neg]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · ext i
      have h1i := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h1
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at h1i ⊢
      linarith
    · ext i
      have h2i := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h2
      simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at h2i ⊢
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · ext i
      have h1i := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h1
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at h1i ⊢
      linarith
    · ext i
      have h2i := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h2
      simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at h2i ⊢
      linarith

/-- For any map $\Psi_{\mathrm{AVF}}$ implicitly defined by `IsAVFStep M U τ`, $R$-reversibility
$R \circ \Psi_{\mathrm{AVF}} \circ R \circ \Psi_{\mathrm{AVF}} = \mathrm{id}$ holds (`SI.pdf`,
Lemma 5). -/
theorem momentumFlip_comp_of_forall_isAVFStep_iff {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ} {Ψ : PhaseSpace[d] → PhaseSpace[d]}
    (hΨ : ∀ z Z, Ψ z = Z ↔ IsAVFStep M U τ z Z) :
    momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id := by
  ext z : 1
  simp only [Function.comp_apply, id_eq]
  have hz : IsAVFStep M U τ z (Ψ z) := (hΨ z (Ψ z)).mp rfl
  have hrev : IsAVFStep M U τ (momentumFlip (Ψ z)) (momentumFlip z) :=
    (isAVFStep_momentumFlip_iff M U τ z (Ψ z)).mpr hz
  have hΨrev : Ψ (momentumFlip (Ψ z)) = momentumFlip z :=
    (hΨ (momentumFlip (Ψ z)) (momentumFlip z)).mpr hrev
  rw [hΨrev, momentumFlip_momentumFlip]

/-- Canonical one-step AVF map $\Psi_{\mathrm{AVF}}$ selecting a solution of `IsAVFStep M U τ z Z`
when one exists and fixing $z$ otherwise. -/
@[expose, nolint defsWithUnderscore]
noncomputable def avfMap {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) (z : PhaseSpace[d]) : PhaseSpace[d] :=
  @dite _ (∃ Z, IsAVFStep M U τ z Z) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ z)

/-- Definitional unfolding of `avfMap`. -/
theorem avfMap_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) (z : PhaseSpace[d]) :
    avfMap M U τ z =
      @dite _ (∃ Z, IsAVFStep M U τ z Z) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ z) := rfl

/-- When a solution of `IsAVFStep M U τ z` exists, `avfMap M U τ z` satisfies `IsAVFStep`. -/
theorem isAVFStep_avfMap_of_exists {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ} {z : PhaseSpace[d]}
    (h : ∃ Z, IsAVFStep M U τ z Z) :
    IsAVFStep M U τ z (avfMap M U τ z) := by
  rw [avfMap_def, dite_eq_left h]
  exact Classical.choose_spec h

/-- Global graph characterization `avfMap M U τ z = Z ↔ IsAVFStep M U τ z Z` under unique
solvability. -/
theorem avfMap_eq_iff_isAVFStep {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    (huniq : ∀ z, ∃! Z, IsAVFStep M U τ z Z) {z Z : PhaseSpace[d]} :
    avfMap M U τ z = Z ↔ IsAVFStep M U τ z Z := by
  constructor
  · intro h
    rw [← h]
    exact isAVFStep_avfMap_of_exists (huniq z).exists
  · intro h
    exact (huniq z).unique (isAVFStep_avfMap_of_exists (huniq z).exists) h

/-- Unconditional energy preservation of `avfMap` for symmetric $M$ and $U \in C^1$ (`SI.pdf`,
Lemma 3). -/
@[simp, grind =]
theorem separableHamiltonian_avfMap {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 1 U) (τ : ℝ) (z : PhaseSpace[d]) :
    separableHamiltonian M U (avfMap M U τ z) = separableHamiltonian M U z := by
  by_cases h : ∃ Z, IsAVFStep M U τ z Z
  · exact separableHamiltonian_eq_of_isAVFStep hM hU (isAVFStep_avfMap_of_exists h)
  · rw [avfMap_def, dite_eq_right h]

/-- Multi-step energy preservation $H_{M, U}(\Psi_{\mathrm{AVF}}^N(z)) = H_{M, U}(z)$ (`SI.pdf`,
Lemma 3). -/
@[simp, grind =]
theorem separableHamiltonian_iterate_avfMap {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 1 U)
    (τ : ℝ) (N : ℕ) (z : PhaseSpace[d]) :
    separableHamiltonian M U ((avfMap M U τ)^[N] z) = separableHamiltonian M U z := by
  induction N generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, separableHamiltonian_avfMap hM hU]

/-- Under unique solvability of `IsAVFStep M U τ`, `avfMap M U τ` is $R$-reversible (`SI.pdf`,
Lemma 5). -/
theorem momentumFlip_comp_avfMap_comp_momentumFlip_comp_avfMap {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    (huniq : ∀ z, ∃! Z, IsAVFStep M U τ z Z) :
    momentumFlip ∘ avfMap M U τ ∘ momentumFlip ∘ avfMap M U τ = id :=
  momentumFlip_comp_of_forall_isAVFStep_iff fun _ _ ↦ avfMap_eq_iff_isAVFStep huniq

/-- Multi-step $R$-reversibility $R \circ \Psi_{\mathrm{AVF}}^k \circ R \circ \Psi_{\mathrm{AVF}}^k
= \mathrm{id}$ (`SI.pdf`, Section G Lemma 5 & Section H Corollary 1). -/
theorem momentumFlip_comp_iterate_avfMap_comp_momentumFlip_comp_iterate {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    (huniq : ∀ z, ∃! Z, IsAVFStep M U τ z Z) (k : ℕ) :
    momentumFlip ∘ (avfMap M U τ)^[k] ∘ momentumFlip ∘ (avfMap M U τ)^[k] = id :=
  comp_iterate_comp_eq_id_of_involutive momentumFlip_comp_momentumFlip
    (momentumFlip_comp_avfMap_comp_momentumFlip_comp_avfMap huniq) k

end AVFScheme

/-! ### 3. Fixed-Point Solvability, Jacobian Determinant, and Harmonic Witness -/

section AVFSolvabilityAndJacobian

/-- Fixed-point operator for solving the implicit AVF step equations at $z$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def avfFixedPointStep {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) (z QP : PhaseSpace[d]) : PhaseSpace[d] :=
  (z.1 + (τ / 2) • M⁻¹.toEuclideanLin (QP.2 + z.2), z.2 - τ • avfForce U QP.1 z.1)

/-- Fixed points of `avfFixedPointStep` coincide with solutions of `IsAVFStep`. -/
@[simp, grind =]
theorem isFixedPt_avfFixedPointStep_iff {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) (z QP : PhaseSpace[d]) :
    Function.IsFixedPt (avfFixedPointStep M U τ z) QP ↔ IsAVFStep M U τ z QP := by
  simp [Function.IsFixedPt, avfFixedPointStep, IsAVFStep, Prod.ext_iff, eq_comm]

/-- Contraction property of `avfFixedPointStep` when $\boldsymbol{Q} \mapsto
\boldsymbol{F}_{\mathrm{AVF}}(\boldsymbol{Q}, \boldsymbol{q})$ is $L$-Lipschitz and
$\max((|\tau|/2)\|M^{-1}\|, |\tau| L) \le K < 1$. -/
theorem contractingWith_avfFixedPointStep {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (τ : ℝ) {z : PhaseSpace[d]} {L K : ℝ≥0}
    (hF : LipschitzWith L (fun Q ↦ avfForce U Q z.1))
    (hK₁ : (|τ| / 2) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹‖ ≤ K)
    (hK₂ : |τ| * (L : ℝ) ≤ K) (hK_lt : K < 1) :
    ContractingWith K (avfFixedPointStep M U τ z) := by
  refine ⟨hK_lt, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have hd₁ : dist (avfFixedPointStep M U τ z x).1 (avfFixedPointStep M U τ z y).1 ≤
      (K : ℝ) * dist x y := by
    simp only [avfFixedPointStep, dist_eq_norm]
    have hdiff : (z.1 + (τ / 2) • M⁻¹.toEuclideanLin (x.2 + z.2)) -
        (z.1 + (τ / 2) • M⁻¹.toEuclideanLin (y.2 + z.2)) =
        (τ / 2) • (Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹) (x.2 - y.2) := by
      have hlin : M⁻¹.toEuclideanLin (x.2 + z.2) - M⁻¹.toEuclideanLin (y.2 + z.2) =
          (Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹) (x.2 - y.2) := by
        rw [← map_sub]
        have : (x.2 + z.2) - (y.2 + z.2) = x.2 - y.2 := by abel
        rw [this]; rfl
      rw [← hlin, smul_sub]
      abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_div, abs_two]
    calc
      |τ| / 2 * ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹) (x.2 - y.2)‖
          ≤ |τ| / 2 * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹‖ * ‖x.2 - y.2‖) := by
            gcongr; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹).le_opNorm _
      _ = (|τ| / 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹‖) * ‖x.2 - y.2‖ := by ring
      _ ≤ (K : ℝ) * dist x y := by
            exact mul_le_mul hK₁ (le_max_right (dist x.1 y.1) (dist x.2 y.2))
              (norm_nonneg _) K.coe_nonneg
  have hd₂ : dist (avfFixedPointStep M U τ z x).2 (avfFixedPointStep M U τ z y).2 ≤
      (K : ℝ) * dist x y := by
    simp only [avfFixedPointStep]
    rw [dist_eq_norm]
    have hdiff : (z.2 - τ • avfForce U x.1 z.1) - (z.2 - τ • avfForce U y.1 z.1) =
        -(τ • (avfForce U x.1 z.1 - avfForce U y.1 z.1)) := by
      rw [smul_sub]; abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs]
    have hFx := hF.dist_le_mul x.1 y.1
    rw [dist_eq_norm] at hFx
    calc
      |τ| * ‖avfForce U x.1 z.1 - avfForce U y.1 z.1‖
          ≤ |τ| * ((L : ℝ) * dist x.1 y.1) := by gcongr
      _ = (|τ| * (L : ℝ)) * dist x.1 y.1 := by ring
      _ ≤ (K : ℝ) * dist x y :=
            mul_le_mul hK₂ (le_max_left (dist x.1 y.1) (dist x.2 y.2))
              dist_nonneg K.coe_nonneg
  rw [Prod.dist_eq]
  exact max_le hd₁ hd₂

/-- Unique solvability of `IsAVFStep M U τ z` when $\boldsymbol{Q} \mapsto
\boldsymbol{F}_{\mathrm{AVF}}(\boldsymbol{Q}, \boldsymbol{q})$ is $L$-Lipschitz and
$\max((|\tau|/2)\|M^{-1}\|, |\tau| L) < 1$. -/
theorem existsUnique_isAVFStep_of_lipschitzWith {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (τ : ℝ) {z : PhaseSpace[d]} {L : ℝ≥0}
    (hF : LipschitzWith L (fun Q ↦ avfForce U Q z.1))
    (hτ : max ((|τ| / 2) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹‖) (|τ| * (L : ℝ)) < 1) :
    ∃! Z, IsAVFStep M U τ z Z := by
  let K : ℝ≥0 := ⟨max ((|τ| / 2) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹‖) (|τ| * (L : ℝ)),
    le_max_of_le_left (by positivity)⟩
  have hK_lt : K < 1 := by exact_mod_cast hτ
  have hC := contractingWith_avfFixedPointStep M τ hF (le_max_left _ _) (le_max_right _ _) hK_lt
  refine ⟨hC.fixedPoint _, (isFixedPt_avfFixedPointStep_iff M U τ z _).mp hC.fixedPoint_isFixedPt,
    fun Z hZ ↦ hC.fixedPoint_unique ((isFixedPt_avfFixedPointStep_iff M U τ z Z).mpr hZ)⟩

/-- Polynomial Jacobian-determinant identity for `avfMap M U τ` (`SI.pdf`, Section I, Lemma 6,
Eq. (26)). -/
theorem det_mul_det_fderiv_avfMap {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ} {z : PhaseSpace[d]}
    (hstep : ∀ᶠ w in 𝓝 z, IsAVFStep M U τ w (avfMap M U τ w))
    (hΨ : DifferentiableAt ℝ (avfMap M U τ) z)
    (hF : DifferentiableAt ℝ (Function.uncurry (avfForce U)) ((avfMap M U τ z).1, z.1)) :
    (1 + (τ ^ 2 / 2) •
        (M⁻¹ * partialJacobianLeft (avfForce U) (avfMap M U τ z).1 z.1)).det *
      (fderiv ℝ (avfMap M U τ) z).det =
    (1 + (τ ^ 2 / 2) •
      (M⁻¹ * partialJacobianRight (avfForce U) (avfMap M U τ z).1 z.1)).det := by
  have h := det_mul_det_fderiv_of_eventually_implicitForceStep (G := avfForce U)
    (Ψ := avfMap M U τ) (M := M) (τ := τ) (α := τ) hstep hΨ hF
  have hhalf : (τ / 2) * τ = τ ^ 2 / 2 := by ring
  simpa only [hhalf] using h

/-- Ratio formula for the Jacobian determinant of `avfMap M U τ` (`SI.pdf`, Section I, Lemma 6,
Eq. (26)). -/
theorem det_fderiv_avfMap {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ} {z : PhaseSpace[d]}
    (hstep : ∀ᶠ w in 𝓝 z, IsAVFStep M U τ w (avfMap M U τ w))
    (hΨ : DifferentiableAt ℝ (avfMap M U τ) z)
    (hF : DifferentiableAt ℝ (Function.uncurry (avfForce U)) ((avfMap M U τ z).1, z.1))
    (hdet : (1 + (τ ^ 2 / 2) •
      (M⁻¹ * partialJacobianLeft (avfForce U) (avfMap M U τ z).1 z.1)).det ≠ 0) :
    (fderiv ℝ (avfMap M U τ) z).det =
      (1 + (τ ^ 2 / 2) •
        (M⁻¹ * partialJacobianRight (avfForce U) (avfMap M U τ z).1 z.1)).det /
      (1 + (τ ^ 2 / 2) •
        (M⁻¹ * partialJacobianLeft (avfForce U) (avfMap M U τ z).1 z.1)).det := by
  rw [eq_div_iff hdet, mul_comm]
  exact det_mul_det_fderiv_avfMap hstep hΨ hF

/-- Global $C^k$ smoothness of `avfMap M U τ` from the $C^k$ inverse function theorem. -/
theorem contDiff_avfMap {k : WithTop ℕ∞} {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    (hk : (1 : WithTop ℕ∞) ≤ k)
    (huniq : ∀ z, ∃! Z, IsAVFStep M U τ z Z)
    (hF : ContDiff ℝ k (Function.uncurry (avfForce U)))
    (hdet : ∀ Q q,
      (1 + (τ ^ 2 / 2) • (M⁻¹ * partialJacobianLeft (avfForce U) Q q)).det ≠ 0) :
    ContDiff ℝ k (avfMap M U τ) := by
  refine contDiff_of_implicitForceStep (G := avfForce U) (Ψ := avfMap M U τ)
    (M := M) (τ := τ) (α := τ) hk hF (fun z Z ↦ avfMap_eq_iff_isAVFStep huniq) ?_
  have hhalf : (τ / 2) * τ = τ ^ 2 / 2 := by ring
  simpa only [hhalf] using hdet

/-- Quadratic harmonic potential $U(\boldsymbol{q}) = \frac{1}{2}\|\boldsymbol{q}\|_2^2$ serving as
an unconditional non-vacuous benchmark for the AVF discrete gradient integrator. -/
@[expose, nolint defsWithUnderscore]
noncomputable def halfSqPotential (d : ℕ) (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin d, (q i) ^ 2

theorem gradient_halfSqPotential (d : ℕ) (q : EuclideanSpace ℝ (Fin d)) :
    gradient (halfSqPotential d) q = q := by
  have hU : halfSqPotential d = fun x ↦ (1 / 2 : ℝ) * ⟪x, x⟫ := by
    ext x
    rw [halfSqPotential, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, sq]
  rw [hU]
  have hf : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ⟪x, x⟫)
      (innerSL ℝ q) q := by
    have hsm := ((hasFDerivAt_id q).inner ℝ (hasFDerivAt_id q)).const_mul (1 / 2 : ℝ)
    refine hsm.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    change (1 / 2 : ℝ) * (⟪q, v⟫ + ⟪v, q⟫) = ⟪q, v⟫
    rw [real_inner_comm v q]
    ring
  rw [gradient, hf.fderiv]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm_apply_apply q

/-- Exact AVF force for the harmonic potential: $\boldsymbol{F}_{\mathrm{AVF}}(\boldsymbol{Q},
\boldsymbol{q}) = \frac{1}{2}(\boldsymbol{Q} + \boldsymbol{q})$. -/
theorem avfForce_halfSqPotential (d : ℕ) (Q q : EuclideanSpace ℝ (Fin d)) :
    avfForce (halfSqPotential d) Q q = (1 / 2 : ℝ) • (Q + q) := by
  rw [avfForce_def]
  have hfun : (fun s : ℝ ↦ gradient (halfSqPotential d) (q + s • (Q - q))) =
      fun s : ℝ ↦ q + s • (Q - q) := funext fun s ↦ gradient_halfSqPotential d _
  rw [hfun]
  have hint : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t • q + (t ^ 2 / 2) • (Q - q)) (q + s • (Q - q)) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ ↦ t • q) ((1 : ℝ) • q) s := (hasDerivAt_id s).smul_const q
    have h2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 / 2) • (Q - q))
        (((2 : ℕ) * s ^ (2 - 1) / 2) • (Q - q)) s :=
      ((hasDerivAt_pow 2 s).div_const 2).smul_const (Q - q)
    refine (h1.add h2).congr_deriv ?_
    ext i
    simp
  have hi : IntervalIntegrable (fun s : ℝ ↦ q + s • (Q - q)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hint hi
  rw [hftc]
  ext i
  simp only [one_smul, one_pow, zero_smul, zero_pow two_ne_zero, zero_div, add_zero, sub_zero,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Global unique solvability of `IsAVFStep` for the harmonic potential benchmark
($M = I$, $U(\boldsymbol{q}) = \frac{1}{2}\|\boldsymbol{q}\|_2^2$) across all $d \in \mathbb{N}$
and $\tau \in \mathbb{R}$. -/
theorem existsUnique_isAVFStep_one_halfSqPotential (d : ℕ) (τ : ℝ) (z : PhaseSpace[d]) :
    ∃! Z, IsAVFStep (1 : Matrix (Fin d) (Fin d) ℝ) (halfSqPotential d) τ z Z := by
  let c : ℝ := 1 + τ ^ 2 / 4
  have hc : c ≠ 0 := by positivity
  let Q : EuclideanSpace ℝ (Fin d) := c⁻¹ • (z.1 + τ • z.2 - (τ ^ 2 / 4) • z.1)
  let P : EuclideanSpace ℝ (Fin d) := z.2 - (τ / 2) • (Q + z.1)
  refine ⟨(Q, P), ?_, ?_⟩
  · constructor
    · rw [inv_one, Matrix.toLpLin_one, LinearMap.id_apply]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Q, P, c]
      field_simp [hc]
      ring
    · dsimp [P]
      rw [avfForce_halfSqPotential, smul_smul]
      have h : τ * (1 / 2) = τ / 2 := by ring
      rw [h]
  · rintro ⟨Q', P'⟩ ⟨hQ', hP'⟩
    dsimp only at hQ' hP'
    rw [inv_one, Matrix.toLpLin_one, LinearMap.id_apply] at hQ'
    rw [avfForce_halfSqPotential, smul_smul] at hP'
    have hmul : τ * (1 / 2) = τ / 2 := by ring
    rw [hmul] at hP'
    have hQ'' : Q' = Q := by
      ext i
      have hQi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hQ'
      have hPi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hP'
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Q, c] at hQi hPi ⊢
      rw [hPi] at hQi
      field_simp [hc]
      linarith
    have hP'' : P' = P := by rw [hP', hQ'']
    exact Prod.ext hQ'' hP''

end AVFSolvabilityAndJacobian

end Papers.arxiv_2206_06901
