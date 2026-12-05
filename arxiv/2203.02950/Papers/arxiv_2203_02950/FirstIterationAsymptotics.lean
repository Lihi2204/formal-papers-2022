module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tere M-Seara, Mercè Ollé, Óscar Rodríguez,
   Jaume Soler, "Generalised analytical results on $n$-ejection-collision orbits in the RTBP.
   Analysis of bifurcations", arXiv:2203.02950, https://arxiv.org/abs/2203.02950, DOI:
   https://doi.org/10.1007/s00332-022-09873-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02950.FixedPointPerturbation

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases

/-!
# Deck Antiperiodicity, Uniform Angle-Lipschitz Continuity, and First-Iteration Asymptotics

Formalizes three core analytical properties of the perturbed Levi-Civita ejection family
$\bm{\mathcal{U}}^e = \bm{\mathcal{U}}_0^e + \bm{\mathcal{U}}_1^e$ for both the restricted
three-body problem (RTBP) and the limiting Hill problem under standard Lean axioms:

1. **Levi-Civita deck $\pi$-antiperiodicity** (`\eqref{duplic}`): shifting $\theta_0 \mapsto
   \theta_0 + \pi$ negates $\bm{\mathcal{U}}_0^e$, $\bm{\mathcal{U}}_1^e$, and $\bm{\mathcal{U}}^e$
   on $[0, 2\pi]$, reflecting the double-covering symmetry of the Levi-Civita map.
2. **Uniform co-rotating and synodic $\theta_0$-Lipschitz continuity**: conjugating into the
   co-rotating frame by `phaseRot (-θ₀)` eliminates the fast $O(n)$ oscillation from
   $\bm{\mathcal{U}}_0^e$, yielding Lipschitz bounds in `weightedSupNorm n (2 * Real.pi)` uniform
   across all $n \ge 1$ and $\mu \in (0, 1)$ with zero extra factor of $n$.
3. **First-iteration asymptotics at $\hat{\mathcal{T}}_0^* = \pi$** (repaired Lemma 5
    and Appendix B.3 ): order-$6$ position coefficients
   $\mathcal{U}_6^e(\pi)$ and $\mathcal{V}_6^e(\pi)$, identical vanishing of the order-$6$
   velocity coefficients $\dot{\mathcal{U}}_6^e(\pi) = \dot{\mathcal{V}}_6^e(\pi) = 0$, full
   perturbed ejection asymptotics at $T = \pi$, and a machine-checked counterexample refuting the
   printed nonzero velocity coefficient in Lemma 5 of `arXiv:2203.02950v1`.

## Main declarations

- `pertFixedPointRTBP_add_pi`, `pertFixedPointHill_add_pi`, `fullEjectionRTBP_add_pi`,
  `fullEjectionHill_add_pi`: deck `π`-antiperiodicity on `[0, 2π]`.
- `unpertG0_phaseRot`, `unpertDuhamel_phaseRot`, `corotPertFixedPointRTBP`,
  `corotPertFixedPointHill`, `pertCorotAngleLip`, `pertAngleLip`,
  `weightedSupNorm_pertFixedPointRTBP_corot_sub_angle_le`,
  `weightedSupNorm_pertFixedPointHill_corot_sub_angle_le`,
  `weightedSupNorm_pertFixedPointRTBP_sub_angle_le`,
  `weightedSupNorm_pertFixedPointHill_sub_angle_le`.
- `pertCoeffU6`, `pertCoeffV6`, `pertLemma5Const`, `pertFullPiConst`,
  `abs_pertOpHRTBP_zero_pi_zero_sub_le`, `abs_pertOpHRTBP_zero_pi_one_sub_le`,
  `abs_pertOpHRTBP_zero_pi_two_le`, `abs_pertOpHRTBP_zero_pi_three_le`,
  `abs_fullEjectionRTBP_pi_zero_sub_le`, `abs_fullEjectionRTBP_pi_one_sub_le`,
  `abs_fullEjectionRTBP_pi_two_sub_le`, `abs_fullEjectionRTBP_pi_three_sub_le`,
  `not_lemma5_source_velocity_coeff`.

## Source correspondence

From `main.tex` (`arXiv:2203.02950v1`):
- Levi-Civita deck symmetry `\eqref{duplic}` (`main.tex:449`): `pertFixedPointRTBP_add_pi`,
  `fullEjectionRTBP_add_pi`, `pertFixedPointHill_add_pi`, `fullEjectionHill_add_pi`.
- Section 7 Lemma 5 (, `main.tex:1510–1549`) and Appendix B.3
  (, `main.tex:2520–2573`): `pertCoeffU6`, `pertCoeffV6`,
  `abs_pertOpHRTBP_zero_pi_zero_sub_le`, `abs_pertOpHRTBP_zero_pi_one_sub_le`,
  `abs_pertOpHRTBP_zero_pi_two_le`, `abs_pertOpHRTBP_zero_pi_three_le`, and full-ejection
  corollaries at $\hat{\mathcal{T}}_0^* = \pi$.

## Formalization notes

In Lemma 5 (`main.tex:1530–1533`) and Appendix B.3 (`main.tex:2566–2570`) of `arXiv:2203.02950v1`,
the order-$6$ velocity coefficients of $\bm{\mathcal{H}}\{\bm{0}\}(\pi)$ are printed as
$\dot{\mathcal{U}}_6^e(\pi) = -4(-1)^n \mu \cos\theta_0 (2\cos^4\theta_0 - 1) / n$ and
$\dot{\mathcal{V}}_6^e(\pi) = -4(-1)^n \mu \sin\theta_0 (2\sin^4\theta_0 - 1) / n$. Integrating $24
\cos(n \hat{\mathcal{T}}) \sin^5(n \hat{\mathcal{T}})$ over $[0, \pi]$ yields $[(4 / n) \sin^6(n
\hat{\mathcal{T}})]_0^\pi = 0$ because $\sin(n\pi) = \sin(0) = 0$, so both order-$6$ velocity
coefficients vanish identically ($\dot{\mathcal{U}}_6^e(\pi) = \dot{\mathcal{V}}_6^e(\pi) = 0$).
Theorem `not_lemma5_source_velocity_coeff` refutes the printed formula at $\mu = 1/2$, $n = 1$,
$\theta_0 = 0$. Downstream results in Section 7 (Lemma 6 and the angular-momentum expansion) are
unaffected because $\mathcal{U}_0^e(\pi) = \mathcal{V}_0^e(\pi) = 0$ annihilates
$\mathcal{U}_0^e(\pi)\dot{\mathcal{U}}_6^e(\pi) + \mathcal{V}_0^e(\pi)\dot{\mathcal{V}}_6^e(\pi)$.
See `Papers/arxiv_2203_02950/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2203_02950

open scoped Matrix

noncomputable section

/-! ### 1. Levi-Civita deck `π`-antiperiodicity -/

/-- Planar rotation by `π` negates every phase-space vector. -/
@[simp] theorem phaseRot_pi (z : Fin 4 → ℝ) : phaseRot Real.pi z = -z := by
  ext i; rw [phaseRot_def, Pi.neg_apply]; fin_cases i <;> simp [Real.cos_pi, Real.sin_pi]

/-- Planar rotation by `-π` negates every phase-space vector. -/
@[simp] theorem phaseRot_neg_pi (z : Fin 4 → ℝ) : phaseRot (-Real.pi) z = -z := by
  ext i; rw [phaseRot_def, Pi.neg_apply]
  fin_cases i <;> simp [Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
/-- Matrix representation `phaseRotMat π = -1`. -/
@[simp] theorem phaseRotMat_pi : phaseRotMat Real.pi = -1 :=
  Matrix.mulVec_injective <| funext fun z ↦ by
    rw [phaseRotMat_mulVec, phaseRot_pi, Matrix.neg_mulVec, Matrix.one_mulVec]
/-- Matrix representation `phaseRotMat (-π) = -1`. -/
@[simp] theorem phaseRotMat_neg_pi : phaseRotMat (-Real.pi) = -1 :=
  Matrix.mulVec_injective <| funext fun z ↦ by
    rw [phaseRotMat_mulVec, phaseRot_neg_pi, Matrix.neg_mulVec, Matrix.one_mulVec]
/-- Shifting the rotation angle by `π` negates `phaseRot`. -/
theorem phaseRot_add_pi (θ : ℝ) (z : Fin 4 → ℝ) : phaseRot (θ + Real.pi) z = -phaseRot θ z := by
  rw [add_comm, phaseRot_add, phaseRot_pi]
/-- Oddness of `phaseRot θ` in the state argument. -/
@[simp] theorem phaseRot_neg (θ : ℝ) (z : Fin 4 → ℝ) : phaseRot θ (-z) = -phaseRot θ z := by
  simpa using phaseRot_smul θ (-1 : ℝ) z

/-- Deck `π`-antiperiodicity of the unperturbed ejection orbit `unpertEjection`. -/
theorem unpertEjection_add_pi (n : ℕ) (ξ θ₀ T : ℝ) :
    unpertEjection n ξ (θ₀ + Real.pi) T = -unpertEjection n ξ θ₀ T := by
  rw [unpertEjection_eq_phaseRot n ξ (θ₀ + Real.pi) T, phaseRot_add_pi,
    ← unpertEjection_eq_phaseRot]
/-- Deck `π`-periodicity of the unperturbed fundamental matrix `unpertFundMat`. -/
theorem unpertFundMat_add_pi (n : ℕ) (ξ θ₀ T : ℝ) :
    unpertFundMat n ξ (θ₀ + Real.pi) T = unpertFundMat n ξ θ₀ T := by
  rw [unpertFundMat_def, phaseRotMat_add, show -(θ₀ + Real.pi) = -Real.pi + -θ₀ by ring,
    phaseRotMat_add, phaseRotMat_pi, phaseRotMat_neg_pi, unpertFundMat_def]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul, neg_neg,
    Matrix.mul_assoc]
/-- Evenness of `twistedSymplecticMat` under state negation. -/
@[simp] theorem twistedSymplecticMat_neg (ξ : ℝ) (z : Fin 4 → ℝ) :
    twistedSymplecticMat ξ (-z) = twistedSymplecticMat ξ z := by
  ext i j; rw [twistedSymplecticMat_def, twistedSymplecticMat_def]; simp
/-- Deck `π`-periodicity of the inverse fundamental matrix `unpertFundMatInv`. -/
theorem unpertFundMatInv_add_pi (n : ℕ) (ξ θ₀ T : ℝ) :
    unpertFundMatInv n ξ (θ₀ + Real.pi) T = unpertFundMatInv n ξ θ₀ T := by
  rw [unpertFundMatInv_def, unpertFundMat_add_pi, unpertEjection_add_pi,
    twistedSymplecticMat_neg, ← unpertFundMatInv_def]
/-- Oddness of `unpertDuhamel` under `θ₀ ↦ θ₀ + π` and `g ↦ -g`. -/
theorem unpertDuhamel_add_pi_neg (n : ℕ) (ξ θ₀ : ℝ) (g : ℝ → (Fin 4 → ℝ)) (T : ℝ) :
    unpertDuhamel n ξ (θ₀ + Real.pi) (-g) T = -unpertDuhamel n ξ θ₀ g T := by
  rw [unpertDuhamel_def, unpertDuhamel_def, unpertFundMat_add_pi, ← Matrix.mulVec_neg]
  congr 1; ext j
  simp only [Pi.neg_apply, unpertFundMatInv_add_pi, Matrix.mulVec_neg,
    intervalIntegral.integral_neg]

/-- Oddness of `scaledF1` under planar coordinate negation `(u, v) ↦ (-u, -v)`. -/
theorem scaledF1_neg (μ : ℝ) (n : ℕ) (ξ u v : ℝ) :
    scaledF1 μ n ξ (-u) (-v) = -scaledF1 μ n ξ u v := by
  ext i; rw [Pi.neg_apply]; fin_cases i
  · simp [scaledF1_apply_zero]
  · simp [scaledF1_apply_one]
  · change scaledF1 μ n ξ (-u) (-v) 2 = -(scaledF1 μ n ξ u v 2)
    simp only [scaledF1_apply_two, scaledR2_neg_u, scaledR2_neg_v, neg_sq]; ring
  · change scaledF1 μ n ξ (-u) (-v) 3 = -(scaledF1 μ n ξ u v 3)
    simp only [scaledF1_apply_three, scaledR2_neg_u, scaledR2_neg_v, neg_sq]; ring
/-- Oddness of `leadF1` under planar coordinate negation `(u, v) ↦ (-u, -v)`. -/
theorem leadF1_neg (ξ u v : ℝ) : leadF1 ξ (-u) (-v) = -leadF1 ξ u v := by
  ext i; rw [Pi.neg_apply]; fin_cases i
  · simp [leadF1_apply_zero]
  · simp [leadF1_apply_one]
  · change leadF1 ξ (-u) (-v) 2 = -(leadF1 ξ u v 2); simp only [leadF1_apply_two]; ring
  · change leadF1 ξ (-u) (-v) 3 = -(leadF1 ξ u v 3); simp only [leadF1_apply_three]; ring
/-- Oddness of `unpertF0` under state negation. -/
theorem unpertF0_neg (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) : unpertF0 n ξ (-z) = -unpertF0 n ξ z := by
  rw [← phaseRot_pi z, unpertF0_phaseRot, phaseRot_pi]
/-- Joint oddness of `unpertDF0` when both base state and perturbation vector are negated. -/
theorem unpertDF0_neg (n : ℕ) (ξ : ℝ) (z u : Fin 4 → ℝ) :
    unpertDF0 n ξ (-z) (-u) = -unpertDF0 n ξ z u := by
  rw [← phaseRot_pi z, ← phaseRot_pi u, unpertDF0_phaseRot, phaseRot_pi]
/-- Joint oddness of `unpertG0` when both base state and perturbation vector are negated. -/
theorem unpertG0_neg (n : ℕ) (ξ : ℝ) (z u : Fin 4 → ℝ) :
    unpertG0 n ξ (-z) (-u) = -unpertG0 n ξ z u := by
  rw [unpertG0_def, unpertG0_def, show -z + -u = -(z + u) by abel, unpertF0_neg, unpertF0_neg,
    unpertDF0_neg]; abel

/-- Deck `π`-antiperiodicity of `pertG1RTBP` under `u ↦ -u`. -/
theorem pertG1RTBP_add_pi_neg (μ : ℝ) (n : ℕ) (ξ θ₀ T : ℝ) (u : Fin 4 → ℝ) :
    pertG1RTBP μ n ξ (θ₀ + Real.pi) T (-u) = -pertG1RTBP μ n ξ θ₀ T u := by
  rw [pertG1RTBP_def, pertG1RTBP_def, unpertEjection_add_pi]; simp only [Pi.neg_apply]
  rw [show -unpertEjection n ξ θ₀ T 0 + -u 0 = -(unpertEjection n ξ θ₀ T 0 + u 0) by ring,
    show -unpertEjection n ξ θ₀ T 1 + -u 1 = -(unpertEjection n ξ θ₀ T 1 + u 1) by ring,
    scaledF1_neg, smul_neg]
/-- Deck `π`-antiperiodicity of `pertGRTBP` under `u ↦ -u`. -/
theorem pertGRTBP_add_pi_neg (μ : ℝ) (n : ℕ) (ξ θ₀ T : ℝ) (u : Fin 4 → ℝ) :
    pertGRTBP μ n ξ (θ₀ + Real.pi) T (-u) = -pertGRTBP μ n ξ θ₀ T u := by
  rw [pertGRTBP_def, pertGRTBP_def, unpertEjection_add_pi, unpertG0_neg, pertG1RTBP_add_pi_neg]
  abel
/-- Deck `π`-antiperiodicity of `pertG1Hill` under `u ↦ -u`. -/
theorem pertG1Hill_add_pi_neg (n : ℕ) (ξ θ₀ T : ℝ) (u : Fin 4 → ℝ) :
    pertG1Hill n ξ (θ₀ + Real.pi) T (-u) = -pertG1Hill n ξ θ₀ T u := by
  rw [pertG1Hill_def, pertG1Hill_def, unpertEjection_add_pi]; simp only [Pi.neg_apply]
  rw [show -unpertEjection n ξ θ₀ T 0 + -u 0 = -(unpertEjection n ξ θ₀ T 0 + u 0) by ring,
    show -unpertEjection n ξ θ₀ T 1 + -u 1 = -(unpertEjection n ξ θ₀ T 1 + u 1) by ring,
    leadF1_neg]
/-- Deck `π`-antiperiodicity of `pertGHill` under `u ↦ -u`. -/
theorem pertGHill_add_pi_neg (n : ℕ) (ξ θ₀ T : ℝ) (u : Fin 4 → ℝ) :
    pertGHill n ξ (θ₀ + Real.pi) T (-u) = -pertGHill n ξ θ₀ T u := by
  rw [pertGHill_def, pertGHill_def, unpertEjection_add_pi, unpertG0_neg, pertG1Hill_add_pi_neg]
  abel
/-- Deck `π`-antiperiodicity of `pertOpHRTBP` under `U ↦ -U`. -/
theorem pertOpHRTBP_add_pi_neg (μ : ℝ) (n : ℕ) (ξ θ₀ : ℝ) (U : ℝ → (Fin 4 → ℝ)) (T : ℝ) :
    pertOpHRTBP μ n ξ (θ₀ + Real.pi) (-U) T = -pertOpHRTBP μ n ξ θ₀ U T := by
  rw [pertOpHRTBP_def, pertOpHRTBP_def]
  have hf : (fun s ↦ pertGRTBP μ n ξ (θ₀ + Real.pi) s ((-U) s)) =
      -(fun s ↦ pertGRTBP μ n ξ θ₀ s (U s)) := by
    ext s i; simp only [Pi.neg_apply, pertGRTBP_add_pi_neg]
  rw [hf, unpertDuhamel_add_pi_neg]
/-- Deck `π`-antiperiodicity of `pertOpHHill` under `U ↦ -U`. -/
theorem pertOpHHill_add_pi_neg (n : ℕ) (ξ θ₀ : ℝ) (U : ℝ → (Fin 4 → ℝ)) (T : ℝ) :
    pertOpHHill n ξ (θ₀ + Real.pi) (-U) T = -pertOpHHill n ξ θ₀ U T := by
  rw [pertOpHHill_def, pertOpHHill_def]
  have hf : (fun s ↦ pertGHill n ξ (θ₀ + Real.pi) s ((-U) s)) =
      -(fun s ↦ pertGHill n ξ θ₀ s (U s)) := by
    ext s i; simp only [Pi.neg_apply, pertGHill_add_pi_neg]
  rw [hf, unpertDuhamel_add_pi_neg]
/-- Negation invariance of `weightedSupNorm`. -/
@[simp] theorem weightedSupNorm_neg (n : ℕ) (T_max : ℝ) (U : ℝ → (Fin 4 → ℝ)) :
    weightedSupNorm n T_max (-U) = weightedSupNorm n T_max U := by
  rw [weightedSupNorm_def, weightedSupNorm_def]
  congr 1; ext y; simp only [Set.mem_image, Pi.neg_apply, weightedStateNorm_neg]

/-- Deck `π`-antiperiodicity of `pertFixedPointRTBP` on `[0, 2π]` (`\eqref{duplic}`). -/
theorem pertFixedPointRTBP_add_pi (μ : ℝ) (n : ℕ) (ξ θ₀ : ℝ) :
    ∀ T ∈ Set.Icc 0 (2 * Real.pi),
      pertFixedPointRTBP μ n ξ (θ₀ + Real.pi) T = -pertFixedPointRTBP μ n ξ θ₀ T := by
  intro T hT
  by_cases h : μ ∈ Set.Ioo 0 1 ∧ 1 ≤ n ∧ |ξ| ≤ pertXiMax
  · symm; refine pertFixedPointRTBP_unique h.1 h.2.1 h.2.2 (θ₀ + Real.pi)
      (continuousOn_pertFixedPointRTBP μ n ξ θ₀).neg
      (by rw [weightedSupNorm_neg]; exact weightedSupNorm_pertFixedPointRTBP_le h.1 h.2.1 h.2.2 θ₀)
      (fun s hs ↦ by
        rw [pertOpHRTBP_add_pi_neg, pertFixedPointRTBP_fixed h.1 h.2.1 h.2.2 θ₀ hs, Pi.neg_apply])
      hT
  · rw [pertFixedPointRTBP_of_not h (θ₀ + Real.pi), pertFixedPointRTBP_of_not h θ₀]; simp

/-- Deck `π`-antiperiodicity of `pertFixedPointHill` on `[0, 2π]`. -/
theorem pertFixedPointHill_add_pi (n : ℕ) (ξ θ₀ : ℝ) :
    ∀ T ∈ Set.Icc 0 (2 * Real.pi),
      pertFixedPointHill n ξ (θ₀ + Real.pi) T = -pertFixedPointHill n ξ θ₀ T := by
  intro T hT
  by_cases h : 1 ≤ n ∧ |ξ| ≤ pertXiMax
  · symm; refine pertFixedPointHill_unique h.1 h.2 (θ₀ + Real.pi)
      (continuousOn_pertFixedPointHill n ξ θ₀).neg
      (by rw [weightedSupNorm_neg]; exact weightedSupNorm_pertFixedPointHill_le h.1 h.2 θ₀)
      (fun s hs ↦ by
        rw [pertOpHHill_add_pi_neg, pertFixedPointHill_fixed h.1 h.2 θ₀ hs, Pi.neg_apply]) hT
  · rw [pertFixedPointHill_of_not h (θ₀ + Real.pi), pertFixedPointHill_of_not h θ₀]; simp

/-- Deck `π`-antiperiodicity of `fullEjectionRTBP` on `[0, 2π]` (`\eqref{duplic}`). -/
theorem fullEjectionRTBP_add_pi (μ : ℝ) (n : ℕ) (ξ θ₀ : ℝ) :
    ∀ T ∈ Set.Icc 0 (2 * Real.pi),
      fullEjectionRTBP μ n ξ (θ₀ + Real.pi) T = -fullEjectionRTBP μ n ξ θ₀ T := fun T hT ↦ by
  rw [fullEjectionRTBP_def, fullEjectionRTBP_def, unpertEjection_add_pi,
    pertFixedPointRTBP_add_pi μ n ξ θ₀ T hT]; abel

/-- Deck `π`-antiperiodicity of `fullEjectionHill` on `[0, 2π]`. -/
theorem fullEjectionHill_add_pi (n : ℕ) (ξ θ₀ : ℝ) :
    ∀ T ∈ Set.Icc 0 (2 * Real.pi),
      fullEjectionHill n ξ (θ₀ + Real.pi) T = -fullEjectionHill n ξ θ₀ T := fun T hT ↦ by
  rw [fullEjectionHill_def, fullEjectionHill_def, unpertEjection_add_pi,
    pertFixedPointHill_add_pi n ξ θ₀ T hT]; abel

/-! ### 2. Rotation equivariance and uniform `θ₀`-Lipschitz continuity -/

/-- Exact equivariance of `unpertG0` under simultaneous `phaseRot θ` of base and perturbation. -/
theorem unpertG0_phaseRot (n : ℕ) (ξ θ : ℝ) (z u : Fin 4 → ℝ) :
    unpertG0 n ξ (phaseRot θ z) (phaseRot θ u) = phaseRot θ (unpertG0 n ξ z u) := by
  rw [unpertG0_def, unpertG0_def, ← phaseRot_add_vec, unpertF0_phaseRot, unpertF0_phaseRot,
    unpertDF0_phaseRot, phaseRot_sub_vec, phaseRot_sub_vec]

private lemma phaseRotMat_transpose (θ : ℝ) : (phaseRotMat θ)ᵀ = phaseRotMat (-θ) := by
  ext i j; rw [Matrix.transpose_apply, phaseRotMat_def, phaseRotMat_def]
  fin_cases i <;> fin_cases j <;> simp
private lemma phaseRotMat_comm_symplecticJ4 (φ : ℝ) :
    phaseRotMat φ * symplecticJ4 = symplecticJ4 * phaseRotMat φ := by
  ext i j; rw [phaseRotMat_def, symplecticJ4_def]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
private lemma twistedSymplecticMat_phaseRot_eq (ξ θ : ℝ) (z : Fin 4 → ℝ) :
    twistedSymplecticMat ξ (phaseRot θ z) = twistedSymplecticMat ξ z := by
  rw [twistedSymplecticMat_def, twistedSymplecticMat_def, phaseRot_sq_zero_add_one]
private lemma phaseRotMat_comm_twistedSymplecticMat (ξ φ : ℝ) (z : Fin 4 → ℝ) :
    phaseRotMat φ * twistedSymplecticMat ξ z = twistedSymplecticMat ξ z * phaseRotMat φ := by
  ext i j; rw [phaseRotMat_def, twistedSymplecticMat_def]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring
private lemma phaseRot_neg_unpertFundMat_mulVec (n : ℕ) (ξ θ T : ℝ) (c : Fin 4 → ℝ) :
    phaseRot (-θ) (unpertFundMat n ξ θ T *ᵥ c) = unpertFundMat n ξ 0 T *ᵥ phaseRot (-θ) c := by
  rw [← phaseRotMat_mulVec, Matrix.mulVec_mulVec, unpertFundMat_def, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, phaseRotMat_neg_mul, Matrix.one_mul, ← unpertFundMat_zero_angle,
    ← Matrix.mulVec_mulVec, phaseRotMat_mulVec]
private lemma phaseRotMat_neg_mul_unpertFundMatInv (n : ℕ) (ξ θ s : ℝ) :
    phaseRotMat (-θ) * unpertFundMatInv n ξ θ s = unpertFundMatInv n ξ 0 s * phaseRotMat (-θ) := by
  rw [unpertFundMatInv_def, unpertFundMatInv_def, unpertFundMat_zero_angle,
    unpertEjection_eq_phaseRot n ξ θ s, twistedSymplecticMat_phaseRot_eq]
  have htr : (unpertFundMat n ξ θ s)ᵀ =
      phaseRotMat θ * (unpertFundMat0 n ξ s)ᵀ * phaseRotMat (-θ) := by
    rw [unpertFundMat_def, Matrix.transpose_mul, Matrix.transpose_mul,
      phaseRotMat_transpose, phaseRotMat_transpose, neg_neg, Matrix.mul_assoc]
  rw [htr]
  calc phaseRotMat (-θ) * (-symplecticJ4 *
          (phaseRotMat θ * (unpertFundMat0 n ξ s)ᵀ * phaseRotMat (-θ)) *
          twistedSymplecticMat ξ (unpertEjection n ξ 0 s))
      = -(phaseRotMat (-θ) * symplecticJ4 * phaseRotMat θ * (unpertFundMat0 n ξ s)ᵀ *
          (phaseRotMat (-θ) * twistedSymplecticMat ξ (unpertEjection n ξ 0 s))) := by
        simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    _ = -(symplecticJ4 * (phaseRotMat (-θ) * phaseRotMat θ) * (unpertFundMat0 n ξ s)ᵀ *
          (twistedSymplecticMat ξ (unpertEjection n ξ 0 s) * phaseRotMat (-θ))) := by
        rw [phaseRotMat_comm_symplecticJ4 (-θ), phaseRotMat_comm_twistedSymplecticMat ξ (-θ)]
        simp only [Matrix.mul_assoc]
    _ = -symplecticJ4 * (unpertFundMat0 n ξ s)ᵀ *
          twistedSymplecticMat ξ (unpertEjection n ξ 0 s) * phaseRotMat (-θ) := by
        rw [phaseRotMat_neg_mul, Matrix.mul_one]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
private lemma phaseRot_neg_unpertFundMatInv_mulVec (n : ℕ) (ξ θ s : ℝ) (v : Fin 4 → ℝ) :
    phaseRot (-θ) (unpertFundMatInv n ξ θ s *ᵥ v) =
      unpertFundMatInv n ξ 0 s *ᵥ phaseRot (-θ) v := by
  rw [← phaseRotMat_mulVec, Matrix.mulVec_mulVec, phaseRotMat_neg_mul_unpertFundMatInv,
    ← Matrix.mulVec_mulVec, phaseRotMat_mulVec]
private lemma phaseRot_intervalIntegral (φ : ℝ) {a b : ℝ} {F : ℝ → (Fin 4 → ℝ)}
    (hF : ∀ j : Fin 4, IntervalIntegrable (fun s ↦ F s j) MeasureTheory.volume a b) :
    phaseRot φ (fun j ↦ ∫ s in a..b, F s j) = fun i ↦ ∫ s in a..b, phaseRot φ (F s) i := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, phaseRot_apply_zero, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub ((hF 0).mul_const _) ((hF 1).mul_const _)]
  · simp only [Fin.mk_one, phaseRot_apply_one, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add ((hF 0).mul_const _) ((hF 1).mul_const _)]
  · simp only [Fin.reduceFinMk, phaseRot_apply_two, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub ((hF 2).mul_const _) ((hF 3).mul_const _)]
  · simp only [Fin.reduceFinMk, phaseRot_apply_three, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add ((hF 2).mul_const _) ((hF 3).mul_const _)]
private lemma intervalIntegrable_fundMatInv_mulVec (n : ℕ) (ξ θ : ℝ) {T_max T : ℝ}
    {g : ℝ → (Fin 4 → ℝ)} (hg : ContinuousOn g (Set.Icc 0 T_max)) (hT : T ∈ Set.Icc 0 T_max)
    (j : Fin 4) :
    IntervalIntegrable (fun s ↦ (unpertFundMatInv n ξ θ s *ᵥ g s) j) MeasureTheory.volume 0 T := by
  have ht : ∀ k : Fin 4, ContinuousOn (fun s ↦ unpertFundMatInv n ξ θ s j k * g s k)
      (Set.Icc 0 T) := fun k ↦ ((continuous_unpertFundMatInv n ξ θ j k).continuousOn).mul
    (((continuousOn_pi.mp hg) k).mono (Set.Icc_subset_Icc le_rfl hT.2))
  have hcont : ContinuousOn (fun s ↦ (unpertFundMatInv n ξ θ s *ᵥ g s) j) (Set.Icc 0 T) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    exact (((ht 0).add (ht 1)).add (ht 2)).add (ht 3)
  exact hcont.intervalIntegrable_of_Icc hT.1

/-- Rotation equivariance of `unpertDuhamel`: rotating by `-θ` reduces initial angle `θ` to `0`. -/
theorem unpertDuhamel_phaseRot (n : ℕ) (ξ θ : ℝ) {T_max : ℝ} {g : ℝ → (Fin 4 → ℝ)}
    (hg : ContinuousOn g (Set.Icc 0 T_max)) {T : ℝ} (hT : T ∈ Set.Icc 0 T_max) :
    phaseRot (-θ) (unpertDuhamel n ξ θ g T) =
      unpertDuhamel n ξ 0 (fun s ↦ phaseRot (-θ) (g s)) T := by
  rw [unpertDuhamel_def, phaseRot_neg_unpertFundMat_mulVec,
    phaseRot_intervalIntegral (-θ) (intervalIntegrable_fundMatInv_mulVec n ξ θ hg hT),
    unpertDuhamel_def]; congr 1; ext i
  exact intervalIntegral.integral_congr fun s _ ↦
    congr_fun (phaseRot_neg_unpertFundMatInv_mulVec n ξ θ s (g s)) i

private lemma unpertDuhamel_sub (n : ℕ) (ξ θ : ℝ) {T_max : ℝ} {g₁ g₂ : ℝ → (Fin 4 → ℝ)}
    (hg₁ : ContinuousOn g₁ (Set.Icc 0 T_max)) (hg₂ : ContinuousOn g₂ (Set.Icc 0 T_max))
    {T : ℝ} (hT : T ∈ Set.Icc 0 T_max) :
    unpertDuhamel n ξ θ g₁ T - unpertDuhamel n ξ θ g₂ T = unpertDuhamel n ξ θ (g₁ - g₂) T := by
  rw [unpertDuhamel_def, unpertDuhamel_def, unpertDuhamel_def, ← Matrix.mulVec_sub]; congr 1; ext j
  rw [Pi.sub_apply, ← intervalIntegral.integral_sub
    (intervalIntegrable_fundMatInv_mulVec n ξ θ hg₁ hT j)
    (intervalIntegrable_fundMatInv_mulVec n ξ θ hg₂ hT j)]
  exact intervalIntegral.integral_congr fun s _ ↦ by simp only [Pi.sub_apply, Matrix.mulVec_sub]
private lemma unpertDuhamel_smul (n : ℕ) (ξ θ c : ℝ) (g : ℝ → (Fin 4 → ℝ)) (T : ℝ) :
    unpertDuhamel n ξ θ (fun s ↦ c • g s) T = c • unpertDuhamel n ξ θ g T := by
  rw [unpertDuhamel_def, unpertDuhamel_def, ← Matrix.mulVec_smul]; congr 1; ext j
  simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
private lemma continuousOn_phaseRot_comp (θ : ℝ) {s : Set ℝ} {U : ℝ → (Fin 4 → ℝ)}
    (hU : ContinuousOn U s) : ContinuousOn (fun T ↦ phaseRot θ (U T)) s := by
  have hc := continuousOn_pi.mp hU; rw [continuousOn_pi]; intro i; fin_cases i
  · change ContinuousOn (fun T ↦ phaseRot θ (U T) 0) s; simp only [phaseRot_apply_zero]
    exact ((hc 0).mul continuousOn_const).sub ((hc 1).mul continuousOn_const)
  · change ContinuousOn (fun T ↦ phaseRot θ (U T) 1) s; simp only [phaseRot_apply_one]
    exact ((hc 0).mul continuousOn_const).add ((hc 1).mul continuousOn_const)
  · change ContinuousOn (fun T ↦ phaseRot θ (U T) 2) s; simp only [phaseRot_apply_two]
    exact ((hc 2).mul continuousOn_const).sub ((hc 3).mul continuousOn_const)
  · change ContinuousOn (fun T ↦ phaseRot θ (U T) 3) s; simp only [phaseRot_apply_three]
    exact ((hc 2).mul continuousOn_const).add ((hc 3).mul continuousOn_const)
private lemma continuousOn_unpertG0_zero_angle {T_max : ℝ} (n : ℕ) (ξ : ℝ)
    {W : ℝ → (Fin 4 → ℝ)} (hW : ContinuousOn W (Set.Icc 0 T_max)) :
    ContinuousOn (fun T ↦ unpertG0 n ξ (unpertEjection n ξ 0 T) (W T)) (Set.Icc 0 T_max) := by
  have heq : (fun T ↦ unpertG0 n ξ (unpertEjection n ξ 0 T) (W T)) =
      (fun T ↦ pertGHill n ξ 0 T (W T)) - (fun T ↦ pertG1Hill n ξ 0 T (W T)) := by
    ext T; rw [Pi.sub_apply, pertGHill_def, add_sub_cancel_right]
  rw [heq]
  exact (continuousOn_pertGHill_comp n ξ 0 hW).sub (continuousOn_pertG1Hill_comp n ξ 0 hW)

/-- Angle-Lipschitz estimate for `phaseRot` in `weightedStateNorm` with zero extra `n` factor. -/
theorem weightedStateNorm_phaseRot_sub_angle_le (n : ℕ) (θ₁ θ₂ : ℝ) (z : Fin 4 → ℝ) :
    weightedStateNorm n (phaseRot θ₁ z - phaseRot θ₂ z) ≤
      2 * weightedStateNorm n z * |θ₁ - θ₂| := by
  have hp := mul_le_mul_of_nonneg_left (phaseRot_sub_angle_pos_le θ₁ θ₂ z) (Nat.cast_nonneg n)
  have hv := phaseRot_sub_angle_vel_le θ₁ θ₂ z
  rw [weightedStateNorm_def, weightedStateNorm_def]; simp only [Pi.sub_apply]
  linarith [show (n : ℝ) * (2 * (|z 0| + |z 1|) * |θ₁ - θ₂|) +
      2 * (|z 2| + |z 3|) * |θ₁ - θ₂| =
    2 * ((n : ℝ) * |z 0| + (n : ℝ) * |z 1| + |z 2| + |z 3|) * |θ₁ - θ₂| by ring]

/-- Co-rotating perturbed ejection remainder `phaseRot (-θ₀) (pertFixedPointRTBP μ n ξ θ₀ T)`
in the RTBP. -/
def corotPertFixedPointRTBP (μ : ℝ) (n : ℕ) (ξ θ₀ T : ℝ) : Fin 4 → ℝ :=
  phaseRot (-θ₀) (pertFixedPointRTBP μ n ξ θ₀ T)
/-- Definitional expansion of `corotPertFixedPointRTBP`. -/
theorem corotPertFixedPointRTBP_def (μ : ℝ) (n : ℕ) (ξ θ₀ T : ℝ) :
    corotPertFixedPointRTBP μ n ξ θ₀ T = phaseRot (-θ₀) (pertFixedPointRTBP μ n ξ θ₀ T) := by rfl

/-- Co-rotating perturbed ejection remainder `phaseRot (-θ₀) (pertFixedPointHill n ξ θ₀ T)`
in the Hill problem. -/
def corotPertFixedPointHill (n : ℕ) (ξ θ₀ T : ℝ) : Fin 4 → ℝ :=
  phaseRot (-θ₀) (pertFixedPointHill n ξ θ₀ T)
/-- Definitional expansion of `corotPertFixedPointHill`. -/
theorem corotPertFixedPointHill_def (n : ℕ) (ξ θ₀ T : ℝ) :
    corotPertFixedPointHill n ξ θ₀ T = phaseRot (-θ₀) (pertFixedPointHill n ξ θ₀ T) := by rfl

/-- Uniform co-rotating `θ₀`-Lipschitz constant `1.3 × 10¹⁰` (independent of `n` and `μ`). -/
def pertCorotAngleLip : ℝ := 13000000000
/-- Definitional value of `pertCorotAngleLip`. -/
theorem pertCorotAngleLip_def : pertCorotAngleLip = 13000000000 := by rfl
/-- Strict positivity of `pertCorotAngleLip`. -/
theorem pertCorotAngleLip_pos : 0 < pertCorotAngleLip := by norm_num [pertCorotAngleLip_def]

/-- Uniform synodic `θ₀`-Lipschitz constant `4 × 10¹⁰` (independent of `n` and `μ`). -/
def pertAngleLip : ℝ := 40000000000
/-- Definitional value of `pertAngleLip`. -/
theorem pertAngleLip_def : pertAngleLip = 40000000000 := by rfl
/-- Strict positivity of `pertAngleLip`. -/
theorem pertAngleLip_pos : 0 < pertAngleLip := by norm_num [pertAngleLip_def]

private lemma abs_pow_six_eq' (ξ : ℝ) : |ξ| ^ 6 = ξ ^ 6 := by
  rw [show |ξ| ^ 6 = (|ξ| ^ 2) ^ 3 by ring, show ξ ^ 6 = (ξ ^ 2) ^ 3 by ring, sq_abs]
private lemma corot_pos_diff_le {n : ℕ} (hn : 1 ≤ n) (ξ θ₁ θ₂ s : ℝ)
    {w₁ w₂ : Fin 4 → ℝ} (hw₁ : weightedStateNorm n w₁ ≤ 1) :
    |phaseRot θ₁ (unpertEjection n ξ 0 s + w₁) 0 -
        phaseRot θ₂ (unpertEjection n ξ 0 s + w₂) 0| +
      |phaseRot θ₁ (unpertEjection n ξ 0 s + w₁) 1 -
        phaseRot θ₂ (unpertEjection n ξ 0 s + w₂) 1| ≤
      6 * |θ₁ - θ₂| + 2 * weightedStateNorm n (w₁ - w₂) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set z₀ := unpertEjection n ξ 0 s
  have hsplit : phaseRot θ₁ (z₀ + w₁) - phaseRot θ₂ (z₀ + w₂) =
      (phaseRot θ₁ (z₀ + w₁) - phaseRot θ₂ (z₀ + w₁)) + phaseRot θ₂ (w₁ - w₂) := by
    rw [show z₀ + w₂ = (z₀ + w₁) - (w₁ - w₂) by abel, phaseRot_sub_vec]; abel
  have htri : |phaseRot θ₁ (z₀ + w₁) 0 - phaseRot θ₂ (z₀ + w₂) 0| +
      |phaseRot θ₁ (z₀ + w₁) 1 - phaseRot θ₂ (z₀ + w₂) 1| ≤
      (|(phaseRot θ₁ (z₀ + w₁) - phaseRot θ₂ (z₀ + w₁)) 0| +
        |(phaseRot θ₁ (z₀ + w₁) - phaseRot θ₂ (z₀ + w₁)) 1|) +
      (|phaseRot θ₂ (w₁ - w₂) 0| + |phaseRot θ₂ (w₁ - w₂) 1|) := by
    have h0 := congr_fun hsplit 0; have h1 := congr_fun hsplit 1
    simp only [Pi.sub_apply, Pi.add_apply] at h0 h1 ⊢; rw [h0, h1]
    linarith [abs_add_le (phaseRot θ₁ (z₀ + w₁) 0 - phaseRot θ₂ (z₀ + w₁) 0)
        (phaseRot θ₂ (w₁ - w₂) 0),
      abs_add_le (phaseRot θ₁ (z₀ + w₁) 1 - phaseRot θ₂ (z₀ + w₁) 1) (phaseRot θ₂ (w₁ - w₂) 1)]
  have hw₁_pos : |w₁ 0| + |w₁ 1| ≤ 1 :=
    (abs_pos_sum_le_weightedStateNorm hn w₁).trans
      ((div_le_self (weightedStateNorm_nonneg n w₁) hn1).trans hw₁)
  have hz_sum : |(z₀ + w₁) 0| + |(z₀ + w₁) 1| ≤ 3 := by
    simp only [Pi.add_apply]
    linarith [abs_add_le (z₀ 0) (w₁ 0), abs_add_le (z₀ 1) (w₁ 1),
      abs_unpertEjection_zero_le_one n ξ 0 s, abs_unpertEjection_one_le_one n ξ 0 s]
  have hp1 : |(phaseRot θ₁ (z₀ + w₁) - phaseRot θ₂ (z₀ + w₁)) 0| +
      |(phaseRot θ₁ (z₀ + w₁) - phaseRot θ₂ (z₀ + w₁)) 1| ≤ 6 * |θ₁ - θ₂| := by
    simpa only [Pi.sub_apply] using (phaseRot_sub_angle_pos_le θ₁ θ₂ (z₀ + w₁)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz_sum (by norm_num))
        (abs_nonneg _)).trans_eq (by ring))
  have hp2 : |phaseRot θ₂ (w₁ - w₂) 0| + |phaseRot θ₂ (w₁ - w₂) 1| ≤
      2 * weightedStateNorm n (w₁ - w₂) :=
    (abs_pos_sum_le_weightedStateNorm hn _).trans
      ((div_le_self (weightedStateNorm_nonneg _ _) hn1).trans
        (weightedStateNorm_phaseRot_le n θ₂ (w₁ - w₂)))
  linarith
private lemma weightedStateNorm_phaseRot_vel_diff_le (n : ℕ) (θ₁ θ₂ : ℝ)
    {F₁ F₂ : Fin 4 → ℝ} (hF₁0 : F₁ 0 = 0) (hF₁1 : F₁ 1 = 0)
    (hF₂0 : F₂ 0 = 0) (hF₂1 : F₂ 1 = 0) {B L Δ : ℝ}
    (hB : |F₁ 2| ≤ B ∧ |F₁ 3| ≤ B) (hL : |(F₁ - F₂) 2| ≤ L * Δ ∧ |(F₁ - F₂) 3| ≤ L * Δ) :
    weightedStateNorm n (phaseRot (-θ₁) F₁ - phaseRot (-θ₂) F₂) ≤
      4 * B * |θ₁ - θ₂| + 4 * L * Δ := by
  rw [show phaseRot (-θ₁) F₁ - phaseRot (-θ₂) F₂ =
      (phaseRot (-θ₁) F₁ - phaseRot (-θ₂) F₁) + phaseRot (-θ₂) (F₁ - F₂) by
    rw [phaseRot_sub_vec]; abel]
  refine (weightedStateNorm_add_le n _ _).trans (add_le_add ?_ ?_)
  · have h0 : (phaseRot (-θ₁) F₁ - phaseRot (-θ₂) F₁) 0 = 0 := by
      simp [phaseRot_apply_zero, hF₁0, hF₁1]
    have h1 : (phaseRot (-θ₁) F₁ - phaseRot (-θ₂) F₁) 1 = 0 := by
      simp [phaseRot_apply_one, hF₁0, hF₁1]
    have hvel := phaseRot_sub_angle_vel_le (-θ₁) (-θ₂) F₁
    rw [show -θ₁ - -θ₂ = -(θ₁ - θ₂) by ring, abs_neg] at hvel
    have hsumB : 2 * (|F₁ 2| + |F₁ 3|) ≤ 4 * B := by linarith [hB.1, hB.2]
    rw [weightedStateNorm_def, h0, h1]; simp only [abs_zero, mul_zero, zero_add, Pi.sub_apply]
    exact hvel.trans ((mul_le_mul_of_nonneg_right hsumB (abs_nonneg _)).trans_eq (by ring))
  · refine (weightedStateNorm_phaseRot_le n (-θ₂) (F₁ - F₂)).trans ?_
    rw [weightedStateNorm_def]
    simp only [Pi.sub_apply, hF₁0, hF₁1, hF₂0, hF₂1, sub_self, abs_zero, mul_zero, zero_add]
    have hl2 := hL.1; have hl3 := hL.2; simp only [Pi.sub_apply] at hl2 hl3; linarith
private lemma weightedSupNorm_phaseRot_comp_le (n : ℕ) (φ : ℝ) {U : ℝ → (Fin 4 → ℝ)}
    (hU : ContinuousOn U (Set.Icc 0 (2 * Real.pi))) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : weightedSupNorm n (2 * Real.pi) U ≤ B) :
    weightedSupNorm n (2 * Real.pi) (fun s ↦ phaseRot φ (U s)) ≤ 2 * B :=
  weightedSupNorm_le_of_forall n (by positivity) _ fun s hs ↦
    (weightedStateNorm_phaseRot_le n φ _).trans
      (mul_le_mul_of_nonneg_left ((weightedStateNorm_le_weightedSupNorm n hU hs).trans hB)
        (by norm_num))

private lemma corot_sub_angle_le_aux {n : ℕ} (hn : 1 ≤ n) {α ξ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hξ : |ξ| ≤ pertXiMax) (θ₁ θ₂ : ℝ)
    {W G1 : ℝ → ℝ → (Fin 4 → ℝ)}
    (hW_cont : ∀ θ, ContinuousOn (W θ) (Set.Icc 0 (2 * Real.pi)))
    (hW_norm : ∀ θ, weightedSupNorm n (2 * Real.pi) (W θ) ≤ 4 * pertM1 * α * ξ ^ 6)
    (hG1_cont : ∀ θ, ContinuousOn (G1 θ) (Set.Icc 0 (2 * Real.pi)))
    (hW_eq : ∀ θ, ∀ T ∈ Set.Icc 0 (2 * Real.pi),
      W θ T = unpertDuhamel n ξ 0
        (fun s ↦ unpertG0 n ξ (unpertEjection n ξ 0 s) (W θ s) + phaseRot (-θ) (G1 θ s)) T)
    (hG1_zero : ∀ θ s, G1 θ s 0 = 0 ∧ G1 θ s 1 = 0)
    (hG1_le : ∀ s ∈ Set.Icc 0 (2 * Real.pi),
      |G1 θ₁ s 2| ≤ 20000 * α * |ξ| ^ 6 ∧ |G1 θ₁ s 3| ≤ 20000 * α * |ξ| ^ 6)
    (hG1_lip : ∀ s ∈ Set.Icc 0 (2 * Real.pi),
      let Δ := |phaseRot θ₁ (unpertEjection n ξ 0 s + W θ₁ s) 0 -
          phaseRot θ₂ (unpertEjection n ξ 0 s + W θ₂ s) 0| +
        |phaseRot θ₁ (unpertEjection n ξ 0 s + W θ₁ s) 1 -
          phaseRot θ₂ (unpertEjection n ξ 0 s + W θ₂ s) 1|
      |(G1 θ₁ s - G1 θ₂ s) 2| ≤ (500000 * α * |ξ| ^ 6) * Δ ∧
        |(G1 θ₁ s - G1 θ₂ s) 3| ≤ (500000 * α * |ξ| ^ 6) * Δ) :
    weightedSupNorm n (2 * Real.pi) (W θ₁ - W θ₂) ≤
      pertCorotAngleLip * α * |ξ| ^ 6 * |θ₁ - θ₂| := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hξ12 : |ξ| ≤ 1 / 12 := hξ.trans pertXiMax_le_inv_twelve
  have hξ5 : |ξ| ≤ 1 / 5 := hξ.trans pertXiMax_le_inv_five
  have hξ6_max : |ξ| ^ 6 ≤ pertXiMax ^ 6 := pow_le_pow_left₀ (abs_nonneg ξ) hξ 6
  have hξ3_max : |ξ| ^ 3 ≤ pertXiMax ^ 3 := pow_le_pow_left₀ (abs_nonneg ξ) hξ 3
  have hR_le : 4 * pertM1 * α * ξ ^ 6 ≤ 4 / 5 := by
    have hξ6_le : ξ ^ 6 ≤ pertXiMax ^ 6 := by rw [← abs_pow_six_eq']; exact hξ6_max
    have h4M : 4 * pertM1 * α ≤ 4 * pertM1 := by
      rw [pertM1_def]; exact mul_le_of_le_one_right (by norm_num) hα₁
    exact (mul_le_mul h4M hξ6_le (by positivity) (by rw [pertM1_def]; norm_num)).trans
      (by norm_num [pertM1_def, pertXiMax_def])
  set gC : ℝ → ℝ → (Fin 4 → ℝ) := fun θ s ↦
    unpertG0 n ξ (unpertEjection n ξ 0 s) (W θ s) + phaseRot (-θ) (G1 θ s)
  have hgC_cont : ∀ θ, ContinuousOn (gC θ) (Set.Icc 0 (2 * Real.pi)) := fun θ ↦
    (continuousOn_unpertG0_zero_angle n ξ (hW_cont θ)).add
      (continuousOn_phaseRot_comp (-θ) (hG1_cont θ))
  have heq_diff : Set.EqOn (W θ₁ - W θ₂) (unpertDuhamel n ξ 0 (gC θ₁ - gC θ₂))
      (Set.Icc 0 (2 * Real.pi)) := fun T hT ↦ by
    rw [Pi.sub_apply, hW_eq θ₁ T hT, hW_eq θ₂ T hT,
      unpertDuhamel_sub n ξ 0 (hgC_cont θ₁) (hgC_cont θ₂) hT]
  set D := weightedSupNorm n (2 * Real.pi) (W θ₁ - W θ₂)
  have hD_nonneg : 0 ≤ D := weightedSupNorm_nonneg n (2 * Real.pi) (W θ₁ - W θ₂)
  have hg_diff_le : weightedSupNorm n (2 * Real.pi) (gC θ₁ - gC θ₂) ≤
      (1 / 2000) * D + 12080000 * α * |ξ| ^ 6 * |θ₁ - θ₂| := by
    refine weightedSupNorm_le_of_forall n (by positivity) _ fun s hs ↦ ?_
    have hw₁s : weightedStateNorm n (W θ₁ s) ≤ 4 * pertM1 * α * ξ ^ 6 :=
      (weightedStateNorm_le_weightedSupNorm n (hW_cont θ₁) hs).trans (hW_norm θ₁)
    have hw₂s : weightedStateNorm n (W θ₂ s) ≤ 4 * pertM1 * α * ξ ^ 6 :=
      (weightedStateNorm_le_weightedSupNorm n (hW_cont θ₂) hs).trans (hW_norm θ₂)
    have hd_le : weightedStateNorm n (W θ₁ s - W θ₂ s) ≤ D :=
      weightedStateNorm_le_weightedSupNorm n ((hW_cont θ₁).sub (hW_cont θ₂)) hs
    have hR0 : 0 ≤ 4 * pertM1 * α * ξ ^ 6 := by rw [pertM1_def]; positivity
    have hG0 : weightedStateNorm n
        (unpertG0 n ξ (unpertEjection n ξ 0 s) (W θ₁ s) -
          unpertG0 n ξ (unpertEjection n ξ 0 s) (W θ₂ s)) ≤ (1 / 2500) * D := by
      have h0 := weightedStateNorm_unpertG0_sub_le hn hξ5 0 s hR0
        (hR_le.trans (by norm_num)) hw₁s hw₂s
      have hdiv : 4000 / (n : ℝ) ≤ 4000 := div_le_self (by norm_num) hn1
      have hcoeff : 4000 / (n : ℝ) * (4 * pertM1 * α * ξ ^ 6) * |ξ| ^ 3 ≤ 1 / 2500 :=
        (mul_le_mul (mul_le_mul hdiv hR_le hR0 (by norm_num)) hξ3_max (by positivity)
          (by norm_num)).trans_eq (by norm_num [pertXiMax_def])
      exact h0.trans ((mul_le_mul hcoeff hd_le (weightedStateNorm_nonneg _ _)
        (by norm_num)).trans_eq (by ring))
    have hZdiff : |phaseRot θ₁ (unpertEjection n ξ 0 s + W θ₁ s) 0 -
          phaseRot θ₂ (unpertEjection n ξ 0 s + W θ₂ s) 0| +
        |phaseRot θ₁ (unpertEjection n ξ 0 s + W θ₁ s) 1 -
          phaseRot θ₂ (unpertEjection n ξ 0 s + W θ₂ s) 1| ≤ 6 * |θ₁ - θ₂| + 2 * D :=
      (corot_pos_diff_le hn ξ θ₁ θ₂ s (hw₁s.trans (hR_le.trans (by norm_num)))).trans (by linarith)
    have hF_diff := weightedStateNorm_phaseRot_vel_diff_le n θ₁ θ₂
      (hG1_zero θ₁ s).1 (hG1_zero θ₁ s).2 (hG1_zero θ₂ s).1 (hG1_zero θ₂ s).2
      (hG1_le s hs) (hG1_lip s hs)
    have hQ : weightedStateNorm n (phaseRot (-θ₁) (G1 θ₁ s) - phaseRot (-θ₂) (G1 θ₂ s)) ≤
        12080000 * α * |ξ| ^ 6 * |θ₁ - θ₂| + (1 / 10000000) * D := by
      have hm := mul_le_mul_of_nonneg_left hZdiff (by positivity : 0 ≤ 4 * (500000 * α * |ξ| ^ 6))
      have h4M : 4000000 * α ≤ 4000000 := mul_le_of_le_one_right (by norm_num) hα₁
      have hsmall : 4000000 * α * |ξ| ^ 6 ≤ 1 / 10000000 :=
        (mul_le_mul h4M hξ6_max (by positivity) (by norm_num)).trans (by norm_num [pertXiMax_def])
      have hD_term : (4000000 * α * |ξ| ^ 6) * D ≤ (1 / 10000000) * D :=
        mul_le_mul_of_nonneg_right hsmall hD_nonneg
      linarith
    rw [show (gC θ₁ - gC θ₂) s =
        (unpertG0 n ξ (unpertEjection n ξ 0 s) (W θ₁ s) -
          unpertG0 n ξ (unpertEjection n ξ 0 s) (W θ₂ s)) +
        (phaseRot (-θ₁) (G1 θ₁ s) - phaseRot (-θ₂) (G1 θ₂ s)) by simp only [gC, Pi.sub_apply]; abel]
    exact (weightedStateNorm_add_le n _ _).trans (by linarith)
  have hduh : D ≤ 64 * (2 * Real.pi) * weightedSupNorm n (2 * Real.pi) (gC θ₁ - gC θ₂) := by
    dsimp only [D]; rw [weightedSupNorm_congr_on n (2 * Real.pi) heq_diff]
    exact weightedSupNorm_unpertDuhamel_le_sixty_four hn hξ12 0 (by positivity) le_rfl
      ((hgC_cont θ₁).sub (hgC_cont θ₂))
  have h512 : 64 * (2 * Real.pi) ≤ 512 := by linarith [Real.pi_lt_four]
  have hD_ineq : D ≤ 512 * ((1 / 2000) * D + 12080000 * α * |ξ| ^ 6 * |θ₁ - θ₂|) :=
    hduh.trans (mul_le_mul h512 hg_diff_le (weightedSupNorm_nonneg _ _ _) (by norm_num))
  have hnonneg_rhs : 0 ≤ α * |ξ| ^ 6 * |θ₁ - θ₂| := by positivity
  rw [pertCorotAngleLip_def]; linarith

/-- Uniform `θ₀`-Lipschitz bound on the co-rotating RTBP fixed-point remainder
`corotPertFixedPointRTBP` in `weightedSupNorm n (2π)`, with zero extra `n` factor. -/
theorem weightedSupNorm_pertFixedPointRTBP_corot_sub_angle_le {μ : ℝ} {n : ℕ}
    (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₁ θ₂ : ℝ) :
    weightedSupNorm n (2 * Real.pi)
        (corotPertFixedPointRTBP μ n ξ θ₁ - corotPertFixedPointRTBP μ n ξ θ₂) ≤
      pertCorotAngleLip * μ * |ξ| ^ 6 * |θ₁ - θ₂| := by
  have hξ5 : |ξ| ≤ 1 / 5 := hξ.trans pertXiMax_le_inv_five
  have hU_half : ∀ θ, weightedSupNorm n (2 * Real.pi) (pertFixedPointRTBP μ n ξ θ) ≤ 1 / 2 :=
    fun θ ↦ by
      have hξ6 : ξ ^ 6 ≤ pertXiMax ^ 6 := by
        rw [← abs_pow_six_eq']; exact pow_le_pow_left₀ (abs_nonneg ξ) hξ 6
      have h2M : 2 * pertM1 * μ ≤ 2 * pertM1 := by
        rw [pertM1_def]; exact mul_le_of_le_one_right (by norm_num) hμ.2.le
      exact (weightedSupNorm_pertFixedPointRTBP_le hμ hn hξ θ).trans
        ((mul_le_mul h2M hξ6 (by positivity) (by rw [pertM1_def]; norm_num)).trans
          (by norm_num [pertM1_def, pertXiMax_def]))
  refine corot_sub_angle_le_aux hn hμ.1.le hμ.2.le hξ θ₁ θ₂
    (G1 := fun θ s ↦ pertG1RTBP μ n ξ θ s (pertFixedPointRTBP μ n ξ θ s))
    (fun θ ↦ by
      rw [funext (corotPertFixedPointRTBP_def μ n ξ θ)]
      exact continuousOn_phaseRot_comp (-θ) (continuousOn_pertFixedPointRTBP μ n ξ θ))
    (fun θ ↦ by
      rw [funext (corotPertFixedPointRTBP_def μ n ξ θ)]
      exact (weightedSupNorm_phaseRot_comp_le n (-θ) (continuousOn_pertFixedPointRTBP μ n ξ θ)
        (by rw [pertM1_def]; positivity [hμ.1.le])
        (weightedSupNorm_pertFixedPointRTBP_le hμ hn hξ θ)).trans_eq (by ring))
    (fun θ ↦ continuousOn_pertG1RTBP_comp hμ hn hξ5 θ
      (continuousOn_pertFixedPointRTBP μ n ξ θ) (hU_half θ))
    (fun θ T hT ↦ ?_)
    (fun θ s ↦ ⟨pertG1RTBP_apply_zero _ _ _ _ _ _, pertG1RTBP_apply_one _ _ _ _ _ _⟩)
    (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · have hg := continuousOn_pertGRTBP_comp hμ hn hξ5 θ
      (continuousOn_pertFixedPointRTBP μ n ξ θ) (hU_half θ)
    rw [corotPertFixedPointRTBP_def, ← pertFixedPointRTBP_fixed hμ hn hξ θ hT, pertOpHRTBP_def,
      unpertDuhamel_phaseRot n ξ θ hg hT]
    refine unpertDuhamel_congr_on n ξ 0 (fun s _ ↦ ?_) hT
    rw [pertGRTBP_def, phaseRot_add_vec, unpertEjection_eq_phaseRot n ξ θ s]
    have hUrot : pertFixedPointRTBP μ n ξ θ s =
        phaseRot θ (corotPertFixedPointRTBP μ n ξ θ s) := by
      rw [corotPertFixedPointRTBP_def, phaseRot_cancel_neg]
    conv_lhs => rw [hUrot]
    rw [unpertG0_phaseRot, phaseRot_neg_cancel, ← hUrot]
  · have hd := (fullEjectionRTBP_norm_sq_le_two hμ hn hξ θ₁ hs).trans (by norm_num : (2 : ℝ) ≤ 4)
    have hb : ∀ i : Fin 4, |pertG1RTBP μ n ξ θ₁ s (pertFixedPointRTBP μ n ξ θ₁ s) i| ≤
        20000 * μ * |ξ| ^ 6 := fun i ↦ by
      rw [pertG1RTBP_apply, abs_mul, abs_of_pos hμ.1]
      have hsc := abs_scaledF1_le hμ hn hd hξ5 i
      simp only [fullEjectionRTBP_def, Pi.add_apply] at hsc
      exact (mul_le_mul_of_nonneg_left hsc hμ.1.le).trans_eq (by ring)
    exact ⟨hb 2, hb 3⟩
  · have hZ : ∀ θ, unpertEjection n ξ θ s + pertFixedPointRTBP μ n ξ θ s =
        phaseRot θ (unpertEjection n ξ 0 s + corotPertFixedPointRTBP μ n ξ θ s) := fun θ ↦ by
      rw [unpertEjection_eq_phaseRot n ξ θ s, corotPertFixedPointRTBP_def,
        phaseRot_add_vec, phaseRot_cancel_neg]
    have hZ0 := fun θ ↦ congr_fun (hZ θ) 0; have hZ1 := fun θ ↦ congr_fun (hZ θ) 1
    simp only [Pi.add_apply] at hZ0 hZ1
    have hd1 := (fullEjectionRTBP_norm_sq_le_two hμ hn hξ θ₁ hs).trans (by norm_num : (2 : ℝ) ≤ 4)
    have hd2 := (fullEjectionRTBP_norm_sq_le_two hμ hn hξ θ₂ hs).trans (by norm_num : (2 : ℝ) ≤ 4)
    simp only [fullEjectionRTBP_def] at hd1 hd2
    have hsc2 := abs_scaledF1_sub_scaledF1_le hμ hn hd1 hd2 hξ5 2
    have hsc3 := abs_scaledF1_sub_scaledF1_le hμ hn hd1 hd2 hξ5 3
    simp only [Pi.add_apply] at hsc2 hsc3
    rw [hZ0 θ₁, hZ1 θ₁, hZ0 θ₂, hZ1 θ₂] at hsc2 hsc3
    refine ⟨?_, ?_⟩
    · rw [Pi.sub_apply, pertG1RTBP_apply, pertG1RTBP_apply, hZ0 θ₁, hZ1 θ₁, hZ0 θ₂, hZ1 θ₂,
        ← mul_sub, abs_mul, abs_of_pos hμ.1]
      exact (mul_le_mul_of_nonneg_left hsc2 hμ.1.le).trans_eq (by ring)
    · rw [Pi.sub_apply, pertG1RTBP_apply, pertG1RTBP_apply, hZ0 θ₁, hZ1 θ₁, hZ0 θ₂, hZ1 θ₂,
        ← mul_sub, abs_mul, abs_of_pos hμ.1]
      exact (mul_le_mul_of_nonneg_left hsc3 hμ.1.le).trans_eq (by ring)

/-- Uniform `θ₀`-Lipschitz bound on the co-rotating Hill fixed-point remainder
`corotPertFixedPointHill` in `weightedSupNorm n (2π)`, with zero extra `n` factor. -/
theorem weightedSupNorm_pertFixedPointHill_corot_sub_angle_le {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₁ θ₂ : ℝ) :
    weightedSupNorm n (2 * Real.pi)
        (corotPertFixedPointHill n ξ θ₁ - corotPertFixedPointHill n ξ θ₂) ≤
      pertCorotAngleLip * |ξ| ^ 6 * |θ₁ - θ₂| := by
  have h1 := corot_sub_angle_le_aux hn zero_le_one le_rfl hξ θ₁ θ₂
    (W := corotPertFixedPointHill n ξ)
    (G1 := fun θ s ↦ pertG1Hill n ξ θ s (pertFixedPointHill n ξ θ s))
    (fun θ ↦ by
      rw [funext (corotPertFixedPointHill_def n ξ θ)]
      exact continuousOn_phaseRot_comp (-θ) (continuousOn_pertFixedPointHill n ξ θ))
    (fun θ ↦ by
      rw [funext (corotPertFixedPointHill_def n ξ θ)]
      exact (weightedSupNorm_phaseRot_comp_le n (-θ) (continuousOn_pertFixedPointHill n ξ θ)
        (by rw [pertM1_def]; positivity)
        (weightedSupNorm_pertFixedPointHill_le hn hξ θ)).trans_eq (by ring))
    (fun θ ↦ continuousOn_pertG1Hill_comp n ξ θ (continuousOn_pertFixedPointHill n ξ θ))
    (fun θ T hT ↦ ?_)
    (fun θ s ↦ ⟨pertG1Hill_apply_zero _ _ _ _ _, pertG1Hill_apply_one _ _ _ _ _⟩)
    (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · simpa only [mul_one] using h1
  · have hg := continuousOn_pertGHill_comp n ξ θ (continuousOn_pertFixedPointHill n ξ θ)
    rw [corotPertFixedPointHill_def, ← pertFixedPointHill_fixed hn hξ θ hT, pertOpHHill_def,
      unpertDuhamel_phaseRot n ξ θ hg hT]
    refine unpertDuhamel_congr_on n ξ 0 (fun s _ ↦ ?_) hT
    rw [pertGHill_def, phaseRot_add_vec, unpertEjection_eq_phaseRot n ξ θ s]
    have hUrot : pertFixedPointHill n ξ θ s =
        phaseRot θ (corotPertFixedPointHill n ξ θ s) := by
      rw [corotPertFixedPointHill_def, phaseRot_cancel_neg]
    conv_lhs => rw [hUrot]
    rw [unpertG0_phaseRot, phaseRot_neg_cancel, ← hUrot]
  · have hd := (fullEjectionHill_norm_sq_le_two hn hξ θ₁ hs).trans (by norm_num : (2 : ℝ) ≤ 4)
    simp only [fullEjectionHill_def, Pi.add_apply] at hd
    have hb : ∀ i : Fin 4, |pertG1Hill n ξ θ₁ s (pertFixedPointHill n ξ θ₁ s) i| ≤
        20000 * 1 * |ξ| ^ 6 := fun i ↦ by
      rw [pertG1Hill_apply]
      exact (abs_leadF1_le hd i).trans (by nlinarith [pow_nonneg (abs_nonneg ξ) 6])
    exact ⟨hb 2, hb 3⟩
  · have hZ : ∀ θ, unpertEjection n ξ θ s + pertFixedPointHill n ξ θ s =
        phaseRot θ (unpertEjection n ξ 0 s + corotPertFixedPointHill n ξ θ s) := fun θ ↦ by
      rw [unpertEjection_eq_phaseRot n ξ θ s, corotPertFixedPointHill_def,
        phaseRot_add_vec, phaseRot_cancel_neg]
    have hZ0 := fun θ ↦ congr_fun (hZ θ) 0; have hZ1 := fun θ ↦ congr_fun (hZ θ) 1
    simp only [Pi.add_apply] at hZ0 hZ1
    have hd1 := (fullEjectionHill_norm_sq_le_two hn hξ θ₁ hs).trans (by norm_num : (2 : ℝ) ≤ 4)
    have hd2 := (fullEjectionHill_norm_sq_le_two hn hξ θ₂ hs).trans (by norm_num : (2 : ℝ) ≤ 4)
    simp only [fullEjectionHill_def] at hd1 hd2
    have hsc2 := abs_leadF1_sub_leadF1_le (ξ := ξ) hd1 hd2 2
    have hsc3 := abs_leadF1_sub_leadF1_le (ξ := ξ) hd1 hd2 3
    simp only [Pi.add_apply] at hsc2 hsc3
    rw [hZ0 θ₁, hZ1 θ₁, hZ0 θ₂, hZ1 θ₂] at hsc2 hsc3
    refine ⟨?_, ?_⟩ <;> rw [Pi.sub_apply, pertG1Hill_apply, pertG1Hill_apply,
      hZ0 θ₁, hZ1 θ₁, hZ0 θ₂, hZ1 θ₂, mul_one]
    · exact hsc2
    · exact hsc3

private lemma lab_sub_angle_le_of_corot (n : ℕ) {α ξ : ℝ} (hα : 0 ≤ α) (θ₁ θ₂ : ℝ)
    {U W : ℝ → ℝ → (Fin 4 → ℝ)}
    (hW_def : ∀ θ T, W θ T = phaseRot (-θ) (U θ T))
    (hU_cont : ∀ θ, ContinuousOn (U θ) (Set.Icc 0 (2 * Real.pi)))
    (hU_norm : ∀ θ, weightedSupNorm n (2 * Real.pi) (U θ) ≤ 2 * pertM1 * α * ξ ^ 6)
    (hcorot : weightedSupNorm n (2 * Real.pi) (W θ₁ - W θ₂) ≤
      pertCorotAngleLip * α * |ξ| ^ 6 * |θ₁ - θ₂|) :
    weightedSupNorm n (2 * Real.pi) (U θ₁ - U θ₂) ≤
      pertAngleLip * α * |ξ| ^ 6 * |θ₁ - θ₂| := by
  have hW_cont : ∀ θ, ContinuousOn (W θ) (Set.Icc 0 (2 * Real.pi)) := fun θ ↦ by
    rw [funext (hW_def θ)]; exact continuousOn_phaseRot_comp (-θ) (hU_cont θ)
  refine weightedSupNorm_le_of_forall n (by rw [pertAngleLip_def]; positivity) _ fun T hT ↦ ?_
  have hsplit : U θ₁ T - U θ₂ T =
      (phaseRot θ₁ (W θ₁ T) - phaseRot θ₂ (W θ₁ T)) + phaseRot θ₂ (W θ₁ T - W θ₂ T) := by
    rw [hW_def θ₁ T, hW_def θ₂ T, phaseRot_sub_vec, phaseRot_cancel_neg, phaseRot_cancel_neg]; abel
  rw [Pi.sub_apply, hsplit]
  have hW₁_pt : weightedStateNorm n (W θ₁ T) ≤ 4 * pertM1 * α * |ξ| ^ 6 := by
    rw [abs_pow_six_eq', hW_def θ₁ T]
    exact (weightedStateNorm_phaseRot_le n (-θ₁) _).trans <|
      (mul_le_mul_of_nonneg_left
        ((weightedStateNorm_le_weightedSupNorm n (hU_cont θ₁) hT).trans (hU_norm θ₁))
        (by norm_num)).trans_eq (by ring)
  have hp1 : weightedStateNorm n (phaseRot θ₁ (W θ₁ T) - phaseRot θ₂ (W θ₁ T)) ≤
      8 * pertM1 * α * |ξ| ^ 6 * |θ₁ - θ₂| :=
    (weightedStateNorm_phaseRot_sub_angle_le n θ₁ θ₂ (W θ₁ T)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW₁_pt (by norm_num))
        (abs_nonneg _)).trans_eq (by ring))
  have hp2 : weightedStateNorm n (phaseRot θ₂ (W θ₁ T - W θ₂ T)) ≤
      2 * pertCorotAngleLip * α * |ξ| ^ 6 * |θ₁ - θ₂| :=
    (weightedStateNorm_phaseRot_le n θ₂ (W θ₁ T - W θ₂ T)).trans
      ((mul_le_mul_of_nonneg_left
        ((weightedStateNorm_le_weightedSupNorm n ((hW_cont θ₁).sub (hW_cont θ₂)) hT).trans hcorot)
        (by norm_num)).trans_eq (by ring))
  have hnonneg : 0 ≤ α * |ξ| ^ 6 * |θ₁ - θ₂| := by positivity
  rw [pertAngleLip_def]; rw [pertM1_def] at hp1; rw [pertCorotAngleLip_def] at hp2
  exact (weightedStateNorm_add_le n _ _).trans (by linarith)

/-- Uniform `θ₀`-Lipschitz bound on `pertFixedPointRTBP` in `weightedSupNorm n (2π)` with
zero extra factor of `n`. -/
theorem weightedSupNorm_pertFixedPointRTBP_sub_angle_le {μ : ℝ} {n : ℕ}
    (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₁ θ₂ : ℝ) :
    weightedSupNorm n (2 * Real.pi)
        (pertFixedPointRTBP μ n ξ θ₁ - pertFixedPointRTBP μ n ξ θ₂) ≤
      pertAngleLip * μ * |ξ| ^ 6 * |θ₁ - θ₂| :=
  lab_sub_angle_le_of_corot n hμ.1.le θ₁ θ₂ (corotPertFixedPointRTBP_def μ n ξ)
    (continuousOn_pertFixedPointRTBP μ n ξ) (weightedSupNorm_pertFixedPointRTBP_le hμ hn hξ)
    (weightedSupNorm_pertFixedPointRTBP_corot_sub_angle_le hμ hn hξ θ₁ θ₂)

/-- Uniform `θ₀`-Lipschitz bound on `pertFixedPointHill` in `weightedSupNorm n (2π)` with
zero extra factor of `n`. -/
theorem weightedSupNorm_pertFixedPointHill_sub_angle_le {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₁ θ₂ : ℝ) :
    weightedSupNorm n (2 * Real.pi)
        (pertFixedPointHill n ξ θ₁ - pertFixedPointHill n ξ θ₂) ≤
      pertAngleLip * |ξ| ^ 6 * |θ₁ - θ₂| := by
  have h := lab_sub_angle_le_of_corot n (α := 1) zero_le_one θ₁ θ₂
    (corotPertFixedPointHill_def n ξ) (continuousOn_pertFixedPointHill n ξ)
    (fun θ ↦ by simpa only [mul_one] using weightedSupNorm_pertFixedPointHill_le hn hξ θ)
    (by simpa only [mul_one] using
      weightedSupNorm_pertFixedPointHill_corot_sub_angle_le hn hξ θ₁ θ₂)
  simpa only [mul_one] using h

/-! ### 3. Repaired Lemma 5 and machine-checked counterexample -/

/-- Order-`6` first position coefficient `U₆^e(π)` in Lemma 5 (`main.tex:1526`). -/
def pertCoeffU6 (μ : ℝ) (n : ℕ) (θ₀ : ℝ) : ℝ :=
  -15 * (-1 : ℝ) ^ n * μ * Real.pi * Real.cos θ₀ * (2 * Real.cos θ₀ ^ 4 - 1) / (2 * (n : ℝ))
/-- Definitional expansion of `pertCoeffU6`. -/
theorem pertCoeffU6_def (μ : ℝ) (n : ℕ) (θ₀ : ℝ) :
    pertCoeffU6 μ n θ₀ = -15 * (-1 : ℝ) ^ n * μ * Real.pi * Real.cos θ₀ *
      (2 * Real.cos θ₀ ^ 4 - 1) / (2 * (n : ℝ)) := by rfl

/-- Order-`6` second position coefficient `V₆^e(π)` in Lemma 5 (`main.tex:1528`). -/
def pertCoeffV6 (μ : ℝ) (n : ℕ) (θ₀ : ℝ) : ℝ :=
  -15 * (-1 : ℝ) ^ n * μ * Real.pi * Real.sin θ₀ * (2 * Real.sin θ₀ ^ 4 - 1) / (2 * (n : ℝ))
/-- Definitional expansion of `pertCoeffV6`. -/
theorem pertCoeffV6_def (μ : ℝ) (n : ℕ) (θ₀ : ℝ) :
    pertCoeffV6 μ n θ₀ = -15 * (-1 : ℝ) ^ n * μ * Real.pi * Real.sin θ₀ *
      (2 * Real.sin θ₀ ^ 4 - 1) / (2 * (n : ℝ)) := by rfl

private lemma integral_sin_pow_six_nat_mul_pi (k : ℕ) :
    (∫ σ in (0 : ℝ)..((k : ℝ) * Real.pi), Real.sin σ ^ 6) = (k : ℝ) * (5 * Real.pi / 16) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hf : Continuous (fun σ : ℝ ↦ Real.sin σ ^ 6) := by fun_prop
    rw [Nat.cast_succ, add_mul, one_mul,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 ((k : ℝ) * Real.pi))
        (hf.intervalIntegrable (μ := MeasureTheory.volume)
          ((k : ℝ) * Real.pi) ((k : ℝ) * Real.pi + Real.pi)), ih]
    have hshift := (intervalIntegral.integral_comp_add_right
      (f := fun σ ↦ Real.sin σ ^ 6) (a := (0 : ℝ)) (b := Real.pi) ((k : ℝ) * Real.pi)).symm
    rw [zero_add, add_comm Real.pi] at hshift
    have hper : ∀ σ : ℝ, Real.sin (σ + (k : ℝ) * Real.pi) ^ 6 = Real.sin σ ^ 6 := fun σ ↦ by
      rw [Real.sin_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, mul_zero, add_zero, mul_pow,
        ← pow_mul, mul_comm k 6, pow_mul]; norm_num
    rw [hshift, intervalIntegral.integral_congr fun σ _ ↦ hper σ, integral_sin_pow_six]; ring

/-- Multi-arch integral `∫ s in 0..π, sin (n * s) ^ 6 = 5 * π / 16` for all `1 ≤ n`. -/
theorem integral_sin_nat_mul_pow_six {n : ℕ} (hn : 1 ≤ n) :
    (∫ s in (0 : ℝ)..Real.pi, Real.sin ((n : ℝ) * s) ^ 6) = 5 * Real.pi / 16 := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_of_ne_zero (by omega) |>.ne'
  rw [intervalIntegral.integral_comp_mul_left (f := fun σ ↦ Real.sin σ ^ 6) hn_ne,
    mul_zero, smul_eq_mul, integral_sin_pow_six_nat_mul_pi n, inv_mul_cancel_left₀ hn_ne]

/-- Exact vanishing `∫ s in 0..π, cos (n * s) * sin (n * s) ^ 5 = 0` for all `1 ≤ n`. -/
theorem integral_cos_mul_sin_pow_five {n : ℕ} (hn : 1 ≤ n) :
    (∫ s in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * s) * Real.sin ((n : ℝ) * s) ^ 5) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_of_ne_zero (by omega) |>.ne'
  let F : ℝ → ℝ := fun s ↦ Real.sin ((n : ℝ) * s) ^ 6 / (6 * (n : ℝ))
  have hd : ∀ s : ℝ, HasDerivAt F (Real.cos ((n : ℝ) * s) * Real.sin ((n : ℝ) * s) ^ 5) s :=
    fun s ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t) (n : ℝ) s := by
        simpa using (hasDerivAt_id' s).const_mul (n : ℝ)
      convert (hlin.sin.pow 6).div_const (6 * (n : ℝ)) using 1; field_simp [hn_ne]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((by fun_prop : Continuous _).intervalIntegrable (μ := MeasureTheory.volume) 0 Real.pi)]
  simp [F, Real.sin_nat_mul_pi]

/-- Explicit error constant `3.5 × 10⁹` for Lemma 5. -/
def pertLemma5Const : ℝ := 3500000000
/-- Definitional value of `pertLemma5Const`. -/
theorem pertLemma5Const_def : pertLemma5Const = 3500000000 := by rfl
/-- Strict positivity of `pertLemma5Const`. -/
theorem pertLemma5Const_pos : 0 < pertLemma5Const := by norm_num [pertLemma5Const_def]

/-- Explicit error constant `5 × 10¹⁰` for `fullEjectionRTBP` and `fullEjectionHill` at `T = π`. -/
def pertFullPiConst : ℝ := 50000000000
/-- Definitional value of `pertFullPiConst`. -/
theorem pertFullPiConst_def : pertFullPiConst = 50000000000 := by rfl
/-- Strict positivity of `pertFullPiConst`. -/
theorem pertFullPiConst_pos : 0 < pertFullPiConst := by norm_num [pertFullPiConst_def]

private def modelLeadF1 (n : ℕ) (ξ θ₀ s : ℝ) : Fin 4 → ℝ :=
  leadF1 ξ (Real.cos θ₀ * Real.sin ((n : ℝ) * s)) (Real.sin θ₀ * Real.sin ((n : ℝ) * s))
private lemma model_coord_sq_le_four (n : ℕ) (θ₀ s : ℝ) :
    (Real.cos θ₀ * Real.sin ((n : ℝ) * s)) ^ 2 +
      (Real.sin θ₀ * Real.sin ((n : ℝ) * s)) ^ 2 ≤ 4 := by
  have hsq : (Real.cos θ₀ * Real.sin ((n : ℝ) * s)) ^ 2 +
      (Real.sin θ₀ * Real.sin ((n : ℝ) * s)) ^ 2 = Real.sin ((n : ℝ) * s) ^ 2 := by
    linear_combination Real.sin ((n : ℝ) * s) ^ 2 * Real.cos_sq_add_sin_sq θ₀
  rw [hsq]; exact (Real.sin_sq_le_one _).trans (by norm_num)
private lemma modelLeadF1_two (n : ℕ) (ξ θ₀ s : ℝ) :
    modelLeadF1 n ξ θ₀ s 2 =
      24 * Real.cos θ₀ * (2 * Real.cos θ₀ ^ 4 - 1) * Real.sin ((n : ℝ) * s) ^ 5 * ξ ^ 6 := by
  dsimp only [modelLeadF1]; rw [leadF1_apply_two]
  linear_combination -24 * Real.cos θ₀ * Real.sin ((n : ℝ) * s) ^ 5 * ξ ^ 6 *
    (1 + Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) * Real.cos_sq_add_sin_sq θ₀
private lemma modelLeadF1_three (n : ℕ) (ξ θ₀ s : ℝ) :
    modelLeadF1 n ξ θ₀ s 3 =
      24 * Real.sin θ₀ * (2 * Real.sin θ₀ ^ 4 - 1) * Real.sin ((n : ℝ) * s) ^ 5 * ξ ^ 6 := by
  dsimp only [modelLeadF1]; rw [leadF1_apply_three]
  linear_combination -24 * Real.sin θ₀ * Real.sin ((n : ℝ) * s) ^ 5 * ξ ^ 6 *
    (1 + Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) * Real.cos_sq_add_sin_sq θ₀
private lemma continuous_modelLeadF1 (n : ℕ) (ξ θ₀ : ℝ) : Continuous (modelLeadF1 n ξ θ₀) := by
  rw [continuous_pi_iff]; intro i; fin_cases i
  · simpa only [Fin.zero_eta, modelLeadF1, leadF1_apply_zero] using continuous_const
  · simpa only [Fin.mk_one, modelLeadF1, leadF1_apply_one] using continuous_const
  · change Continuous (fun s ↦ modelLeadF1 n ξ θ₀ s 2); simp_rw [modelLeadF1_two]; fun_prop
  · change Continuous (fun s ↦ modelLeadF1 n ξ θ₀ s 3); simp_rw [modelLeadF1_three]; fun_prop
private lemma harmonicFundMat_pi_mulVec (n : ℕ) (v : Fin 4 → ℝ) :
    harmonicFundMat n Real.pi *ᵥ v = (-1 : ℝ) ^ n • v := by
  ext i; rw [harmonicFundMat_def]; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
private lemma harmonic_model_duhamel_pi {n : ℕ} (hn : 1 ≤ n) (ξ θ₀ : ℝ) :
    harmonicFundMat n Real.pi *ᵥ
      (fun j ↦ ∫ s in (0 : ℝ)..Real.pi, (harmonicFundMatInv n s *ᵥ modelLeadF1 n ξ θ₀ s) j) =
      ![pertCoeffU6 1 n θ₀ * ξ ^ 6, pertCoeffV6 1 n θ₀ * ξ ^ 6, 0, 0] := by
  have hm0 : ∀ s, modelLeadF1 n ξ θ₀ s 0 = 0 := fun _ ↦ leadF1_apply_zero _ _ _
  have hm1 : ∀ s, modelLeadF1 n ξ θ₀ s 1 = 0 := fun _ ↦ leadF1_apply_one _ _ _
  rw [harmonicFundMat_pi_mulVec]; ext i; fin_cases i
  · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, pertCoeffU6_def]
    have hint : ∀ s : ℝ, (harmonicFundMatInv n s *ᵥ modelLeadF1 n ξ θ₀ s) 0 =
        (-24 * Real.cos θ₀ * (2 * Real.cos θ₀ ^ 4 - 1) * ξ ^ 6 / (n : ℝ)) *
          Real.sin ((n : ℝ) * s) ^ 6 := fun s ↦ by
      rw [harmonicFundMatInv_def]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hm0, hm1,
        modelLeadF1_two]; ring
    simp_rw [hint, intervalIntegral.integral_const_mul, integral_sin_nat_mul_pow_six hn]; ring
  · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero, pertCoeffV6_def]
    have hint : ∀ s : ℝ, (harmonicFundMatInv n s *ᵥ modelLeadF1 n ξ θ₀ s) 1 =
        (-24 * Real.sin θ₀ * (2 * Real.sin θ₀ ^ 4 - 1) * ξ ^ 6 / (n : ℝ)) *
          Real.sin ((n : ℝ) * s) ^ 6 := fun s ↦ by
      rw [harmonicFundMatInv_def]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hm0, hm1,
        modelLeadF1_three]; ring
    simp_rw [hint, intervalIntegral.integral_const_mul, integral_sin_nat_mul_pow_six hn]; ring
  · simp only [Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
    have hint : ∀ s : ℝ, (harmonicFundMatInv n s *ᵥ modelLeadF1 n ξ θ₀ s) 2 =
        (24 * Real.cos θ₀ * (2 * Real.cos θ₀ ^ 4 - 1) * ξ ^ 6) *
          (Real.cos ((n : ℝ) * s) * Real.sin ((n : ℝ) * s) ^ 5) := fun s ↦ by
      rw [harmonicFundMatInv_def]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hm0, hm1,
        modelLeadF1_two]; ring
    simp_rw [hint, intervalIntegral.integral_const_mul, integral_cos_mul_sin_pow_five hn]; ring
  · simp only [Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
    have hint : ∀ s : ℝ, (harmonicFundMatInv n s *ᵥ modelLeadF1 n ξ θ₀ s) 3 =
        (24 * Real.sin θ₀ * (2 * Real.sin θ₀ ^ 4 - 1) * ξ ^ 6) *
          (Real.cos ((n : ℝ) * s) * Real.sin ((n : ℝ) * s) ^ 5) := fun s ↦ by
      rw [harmonicFundMatInv_def]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hm0, hm1,
        modelLeadF1_three]; ring
    simp_rw [hint, intervalIntegral.integral_const_mul, integral_cos_mul_sin_pow_five hn]; ring
private lemma weightedStateNorm_intervalIntegral_pi_le (n : ℕ) {F : ℝ → (Fin 4 → ℝ)}
    (hF_cont : ∀ j : Fin 4, ContinuousOn (fun s ↦ F s j) (Set.Icc 0 Real.pi))
    {M : ℝ} (hM : 0 ≤ M) (hle : ∀ s ∈ Set.Icc 0 Real.pi, weightedStateNorm n (F s) ≤ M) :
    weightedStateNorm n (fun j ↦ ∫ s in (0 : ℝ)..Real.pi, F s j) ≤ 4 * M := by
  have hpi0 : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hint_abs : ∀ j : Fin 4,
      IntervalIntegrable (fun s ↦ |F s j|) MeasureTheory.volume 0 Real.pi :=
    fun j ↦ (hF_cont j).abs.intervalIntegrable_of_Icc hpi0
  have hint_comp : ∀ j : Fin 4,
      |(∫ s in (0 : ℝ)..Real.pi, F s j)| ≤ ∫ s in (0 : ℝ)..Real.pi, |F s j| :=
    fun j ↦ intervalIntegral.abs_integral_le_integral_abs hpi0
  have hcomb : (n : ℝ) * (∫ s in (0 : ℝ)..Real.pi, |F s 0|) +
      (n : ℝ) * (∫ s in (0 : ℝ)..Real.pi, |F s 1|) +
      (∫ s in (0 : ℝ)..Real.pi, |F s 2|) + (∫ s in (0 : ℝ)..Real.pi, |F s 3|) =
      ∫ s in (0 : ℝ)..Real.pi, ((n : ℝ) * |F s 0| + (n : ℝ) * |F s 1| + |F s 2| + |F s 3|) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hint_abs 0).const_mul _) ((hint_abs 1).const_mul _),
      ← intervalIntegral.integral_add
        (((hint_abs 0).const_mul _).add ((hint_abs 1).const_mul _)) (hint_abs 2),
      ← intervalIntegral.integral_add
        ((((hint_abs 0).const_mul _).add ((hint_abs 1).const_mul _)).add (hint_abs 2)) (hint_abs 3)]
  have hsum_int : IntervalIntegrable
      (fun s ↦ (n : ℝ) * |F s 0| + (n : ℝ) * |F s 1| + |F s 2| + |F s 3|)
      MeasureTheory.volume 0 Real.pi :=
    ((((hint_abs 0).const_mul _).add ((hint_abs 1).const_mul _)).add (hint_abs 2)).add (hint_abs 3)
  have hle' : ∀ s ∈ Set.Icc 0 Real.pi,
      (n : ℝ) * |F s 0| + (n : ℝ) * |F s 1| + |F s 2| + |F s 3| ≤ M := fun s hs ↦ by
    simpa only [weightedStateNorm_def] using hle s hs
  have hmono := intervalIntegral.integral_mono_on hpi0 hsum_int intervalIntegrable_const hle'
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  have h0 := mul_le_mul_of_nonneg_left (hint_comp 0) (Nat.cast_nonneg n)
  have h1 := mul_le_mul_of_nonneg_left (hint_comp 1) (Nat.cast_nonneg n)
  have h2 := hint_comp 2; have h3 := hint_comp 3
  have hpiM : Real.pi * M ≤ 4 * M := mul_le_mul_of_nonneg_right Real.pi_lt_four.le hM
  rw [weightedStateNorm_def]; linarith
private lemma weightedStateNorm_unpertDuhamel_pi_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ}
    (hξ12 : |ξ| ≤ 1 / 12) (θ₀ : ℝ) {g : ℝ → (Fin 4 → ℝ)}
    (hg : ContinuousOn g (Set.Icc 0 Real.pi)) {B : ℝ}
    (hB : weightedSupNorm n Real.pi g ≤ B) :
    weightedStateNorm n (unpertDuhamel n ξ θ₀ g Real.pi) ≤ 256 * B := by
  have hduh := weightedSupNorm_unpertDuhamel_le_sixty_four hn hξ12 θ₀ Real.pi_pos.le
    (by linarith [Real.pi_pos]) hg
  have hpt := (weightedStateNorm_le_weightedSupNorm n
    (continuousOn_unpertDuhamel n ξ θ₀ Real.pi_pos.le hg) ⟨Real.pi_pos.le, le_rfl⟩).trans hduh
  have h256 : 64 * Real.pi ≤ 256 := by linarith [Real.pi_lt_four]
  exact hpt.trans (mul_le_mul h256 hB (weightedSupNorm_nonneg _ _ _) (by norm_num))

private lemma weightedStateNorm_pertOpHHill_zero_pi_sub_le_tight {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    weightedStateNorm n
        (pertOpHHill n ξ θ₀ 0 Real.pi -
          ![pertCoeffU6 1 n θ₀ * ξ ^ 6, pertCoeffV6 1 n θ₀ * ξ ^ 6, 0, 0]) ≤
      3100000000 * |ξ| ^ 8 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hξ12 : |ξ| ≤ 1 / 12 := hξ.trans pertXiMax_le_inv_twelve
  have hξ5 : |ξ| ≤ 1 / 5 := hξ.trans pertXiMax_le_inv_five
  have hξ1 : |ξ| ≤ 1 := hξ.trans (by norm_num [pertXiMax_def])
  have hξ9_le_8 : |ξ| ^ 9 ≤ |ξ| ^ 8 := by
    calc |ξ| ^ 9 = |ξ| * |ξ| ^ 8 := by ring
      _ ≤ 1 * |ξ| ^ 8 := mul_le_mul_of_nonneg_right hξ1 (by positivity)
      _ = |ξ| ^ 8 := one_mul _
  have hpi_mem : Real.pi ∈ Set.Icc 0 Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
  have hpi_2pi : Real.pi ∈ Set.Icc 0 (2 * Real.pi) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  set L_ex : ℝ → (Fin 4 → ℝ) := fun s ↦ pertGHill n ξ θ₀ s ((0 : ℝ → Fin 4 → ℝ) s)
  set L_0 : ℝ → (Fin 4 → ℝ) := modelLeadF1 n ξ θ₀
  have hL_ex_cont : ContinuousOn L_ex (Set.Icc 0 Real.pi) :=
    continuousOn_pertGHill_comp n ξ θ₀ (U := 0) continuousOn_const
  have hL_0_cont : ContinuousOn L_0 (Set.Icc 0 Real.pi) :=
    (continuous_modelLeadF1 n ξ θ₀).continuousOn
  have hstep1 : weightedStateNorm n
      (unpertDuhamel n ξ θ₀ L_ex Real.pi - unpertDuhamel n ξ θ₀ L_0 Real.pi) ≤
      2560000000 * |ξ| ^ 8 := by
    rw [unpertDuhamel_sub n ξ θ₀ hL_ex_cont hL_0_cont hpi_mem]
    have hdiff_sup : weightedSupNorm n Real.pi (L_ex - L_0) ≤ 10000000 * |ξ| ^ 8 := by
      refine weightedSupNorm_le_of_forall n (by positivity) _ fun s hs ↦ ?_
      have hφ : |ejectionRotHalf n ξ s| ≤ 5 * |ξ| ^ 3 := by
        rw [ejectionRotHalf_def, abs_mul, abs_pow]
        have hcs : |Real.cos ((n : ℝ) * s) * Real.sin ((n : ℝ) * s) / (n : ℝ)| ≤ 1 := by
          rw [abs_div, abs_mul, abs_of_pos hn_pos]
          exact (div_le_one hn_pos).mpr
            (((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
              (Real.abs_cos_le_one _)).trans hn1)
        have hs_abs : |s| ≤ 4 := by rw [abs_of_nonneg hs.1]; linarith [hs.2, Real.pi_lt_four]
        exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith)) (by positivity)
      have hcoord : |unpertEjection n ξ θ₀ s 0 - Real.cos θ₀ * Real.sin ((n : ℝ) * s)| +
          |unpertEjection n ξ θ₀ s 1 - Real.sin θ₀ * Real.sin ((n : ℝ) * s)| ≤ 10 * |ξ| ^ 3 := by
        rw [unpertEjection_apply_zero, unpertEjection_apply_one,
          ← sub_mul, ← sub_mul, abs_mul, abs_mul]
        have hs1 := Real.abs_sin_le_one ((n : ℝ) * s)
        have hc_lip := (Real.abs_cos_sub_cos_le (θ₀ - ejectionRotHalf n ξ s) θ₀).trans
          (by simpa using hφ)
        have hs_lip := (Real.abs_sin_sub_sin_le (θ₀ - ejectionRotHalf n ξ s) θ₀).trans
          (by simpa using hφ)
        nlinarith [mul_le_of_le_one_right (abs_nonneg (Real.cos (θ₀ - ejectionRotHalf n ξ s) -
            Real.cos θ₀)) hs1,
          mul_le_of_le_one_right (abs_nonneg (Real.sin (θ₀ - ejectionRotHalf n ξ s) -
            Real.sin θ₀)) hs1]
      have hd1 := (unpertEjection_norm_sq_le_one n ξ θ₀ s).trans (by norm_num : (1 : ℝ) ≤ 4)
      have hd2 := model_coord_sq_le_four n θ₀ s
      have hl2 := (abs_leadF1_sub_leadF1_le (ξ := ξ) hd1 hd2 2).trans
        ((mul_le_mul_of_nonneg_left hcoord (by positivity)).trans
          (by nlinarith [hξ9_le_8] : 500000 * |ξ| ^ 6 * (10 * |ξ| ^ 3) ≤ 5000000 * |ξ| ^ 8))
      have hl3 := (abs_leadF1_sub_leadF1_le (ξ := ξ) hd1 hd2 3).trans
        ((mul_le_mul_of_nonneg_left hcoord (by positivity)).trans
          (by nlinarith [hξ9_le_8] : 500000 * |ξ| ^ 6 * (10 * |ξ| ^ 3) ≤ 5000000 * |ξ| ^ 8))
      have hLs : L_ex s = leadF1 ξ (unpertEjection n ξ θ₀ s 0) (unpertEjection n ξ θ₀ s 1) := by
        dsimp only [L_ex]; rw [Pi.zero_apply, pertGHill_zero, pertG1Hill_def]
        simp only [Pi.zero_apply, add_zero]
      rw [Pi.sub_apply, hLs, weightedStateNorm_def]
      simp only [L_0, modelLeadF1, Pi.sub_apply, leadF1_apply_zero, leadF1_apply_one, sub_self,
        abs_zero, mul_zero, zero_add]
      linarith
    exact (weightedStateNorm_unpertDuhamel_pi_le hn hξ12 θ₀ (hL_ex_cont.sub hL_0_cont)
      hdiff_sup).trans_eq (by ring)
  set I_ex : Fin 4 → ℝ := fun j ↦ ∫ s in (0 : ℝ)..Real.pi, (unpertFundMatInv n ξ θ₀ s *ᵥ L_0 s) j
  set I_0 : Fin 4 → ℝ := fun j ↦ ∫ s in (0 : ℝ)..Real.pi, (harmonicFundMatInv n s *ᵥ L_0 s) j
  have hL0_norm : ∀ s : ℝ, weightedStateNorm n (L_0 s) ≤ 1536 * |ξ| ^ 6 := fun s ↦ by
    have hd := model_coord_sq_le_four n θ₀ s
    have hb2 := abs_leadF1_le (ξ := ξ) hd 2; have hb3 := abs_leadF1_le (ξ := ξ) hd 3
    rw [weightedStateNorm_def]
    simp only [L_0, modelLeadF1, leadF1_apply_zero, leadF1_apply_one, abs_zero, mul_zero, zero_add]
    linarith
  have hHinv_cont : ∀ j : Fin 4, Continuous (fun s ↦ (harmonicFundMatInv n s *ᵥ L_0 s) j) :=
    fun j ↦ by
      have hL0c := continuous_pi_iff.mp (continuous_modelLeadF1 n ξ θ₀)
      have hMc : ∀ p q : Fin 4, Continuous (fun s ↦ harmonicFundMatInv n s p q) := fun p q ↦ by
        rw [funext fun s ↦ congr_fun (congr_fun (harmonicFundMatInv_def n s) p) q]
        fin_cases p <;> fin_cases q <;>
          dsimp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val] <;> fun_prop
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      exact ((((hMc j 0).mul (hL0c 0)).add ((hMc j 1).mul (hL0c 1))).add
        ((hMc j 2).mul (hL0c 2))).add ((hMc j 3).mul (hL0c 3))
  have hstep2 : weightedStateNorm n
      (unpertFundMat n ξ θ₀ Real.pi *ᵥ I_ex - unpertFundMat n ξ θ₀ Real.pi *ᵥ I_0) ≤
      314572800 * |ξ| ^ 8 := by
    rw [← Matrix.mulVec_sub]
    have hsub_eq : I_ex - I_0 = fun j ↦ ∫ s in (0 : ℝ)..Real.pi,
        ((unpertFundMatInv n ξ θ₀ s - harmonicFundMatInv n s) *ᵥ L_0 s) j := by
      ext j; rw [Pi.sub_apply]
      have hi1 := intervalIntegrable_fundMatInv_mulVec n ξ θ₀ hL_0_cont hpi_mem j
      have hi2 := (hHinv_cont j).intervalIntegrable (μ := MeasureTheory.volume) 0 Real.pi
      rw [← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun s _ ↦ by
        simp only [Matrix.sub_mulVec, Pi.sub_apply]
    have hΔI_cont : ∀ j : Fin 4, ContinuousOn
        (fun s ↦ ((unpertFundMatInv n ξ θ₀ s - harmonicFundMatInv n s) *ᵥ L_0 s) j)
        (Set.Icc 0 Real.pi) := fun j ↦ by
      have ht : ∀ k : Fin 4, ContinuousOn (fun s ↦ unpertFundMatInv n ξ θ₀ s j k * L_0 s k)
          (Set.Icc 0 Real.pi) := fun k ↦
        ((continuous_unpertFundMatInv n ξ θ₀ j k).continuousOn).mul
          ((continuousOn_pi.mp hL_0_cont) k)
      have hc1 : ContinuousOn (fun s ↦ (unpertFundMatInv n ξ θ₀ s *ᵥ L_0 s) j)
          (Set.Icc 0 Real.pi) := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        exact (((ht 0).add (ht 1)).add (ht 2)).add (ht 3)
      exact (hc1.sub (hHinv_cont j).continuousOn).congr fun s _ ↦ by
        simp only [Matrix.sub_mulVec, Pi.sub_apply]
    have hΔI_norm : weightedStateNorm n (I_ex - I_0) ≤ 39321600 * |ξ| ^ 8 := by
      rw [hsub_eq]
      refine (weightedStateNorm_intervalIntegral_pi_le n hΔI_cont (M := 9830400 * |ξ| ^ 8)
        (by positivity) fun s hs ↦ ?_).trans_eq (by ring)
      have hs_2pi : s ∈ Set.Icc 0 (2 * Real.pi) := ⟨hs.1, hs.2.trans (by linarith [Real.pi_pos])⟩
      have hM : ∀ p q, |(unpertFundMatInv n ξ θ₀ s - harmonicFundMatInv n s) p q| ≤
          (1600 * |ξ| ^ 3) * fundMatBlockScale n p q := fun p q ↦
        (abs_unpertFundMatInv_sub_harmonicFundMatInv_le hn hξ5 θ₀ hs_2pi p q).trans_eq (by ring)
      exact (weightedStateNorm_mulVec_of_blockScale_le hn hM (L_0 s)).trans
        ((mul_le_mul_of_nonneg_left (hL0_norm s) (by positivity)).trans (by nlinarith [hξ9_le_8]))
    exact (weightedStateNorm_mulVec_of_blockScale_le hn
      (abs_unpertFundMat_le_two hn hξ12 θ₀ hpi_2pi) (I_ex - I_0)).trans
      ((mul_le_mul_of_nonneg_left hΔI_norm (by norm_num)).trans_eq (by ring))
  have hstep3 : weightedStateNorm n
      (unpertFundMat n ξ θ₀ Real.pi *ᵥ I_0 - harmonicFundMat n Real.pi *ᵥ I_0) ≤
      157286400 * |ξ| ^ 8 := by
    rw [← Matrix.sub_mulVec]
    have hI0_norm : weightedStateNorm n I_0 ≤ 24576 * |ξ| ^ 6 := by
      refine (weightedStateNorm_intervalIntegral_pi_le n
        (fun j ↦ (hHinv_cont j).continuousOn) (M := 6144 * |ξ| ^ 6) (by positivity)
        fun s _ ↦ ?_).trans_eq (by ring)
      have hH_le : ∀ p q, |harmonicFundMatInv n s p q| ≤ 1 * fundMatBlockScale n p q := by
        intro p q; rw [one_mul, harmonicFundMatInv_def, fundMatBlockScale_def]
        have hc := Real.abs_cos_le_one ((n : ℝ) * s); have hs := Real.abs_sin_le_one ((n : ℝ) * s)
        have hdiv : |-Real.sin ((n : ℝ) * s) / (n : ℝ)| ≤ 1 / (n : ℝ) := by
          rw [abs_div, abs_neg, abs_of_pos hn_pos]; exact div_le_div_of_nonneg_right hs hn_pos.le
        have hmul : |(n : ℝ) * Real.sin ((n : ℝ) * s)| ≤ (n : ℝ) := by
          rw [abs_mul, abs_of_pos hn_pos]; exact mul_le_of_le_one_right hn_pos.le hs
        fin_cases p <;> fin_cases q <;>
          (dsimp [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
             Matrix.cons_val]
           try dsimp [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <;>
          first | exact hc | exact hdiv | exact hmul | simp [hn_pos.le]
      exact (weightedStateNorm_mulVec_of_blockScale_le hn hH_le (L_0 s)).trans
        ((mul_le_mul_of_nonneg_left (hL0_norm s) (by norm_num)).trans_eq (by ring))
    have hΔX : ∀ p q, |(unpertFundMat n ξ θ₀ Real.pi - harmonicFundMat n Real.pi) p q| ≤
        (1600 * |ξ| ^ 3) * fundMatBlockScale n p q := fun p q ↦
      (abs_unpertFundMat_sub_harmonicFundMat_le hn hξ5 θ₀ hpi_2pi p q).trans_eq (by ring)
    exact (weightedStateNorm_mulVec_of_blockScale_le hn hΔX I_0).trans
      ((mul_le_mul_of_nonneg_left hI0_norm (by positivity)).trans (by nlinarith [hξ9_le_8]))
  have htel : pertOpHHill n ξ θ₀ 0 Real.pi -
      ![pertCoeffU6 1 n θ₀ * ξ ^ 6, pertCoeffV6 1 n θ₀ * ξ ^ 6, 0, 0] =
      (unpertDuhamel n ξ θ₀ L_ex Real.pi - unpertDuhamel n ξ θ₀ L_0 Real.pi) +
      ((unpertFundMat n ξ θ₀ Real.pi *ᵥ I_ex - unpertFundMat n ξ θ₀ Real.pi *ᵥ I_0) +
        (unpertFundMat n ξ θ₀ Real.pi *ᵥ I_0 - harmonicFundMat n Real.pi *ᵥ I_0)) := by
    rw [pertOpHHill_def, ← harmonic_model_duhamel_pi hn ξ θ₀, unpertDuhamel_def n ξ θ₀ L_0 Real.pi]
    change unpertDuhamel n ξ θ₀ L_ex Real.pi - harmonicFundMat n Real.pi *ᵥ I_0 = _; abel
  rw [htel]
  have h23 := (weightedStateNorm_add_le n _ _).trans (add_le_add hstep2 hstep3)
  have h123 := (weightedStateNorm_add_le n _ _).trans (add_le_add hstep1 h23)
  linarith [pow_nonneg (abs_nonneg ξ) 8]

/-- Vector `weightedStateNorm` form of repaired Lemma 5 for the Hill operator `pertOpHHill` at
`T = π`. -/
theorem weightedStateNorm_pertOpHHill_zero_pi_sub_le {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    weightedStateNorm n
        (pertOpHHill n ξ θ₀ 0 Real.pi -
          ![pertCoeffU6 1 n θ₀ * ξ ^ 6, pertCoeffV6 1 n θ₀ * ξ ^ 6, 0, 0]) ≤
      pertLemma5Const * |ξ| ^ 8 := by
  have h := weightedStateNorm_pertOpHHill_zero_pi_sub_le_tight hn hξ θ₀
  rw [pertLemma5Const_def]; linarith [pow_nonneg (abs_nonneg ξ) 8]

/-- Vector `weightedStateNorm` form of repaired Lemma 5 for `pertOpHRTBP` at
`T = π`. -/
theorem weightedStateNorm_pertOpHRTBP_zero_pi_sub_le {μ : ℝ} {n : ℕ}
    (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    weightedStateNorm n
        (pertOpHRTBP μ n ξ θ₀ 0 Real.pi -
          ![pertCoeffU6 μ n θ₀ * ξ ^ 6, pertCoeffV6 μ n θ₀ * ξ ^ 6, 0, 0]) ≤
      pertLemma5Const * μ * |ξ| ^ 8 := by
  have hξ12 : |ξ| ≤ 1 / 12 := hξ.trans pertXiMax_le_inv_twelve
  have hξ5 : |ξ| ≤ 1 / 5 := hξ.trans pertXiMax_le_inv_five
  have hpi_mem : Real.pi ∈ Set.Icc 0 Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
  set fR : ℝ → (Fin 4 → ℝ) := fun s ↦
    scaledF1 μ n ξ (unpertEjection n ξ θ₀ s 0) (unpertEjection n ξ θ₀ s 1)
  set fH : ℝ → (Fin 4 → ℝ) := fun s ↦
    leadF1 ξ (unpertEjection n ξ θ₀ s 0) (unpertEjection n ξ θ₀ s 1)
  have hfR_cont : ContinuousOn fR (Set.Icc 0 Real.pi) := by
    have hc := continuousOn_pertG1RTBP_comp hμ hn hξ5 θ₀ (T_max := Real.pi) (U := 0)
      continuousOn_const (by simp)
    refine ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ μ⁻¹) _).smul hc).congr fun s _ ↦ ?_
    change fR s = μ⁻¹ • pertG1RTBP μ n ξ θ₀ s ((0 : ℝ → Fin 4 → ℝ) s)
    rw [Pi.zero_apply, pertG1RTBP_def]; simp only [Pi.zero_apply, add_zero]
    exact (inv_smul_smul₀ hμ.1.ne' (fR s)).symm
  have hfH_cont : ContinuousOn fH (Set.Icc 0 Real.pi) := by
    simpa [fH, pertG1Hill_def] using
      continuousOn_pertG1Hill_comp n ξ θ₀ (T_max := Real.pi) (U := 0) continuousOn_const
  have hRTBP_eq : pertOpHRTBP μ n ξ θ₀ 0 Real.pi = μ • unpertDuhamel n ξ θ₀ fR Real.pi := by
    rw [pertOpHRTBP_def, ← unpertDuhamel_smul]
    refine unpertDuhamel_congr_on n ξ θ₀ (T_max := Real.pi) (fun s _ ↦ ?_) hpi_mem
    rw [Pi.zero_apply, pertGRTBP_zero, pertG1RTBP_def]; simp only [Pi.zero_apply, add_zero]; rfl
  have hHill_eq : pertOpHHill n ξ θ₀ 0 Real.pi = unpertDuhamel n ξ θ₀ fH Real.pi := by
    rw [pertOpHHill_def]
    refine unpertDuhamel_congr_on n ξ θ₀ (T_max := Real.pi) (fun s _ ↦ ?_) hpi_mem
    rw [Pi.zero_apply, pertGHill_zero, pertG1Hill_def]; simp only [Pi.zero_apply, add_zero]; rfl
  have hdiff_sup : weightedSupNorm n Real.pi (fR - fH) ≤ 900000 * |ξ| ^ 8 := by
    refine weightedSupNorm_le_of_forall n (by positivity) _ fun s _ ↦ ?_
    have huv := (unpertEjection_norm_sq_le_one n ξ θ₀ s).trans (by norm_num : (1 : ℝ) ≤ 4)
    have hr2 := abs_scaledF1_sub_leadF1_le_of_xi hμ hn huv hξ5 2
    have hr3 := abs_scaledF1_sub_leadF1_le_of_xi hμ hn huv hξ5 3
    rw [weightedStateNorm_def]
    simp only [fR, fH, Pi.sub_apply, scaledF1_apply_zero, scaledF1_apply_one,
      leadF1_apply_zero, leadF1_apply_one, sub_self, abs_zero, mul_zero, zero_add]; linarith
  have hduh_diff : weightedStateNorm n (unpertDuhamel n ξ θ₀ (fR - fH) Real.pi) ≤
      230400000 * |ξ| ^ 8 :=
    (weightedStateNorm_unpertDuhamel_pi_le hn hξ12 θ₀ (hfR_cont.sub hfH_cont)
      hdiff_sup).trans_eq (by ring)
  have hcoeff_smul : ![pertCoeffU6 μ n θ₀ * ξ ^ 6, pertCoeffV6 μ n θ₀ * ξ ^ 6, 0, 0] =
      μ • ![pertCoeffU6 1 n θ₀ * ξ ^ 6, pertCoeffV6 1 n θ₀ * ξ ^ 6, 0, 0] := by
    ext i; fin_cases i <;> simp [pertCoeffU6_def, pertCoeffV6_def] <;> ring
  have hsplit : pertOpHRTBP μ n ξ θ₀ 0 Real.pi -
      ![pertCoeffU6 μ n θ₀ * ξ ^ 6, pertCoeffV6 μ n θ₀ * ξ ^ 6, 0, 0] =
      μ • unpertDuhamel n ξ θ₀ (fR - fH) Real.pi +
        μ • (pertOpHHill n ξ θ₀ 0 Real.pi -
          ![pertCoeffU6 1 n θ₀ * ξ ^ 6, pertCoeffV6 1 n θ₀ * ξ ^ 6, 0, 0]) := by
    rw [hRTBP_eq, hcoeff_smul, hHill_eq, ← unpertDuhamel_sub n ξ θ₀ hfR_cont hfH_cont hpi_mem,
      ← smul_sub, ← smul_add, sub_add_sub_cancel]
  rw [hsplit, pertLemma5Const_def]
  have hhill_tight := weightedStateNorm_pertOpHHill_zero_pi_sub_le_tight hn hξ θ₀
  have h1 : weightedStateNorm n (μ • unpertDuhamel n ξ θ₀ (fR - fH) Real.pi) ≤
      230400000 * μ * |ξ| ^ 8 := by
    rw [weightedStateNorm_smul, abs_of_pos hμ.1]
    exact (mul_le_mul_of_nonneg_left hduh_diff hμ.1.le).trans_eq (by ring)
  have h2 : weightedStateNorm n
      (μ • (pertOpHHill n ξ θ₀ 0 Real.pi -
        ![pertCoeffU6 1 n θ₀ * ξ ^ 6, pertCoeffV6 1 n θ₀ * ξ ^ 6, 0, 0])) ≤
      3100000000 * μ * |ξ| ^ 8 := by
    rw [weightedStateNorm_smul, abs_of_pos hμ.1]
    exact (mul_le_mul_of_nonneg_left hhill_tight hμ.1.le).trans_eq (by ring)
  have hnonneg : 0 ≤ μ * |ξ| ^ 8 := by positivity [hμ.1.le]
  exact (weightedStateNorm_add_le n _ _).trans (by linarith)

private lemma coord_zero_of_weightedStateNorm {n : ℕ} (hn : 1 ≤ n) {V : Fin 4 → ℝ} {a b B : ℝ}
    (h : weightedStateNorm n (V - ![a, b, 0, 0]) ≤ B) : |V 0 - a| ≤ B / (n : ℝ) := by
  simpa only [Pi.sub_apply, Matrix.cons_val_zero] using
    (abs_zero_le_weightedStateNorm hn _).trans (div_le_div_of_nonneg_right h (Nat.cast_nonneg n))
private lemma coord_one_of_weightedStateNorm {n : ℕ} (hn : 1 ≤ n) {V : Fin 4 → ℝ} {a b B : ℝ}
    (h : weightedStateNorm n (V - ![a, b, 0, 0]) ≤ B) : |V 1 - b| ≤ B / (n : ℝ) := by
  simpa only [Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero] using
    (abs_one_le_weightedStateNorm hn _).trans (div_le_div_of_nonneg_right h (Nat.cast_nonneg n))
private lemma coord_two_of_weightedStateNorm (n : ℕ) {V : Fin 4 → ℝ} {a b B : ℝ}
    (h : weightedStateNorm n (V - ![a, b, 0, 0]) ≤ B) : |V 2| ≤ B := by
  simpa only [Pi.sub_apply, Matrix.cons_val, sub_zero] using
    (abs_two_le_weightedStateNorm n _).trans h
private lemma coord_three_of_weightedStateNorm (n : ℕ) {V : Fin 4 → ℝ} {a b B : ℝ}
    (h : weightedStateNorm n (V - ![a, b, 0, 0]) ≤ B) : |V 3| ≤ B := by
  simpa only [Pi.sub_apply, Matrix.cons_val, sub_zero] using
    (abs_three_le_weightedStateNorm n _).trans h

/-- First position component of repaired Lemma 5 (, `main.tex:1514`). -/
theorem abs_pertOpHRTBP_zero_pi_zero_sub_le {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    |pertOpHRTBP μ n ξ θ₀ 0 Real.pi 0 - pertCoeffU6 μ n θ₀ * ξ ^ 6| ≤
      pertLemma5Const * (μ / (n : ℝ)) * |ξ| ^ 8 :=
  (coord_zero_of_weightedStateNorm hn
    (weightedStateNorm_pertOpHRTBP_zero_pi_sub_le hμ hn hξ θ₀)).trans_eq (by ring)

/-- Second position component of repaired Lemma 5 (, `main.tex:1516`). -/
theorem abs_pertOpHRTBP_zero_pi_one_sub_le {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    |pertOpHRTBP μ n ξ θ₀ 0 Real.pi 1 - pertCoeffV6 μ n θ₀ * ξ ^ 6| ≤
      pertLemma5Const * (μ / (n : ℝ)) * |ξ| ^ 8 :=
  (coord_one_of_weightedStateNorm hn
    (weightedStateNorm_pertOpHRTBP_zero_pi_sub_le hμ hn hξ θ₀)).trans_eq (by ring)

/-- First velocity component of repaired Lemma 5 (`\dot{U}_6^e(π) = 0`, `main.tex:1518`). -/
theorem abs_pertOpHRTBP_zero_pi_two_le {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    |pertOpHRTBP μ n ξ θ₀ 0 Real.pi 2| ≤ pertLemma5Const * μ * |ξ| ^ 8 :=
  coord_two_of_weightedStateNorm n (weightedStateNorm_pertOpHRTBP_zero_pi_sub_le hμ hn hξ θ₀)

/-- Second velocity component of repaired Lemma 5 (`\dot{V}_6^e(π) = 0`, `main.tex:1520`). -/
theorem abs_pertOpHRTBP_zero_pi_three_le {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    |pertOpHRTBP μ n ξ θ₀ 0 Real.pi 3| ≤ pertLemma5Const * μ * |ξ| ^ 8 :=
  coord_three_of_weightedStateNorm n (weightedStateNorm_pertOpHRTBP_zero_pi_sub_le hμ hn hξ θ₀)

/-- Hill counterpart of Lemma 5, first position component at `T = π`. -/
theorem abs_pertOpHHill_zero_pi_zero_sub_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax)
    (θ₀ : ℝ) : |pertOpHHill n ξ θ₀ 0 Real.pi 0 - pertCoeffU6 1 n θ₀ * ξ ^ 6| ≤
      pertLemma5Const / (n : ℝ) * |ξ| ^ 8 :=
  (coord_zero_of_weightedStateNorm hn
    (weightedStateNorm_pertOpHHill_zero_pi_sub_le hn hξ θ₀)).trans_eq (by ring)

/-- Hill counterpart of Lemma 5, second position component at `T = π`. -/
theorem abs_pertOpHHill_zero_pi_one_sub_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax)
    (θ₀ : ℝ) : |pertOpHHill n ξ θ₀ 0 Real.pi 1 - pertCoeffV6 1 n θ₀ * ξ ^ 6| ≤
      pertLemma5Const / (n : ℝ) * |ξ| ^ 8 :=
  (coord_one_of_weightedStateNorm hn
    (weightedStateNorm_pertOpHHill_zero_pi_sub_le hn hξ θ₀)).trans_eq (by ring)

/-- Hill counterpart of Lemma 5, first velocity component at `T = π`. -/
theorem abs_pertOpHHill_zero_pi_two_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax)
    (θ₀ : ℝ) : |pertOpHHill n ξ θ₀ 0 Real.pi 2| ≤ pertLemma5Const * |ξ| ^ 8 :=
  coord_two_of_weightedStateNorm n (weightedStateNorm_pertOpHHill_zero_pi_sub_le hn hξ θ₀)

/-- Hill counterpart of Lemma 5, second velocity component at `T = π`. -/
theorem abs_pertOpHHill_zero_pi_three_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax)
    (θ₀ : ℝ) : |pertOpHHill n ξ θ₀ 0 Real.pi 3| ≤ pertLemma5Const * |ξ| ^ 8 :=
  coord_three_of_weightedStateNorm n (weightedStateNorm_pertOpHHill_zero_pi_sub_le hn hξ θ₀)

private lemma two_pertM1_pertM2_xi_twelve_le {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) :
    2 * pertM1 * pertM2 * ξ ^ 12 ≤ 45000000000 * |ξ| ^ 8 := by
  have hξ12 : ξ ^ 12 = |ξ| ^ 4 * |ξ| ^ 8 := by
    rw [show ξ ^ 12 = (ξ ^ 2) ^ 6 by ring, ← sq_abs]; ring
  have hξ4 : |ξ| ^ 4 ≤ pertXiMax ^ 4 := pow_le_pow_left₀ (abs_nonneg ξ) hξ 4
  rw [hξ12, ← mul_assoc, pertM1_def, pertM2_def]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_left hξ4 (by norm_num)).trans_eq (by norm_num [pertXiMax_def])

/-- Asymptotic expansion of `pertFixedPointRTBP` at `T = π` in `weightedStateNorm`. -/
theorem weightedStateNorm_pertFixedPointRTBP_pi_sub_le {μ : ℝ} {n : ℕ}
    (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    weightedStateNorm n (pertFixedPointRTBP μ n ξ θ₀ Real.pi -
      ![pertCoeffU6 μ n θ₀ * ξ ^ 6, pertCoeffV6 μ n θ₀ * ξ ^ 6, 0, 0]) ≤
      pertFullPiConst * μ * |ξ| ^ 8 := by
  have hpi_2pi : Real.pi ∈ Set.Icc 0 (2 * Real.pi) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hH0_cont : ContinuousOn (pertOpHRTBP μ n ξ θ₀ 0) (Set.Icc 0 (2 * Real.pi)) := by
    rw [pertOpHRTBP_def]
    exact continuousOn_unpertDuhamel n ξ θ₀ (by positivity)
      (continuousOn_pertGRTBP_comp hμ hn (hξ.trans pertXiMax_le_inv_five) θ₀ (U := 0)
        continuousOn_const (by simp))
  have hpt := (weightedStateNorm_le_weightedSupNorm n
    ((continuousOn_pertFixedPointRTBP μ n ξ θ₀).sub hH0_cont) hpi_2pi).trans
    (weightedSupNorm_pertFixedPointRTBP_sub_pertOpHRTBP_zero_le hμ hn hξ θ₀)
  have hμ2 : μ ^ 2 ≤ μ := by nlinarith [hμ.1, hμ.2]
  have hξ12_nn : 0 ≤ 2 * pertM1 * pertM2 * ξ ^ 12 := by rw [pertM1_def, pertM2_def]; positivity
  have hfp_sub : weightedStateNorm n
      (pertFixedPointRTBP μ n ξ θ₀ Real.pi - pertOpHRTBP μ n ξ θ₀ 0 Real.pi) ≤
      45000000000 * μ * |ξ| ^ 8 := by
    have h1 : 2 * pertM1 * pertM2 * μ ^ 2 * ξ ^ 12 ≤ μ * (2 * pertM1 * pertM2 * ξ ^ 12) := by
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left (two_pertM1_pertM2_xi_twelve_le hξ) hμ.1.le
    linarith [show weightedStateNorm n
        ((pertFixedPointRTBP μ n ξ θ₀ - pertOpHRTBP μ n ξ θ₀ 0) Real.pi) =
      weightedStateNorm n
        (pertFixedPointRTBP μ n ξ θ₀ Real.pi - pertOpHRTBP μ n ξ θ₀ 0 Real.pi) from rfl]
  have hH0 := weightedStateNorm_pertOpHRTBP_zero_pi_sub_le hμ hn hξ θ₀
  rw [pertLemma5Const_def] at hH0
  rw [show pertFixedPointRTBP μ n ξ θ₀ Real.pi -
      ![pertCoeffU6 μ n θ₀ * ξ ^ 6, pertCoeffV6 μ n θ₀ * ξ ^ 6, 0, 0] =
    (pertFixedPointRTBP μ n ξ θ₀ Real.pi - pertOpHRTBP μ n ξ θ₀ 0 Real.pi) +
      (pertOpHRTBP μ n ξ θ₀ 0 Real.pi -
        ![pertCoeffU6 μ n θ₀ * ξ ^ 6, pertCoeffV6 μ n θ₀ * ξ ^ 6, 0, 0]) by abel,
    pertFullPiConst_def]
  have hnonneg : 0 ≤ μ * |ξ| ^ 8 := by positivity [hμ.1.le]
  exact (weightedStateNorm_add_le n _ _).trans (by linarith)

/-- Asymptotic expansion of `pertFixedPointHill` at `T = π` in `weightedStateNorm`. -/
theorem weightedStateNorm_pertFixedPointHill_pi_sub_le {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    weightedStateNorm n (pertFixedPointHill n ξ θ₀ Real.pi -
      ![pertCoeffU6 1 n θ₀ * ξ ^ 6, pertCoeffV6 1 n θ₀ * ξ ^ 6, 0, 0]) ≤
      pertFullPiConst * |ξ| ^ 8 := by
  have hpi_2pi : Real.pi ∈ Set.Icc 0 (2 * Real.pi) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hH0_cont : ContinuousOn (pertOpHHill n ξ θ₀ 0) (Set.Icc 0 (2 * Real.pi)) := by
    rw [pertOpHHill_def]
    exact continuousOn_unpertDuhamel n ξ θ₀ (by positivity)
      (continuousOn_pertGHill_comp n ξ θ₀ (U := 0) continuousOn_const)
  have hfp_sub : weightedStateNorm n
      (pertFixedPointHill n ξ θ₀ Real.pi - pertOpHHill n ξ θ₀ 0 Real.pi) ≤
      45000000000 * |ξ| ^ 8 :=
    ((weightedStateNorm_le_weightedSupNorm n
      ((continuousOn_pertFixedPointHill n ξ θ₀).sub hH0_cont) hpi_2pi).trans
      (weightedSupNorm_pertFixedPointHill_sub_pertOpHHill_zero_le hn hξ θ₀)).trans
      (two_pertM1_pertM2_xi_twelve_le hξ)
  have hH0 := weightedStateNorm_pertOpHHill_zero_pi_sub_le hn hξ θ₀
  rw [pertLemma5Const_def] at hH0
  rw [show pertFixedPointHill n ξ θ₀ Real.pi -
      ![pertCoeffU6 1 n θ₀ * ξ ^ 6, pertCoeffV6 1 n θ₀ * ξ ^ 6, 0, 0] =
    (pertFixedPointHill n ξ θ₀ Real.pi - pertOpHHill n ξ θ₀ 0 Real.pi) +
      (pertOpHHill n ξ θ₀ 0 Real.pi -
        ![pertCoeffU6 1 n θ₀ * ξ ^ 6, pertCoeffV6 1 n θ₀ * ξ ^ 6, 0, 0]) by abel,
    pertFullPiConst_def]
  exact (weightedStateNorm_add_le n _ _).trans (by linarith [pow_nonneg (abs_nonneg ξ) 8])

/-- First position component of `fullEjectionRTBP` at `T = π` (`main.tex:1545`). -/
theorem abs_fullEjectionRTBP_pi_zero_sub_le {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    |fullEjectionRTBP μ n ξ θ₀ Real.pi 0 - pertCoeffU6 μ n θ₀ * ξ ^ 6| ≤
      pertFullPiConst * (μ / (n : ℝ)) * |ξ| ^ 8 := by
  rw [fullEjectionRTBP_def, Pi.add_apply, unpertEjection_pi_zero, zero_add]
  exact (coord_zero_of_weightedStateNorm hn
    (weightedStateNorm_pertFixedPointRTBP_pi_sub_le hμ hn hξ θ₀)).trans_eq (by ring)

/-- Second position component of `fullEjectionRTBP` at `T = π` (`main.tex:1546`). -/
theorem abs_fullEjectionRTBP_pi_one_sub_le {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    |fullEjectionRTBP μ n ξ θ₀ Real.pi 1 - pertCoeffV6 μ n θ₀ * ξ ^ 6| ≤
      pertFullPiConst * (μ / (n : ℝ)) * |ξ| ^ 8 := by
  rw [fullEjectionRTBP_def, Pi.add_apply, unpertEjection_pi_one, zero_add]
  exact (coord_one_of_weightedStateNorm hn
    (weightedStateNorm_pertFixedPointRTBP_pi_sub_le hμ hn hξ θ₀)).trans_eq (by ring)

/-- First velocity component of `fullEjectionRTBP` at `T = π` (`main.tex:1547`, repaired). -/
theorem abs_fullEjectionRTBP_pi_two_sub_le {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    |fullEjectionRTBP μ n ξ θ₀ Real.pi 2 - unpertEjection n ξ θ₀ Real.pi 2| ≤
      pertFullPiConst * μ * |ξ| ^ 8 := by
  rw [fullEjectionRTBP_def, Pi.add_apply, add_sub_cancel_left]
  exact coord_two_of_weightedStateNorm n
    (weightedStateNorm_pertFixedPointRTBP_pi_sub_le hμ hn hξ θ₀)

/-- Second velocity component of `fullEjectionRTBP` at `T = π` (`main.tex:1548`, repaired). -/
theorem abs_fullEjectionRTBP_pi_three_sub_le {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    |fullEjectionRTBP μ n ξ θ₀ Real.pi 3 - unpertEjection n ξ θ₀ Real.pi 3| ≤
      pertFullPiConst * μ * |ξ| ^ 8 := by
  rw [fullEjectionRTBP_def, Pi.add_apply, add_sub_cancel_left]
  exact coord_three_of_weightedStateNorm n
    (weightedStateNorm_pertFixedPointRTBP_pi_sub_le hμ hn hξ θ₀)

/-- First position component of `fullEjectionHill` at `T = π`. -/
theorem abs_fullEjectionHill_pi_zero_sub_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax)
    (θ₀ : ℝ) : |fullEjectionHill n ξ θ₀ Real.pi 0 - pertCoeffU6 1 n θ₀ * ξ ^ 6| ≤
      pertFullPiConst / (n : ℝ) * |ξ| ^ 8 := by
  rw [fullEjectionHill_def, Pi.add_apply, unpertEjection_pi_zero, zero_add]
  exact (coord_zero_of_weightedStateNorm hn
    (weightedStateNorm_pertFixedPointHill_pi_sub_le hn hξ θ₀)).trans_eq (by ring)

/-- Second position component of `fullEjectionHill` at `T = π`. -/
theorem abs_fullEjectionHill_pi_one_sub_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax)
    (θ₀ : ℝ) : |fullEjectionHill n ξ θ₀ Real.pi 1 - pertCoeffV6 1 n θ₀ * ξ ^ 6| ≤
      pertFullPiConst / (n : ℝ) * |ξ| ^ 8 := by
  rw [fullEjectionHill_def, Pi.add_apply, unpertEjection_pi_one, zero_add]
  exact (coord_one_of_weightedStateNorm hn
    (weightedStateNorm_pertFixedPointHill_pi_sub_le hn hξ θ₀)).trans_eq (by ring)

/-- First velocity component of `fullEjectionHill` at `T = π`. -/
theorem abs_fullEjectionHill_pi_two_sub_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax)
    (θ₀ : ℝ) : |fullEjectionHill n ξ θ₀ Real.pi 2 - unpertEjection n ξ θ₀ Real.pi 2| ≤
      pertFullPiConst * |ξ| ^ 8 := by
  rw [fullEjectionHill_def, Pi.add_apply, add_sub_cancel_left]
  exact coord_two_of_weightedStateNorm n (weightedStateNorm_pertFixedPointHill_pi_sub_le hn hξ θ₀)

/-- Second velocity component of `fullEjectionHill` at `T = π`. -/
theorem abs_fullEjectionHill_pi_three_sub_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax)
    (θ₀ : ℝ) : |fullEjectionHill n ξ θ₀ Real.pi 3 - unpertEjection n ξ θ₀ Real.pi 3| ≤
      pertFullPiConst * |ξ| ^ 8 := by
  rw [fullEjectionHill_def, Pi.add_apply, add_sub_cancel_left]
  exact coord_three_of_weightedStateNorm n
    (weightedStateNorm_pertFixedPointHill_pi_sub_le hn hξ θ₀)

/-- Evaluation of the printed velocity coefficient in Lemma 5 (`main.tex:1530`) at
`μ = 1 / 2`, `n = 1`, `θ₀ = 0`, showing that it equals `2 ≠ 0`. -/
theorem lemma5_source_velocity_coeff_eval :
    -4 * (-1 : ℝ) ^ (1 : ℕ) * (1 / 2) * Real.cos 0 * (2 * Real.cos 0 ^ 4 - 1) / (1 : ℝ) = 2 := by
  norm_num

/-- Machine-checked counterexample refuting the printed nonzero velocity coefficient in Lemma 5
(`main.tex:1530`, `main.tex:2566`) at `μ = 1 / 2 ∈ (0, 1)`, `n = 1`, `θ₀ = 0`. -/
theorem not_lemma5_source_velocity_coeff :
    ¬ ∃ ξ₁ > 0, ∃ C > 0, ∀ ξ ∈ Set.Ioo 0 ξ₁,
      |pertOpHRTBP (1 / 2) 1 ξ 0 0 Real.pi 2 -
        (-4 * (-1 : ℝ) ^ (1 : ℕ) * (1 / 2) * Real.cos 0 *
          (2 * Real.cos 0 ^ 4 - 1) / (1 : ℝ)) * ξ ^ 6| ≤ C * (1 / 2) * ξ ^ 8 := by
  rintro ⟨ξ₁, hξ₁, C, hC, hbound⟩
  let M : ℝ := pertLemma5Const + C + 1
  have hM_pos : 0 < M := by positivity [pertLemma5Const_pos, hC]
  let ξ : ℝ := min (ξ₁ / 2) (min pertXiMax (1 / M))
  have hξ_pos : 0 < ξ := lt_min (by positivity) (lt_min pertXiMax_pos (by positivity))
  have hξ_lt : ξ < ξ₁ := (min_le_left _ _).trans_lt (by linarith)
  have hξ_max : |ξ| ≤ pertXiMax := by
    rw [abs_of_pos hξ_pos]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hξ_invM : ξ ≤ 1 / M := (min_le_right _ _).trans (min_le_right _ _)
  have hξ_le_one : ξ ≤ 1 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (by norm_num [pertXiMax_def])
  have hMξ2 : M * ξ ^ 2 ≤ 1 := by
    have hsq : ξ ^ 2 ≤ 1 / M := by
      simpa [sq] using mul_le_mul hξ_le_one hξ_invM hξ_pos.le zero_le_one
    exact (mul_le_mul_of_nonneg_left hsq hM_pos.le).trans_eq (mul_one_div_cancel hM_pos.ne')
  have htrue := abs_pertOpHRTBP_zero_pi_two_le (μ := 1 / 2) (n := 1)
    ⟨by norm_num, by norm_num⟩ le_rfl hξ_max 0
  rw [abs_of_pos hξ_pos] at htrue
  have hsrc := hbound ξ ⟨hξ_pos, hξ_lt⟩; rw [lemma5_source_velocity_coeff_eval] at hsrc
  have htri : 2 * ξ ^ 6 ≤ |pertOpHRTBP (1 / 2) 1 ξ 0 0 Real.pi 2| +
      |pertOpHRTBP (1 / 2) 1 ξ 0 0 Real.pi 2 - 2 * ξ ^ 6| := by
    have h1 := abs_sub_abs_le_abs_sub (2 * ξ ^ 6) (pertOpHRTBP (1 / 2) 1 ξ 0 0 Real.pi 2)
    rw [abs_of_pos (by positivity : 0 < 2 * ξ ^ 6), abs_sub_comm] at h1; linarith
  have hMC : pertLemma5Const * (1 / 2) + C * (1 / 2) ≤ M := by
    dsimp only [M]; linarith [pertLemma5Const_pos, hC]
  have hsum : 2 * ξ ^ 6 ≤ M * ξ ^ 8 :=
    (by linarith : 2 * ξ ^ 6 ≤ (pertLemma5Const * (1 / 2) + C * (1 / 2)) * ξ ^ 8).trans
      (mul_le_mul_of_nonneg_right hMC (by positivity))
  have hM8 : M * ξ ^ 8 ≤ ξ ^ 6 := by
    calc M * ξ ^ 8 = (M * ξ ^ 2) * ξ ^ 6 := by ring
      _ ≤ 1 * ξ ^ 6 := mul_le_mul_of_nonneg_right hMξ2 (by positivity)
      _ = ξ ^ 6 := one_mul _
  linarith [show 0 < ξ ^ 6 by positivity]

end

end Papers.arxiv_2203_02950
