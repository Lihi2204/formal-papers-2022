module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "On differential
   inclusions arising from some discontinuous systems", arXiv:2204.11266v2,
   https://arxiv.org/abs/2204.11266. Copyright © 2022–2023 Alexander Fominyh, licensed under CC
   BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2204_11266.GateauxOptimality

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Three-Dimensional Sliding-Mode Benchmark and Non-Vacuity Witnesses

Formalization of Example 1 and joint non-vacuity witnesses for Section 5 of Alexander Fominyh,
*"On differential inclusions arising from some discontinuous systems"* (`arXiv:2204.11266v2`,
`sl_m.tex`) under standard Lean axioms.

## Main declarations

* **Example 1 benchmark**: `example1A`, `example1ABar`, `example1X0`, `example1XT`, `example1J`,
  `example1S`, `example1Z0`, `example1C0`, `example1C0_v2`, `example1S_contDiff`,
  `example1_totalFunctional_init`, `example1_totalFunctional_init_v2`, `example1_gateauxDeriv_init`.
* **Non-vacuity witness**: `slidingWitness_nonvacuous`.

## Source correspondence

* Section 5 (`arXiv:2204.11266v2`): Example 1 initial value $I(z_{\{0\}}, c_{\{0\}}) = 37.28125$
  at $c_{\{0\}} = (1.25, -1.25)'$ (`example1_totalFunctional_init_v2`), commented $(1, -1)'$
  value $I = 37$ (`example1_totalFunctional_init`), and nonvanishing Gâteaux gradient
  (`example1_gateauxDeriv_init`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2204_11266

/-! ### Benchmark System and Non-Vacuity Witnesses -/

section BenchmarkAndWitnesses

/-- System matrix $A$ for the 3D sliding-mode benchmark:
$\dot x_1 \in [-1, 1](|x_1| + |x_2| + |x_3|)$, $\dot x_2 = x_1 - x_2$, $\dot x_3 = x_2$. -/
def example1A : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 0], ![1, -1, 0], ![0, 1, 0]]

/-- Control gain bound $\overline{a}_1 = 1$ for the 3D sliding-mode benchmark. -/
def example1ABar : Fin 1 → ℝ := fun _ ↦ 1

/-- Initial state $x_0 = (-3, 4, 6)' \in \mathbb{R}^3$ for the 3D sliding-mode benchmark. -/
noncomputable def example1X0 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-3, 4, 6]

/-- Desired right-endpoint target $x_T \in \mathbb{R}^3$ with $x_{T,1} = 0$. -/
noncomputable def example1XT : EuclideanSpace ℝ (Fin 3) := 0

/-- Fixed right-endpoint coordinate index set $J = \{0\}$ (corresponding to $x_1(1) = 0$). -/
def example1J : Finset (Fin 3) := {0}

/-- Switching surface $s(x, c) = x_1 + c_1 x_2 - c_2$ for the 3D sliding-mode benchmark. -/
noncomputable def example1S :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
  fun x c ↦ WithLp.toLp 2 (fun _ ↦ x 0 + c 0 * x 1 - c 1)

/-- Initial derivative guess $z_{\{0\}} = 0 \in P_3[0, 1]$ for the 3D sliding-mode benchmark. -/
noncomputable def example1Z0 : PiecewiseContOn 3 1 := 0

/-- Initial surface parameter guess $c_{\{0\}} = (1, 1)' \in \mathbb{R}^2$ for the 3D
sliding-mode benchmark. -/
noncomputable def example1C0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

/-- Continuous differentiability ($C^1$) of the switching surface `example1S`. -/
theorem example1S_contDiff : ContDiff ℝ 1 (Function.uncurry example1S) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have heq : Function.uncurry example1S =
      fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
        (p.1 0 + p.2 0 * p.1 1 - p.2 1) • e₀ := by
    ext p i; fin_cases i
    change (p.1 0 + p.2 0 * p.1 1 - p.2 1) = ((p.1 0 + p.2 0 * p.1 1 - p.2 1) • e₀) 0
    rw [PiLp.smul_apply, smul_eq_mul]; simp [e₀]
  rw [heq]
  let E3 := EuclideanSpace ℝ (Fin 3)
  let E2 := EuclideanSpace ℝ (Fin 2)
  exact ((((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ E3 E2)).contDiff.add
    (((EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ E3 E2)).contDiff.mul
      ((EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ E3 E2)).contDiff)).sub
    ((EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ E3 E2)).contDiff).smul contDiff_const

private lemma example1_hCoord_init (t : ℝ) :
    hCoord (by decide : 1 ≤ 3) example1A example1ABar 0 example1X0 (example1Z0 t) = 0 ∧
      hCoord (by decide : 1 ≤ 3) example1A example1ABar 1 example1X0 (example1Z0 t) = 7 ∧
      hCoord (by decide : 1 ≤ 3) example1A example1ABar 2 example1X0 (example1Z0 t) = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hCoord_def, filippovRadius_lt (by decide : 1 ≤ 3) example1ABar (by decide : (0 : ℕ) < 1),
      l1Norm_def, Fin.sum_univ_three, inner_rowVec_eq_sum, Fin.sum_univ_three]
    simp [example1Z0, example1A, example1ABar, example1X0]; norm_num
  · rw [hCoord_def, filippovRadius_ge (by decide : 1 ≤ 3) example1ABar (by decide : 1 ≤ (1 : ℕ)),
      inner_rowVec_eq_sum, Fin.sum_univ_three]
    simp [example1Z0, example1A, example1X0]; norm_num
  · rw [hCoord_def, filippovRadius_ge (by decide : 1 ≤ 3) example1ABar (by decide : 1 ≤ (2 : ℕ)),
      inner_rowVec_eq_sum, Fin.sum_univ_three]
    simp [example1Z0, example1A, example1X0]

/-- Exact initial functional value $I(z_{\{0\}}, c_{\{0\}}) = 37$ on the 3D sliding-mode
benchmark. -/
theorem example1_totalFunctional_init :
    totalFunctional (by decide : 1 ≤ 3) example1A example1ABar example1X0 example1XT example1J
      example1S 1 example1Z0 example1C0 = 37 := by
  have htraj : ∀ t : ℝ, trajectory example1X0 example1Z0 t = example1X0 := fun t ↦ by
    simp [trajectory_def, example1Z0]
  have hphi : phiFunctional (by decide : 1 ≤ 3) example1A example1ABar example1X0 1 example1Z0 =
      65 / 2 := by
    rw [phiFunctional_def]
    have hcongr : (∫ t in (0 : ℝ)..1,
        hNormSq (by decide : 1 ≤ 3) example1A example1ABar
          (trajectory example1X0 example1Z0 t) (example1Z0 t)) =
        ∫ _ in (0 : ℝ)..1, (65 : ℝ) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      obtain ⟨h0, h1, h2⟩ := example1_hCoord_init t
      rw [htraj t, hNormSq_def, Fin.sum_univ_three, h0, h1, h2]; norm_num
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]; ring
  have hchi : chiFunctional example1X0 example1XT example1J 1 example1Z0 = 9 / 2 := by
    rw [chiFunctional_eq_sum_trajectory, htraj 1]
    simp [example1J, example1X0, example1XT]; ring
  have homega : omegaFunctional example1X0 example1S 1 example1Z0 example1C0 = 0 := by
    rw [omegaFunctional_def]
    have hcongr : (∫ t in (0 : ℝ)..1,
        ‖example1S (trajectory example1X0 example1Z0 t) example1C0‖ ^ 2) =
        ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [htraj t, EuclideanSpace.norm_sq_eq]
      simp [example1S, example1X0, example1C0]; norm_num
    rw [hcongr, intervalIntegral.integral_zero, mul_zero]
  rw [totalFunctional_def, hphi, hchi, homega]; norm_num

/-- Initial surface parameter guess $c_{\{0\}} = (1.25, -1.25)'$ in `sl_m.tex` (`v2`),
represented as $(5/4, 5/4)$ for `example1S`. -/
noncomputable def example1C0_v2 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![5 / 4, 5 / 4]

/-- Exact initial functional value $I(z_{\{0\}}, c_{\{0\}}) = 1193 / 32 = 37.28125$ on the active
`sl_m.tex` (`v2`) initial point $c_{\{0\}} = (1.25, -1.25)'$. -/
theorem example1_totalFunctional_init_v2 :
    totalFunctional (by decide : 1 ≤ 3) example1A example1ABar example1X0 example1XT example1J
      example1S 1 example1Z0 example1C0_v2 = 1193 / 32 := by
  have htraj : ∀ t : ℝ, trajectory example1X0 example1Z0 t = example1X0 := fun t ↦ by
    simp [trajectory_def, example1Z0]
  have hphi : phiFunctional (by decide : 1 ≤ 3) example1A example1ABar example1X0 1 example1Z0 =
      65 / 2 := by
    rw [phiFunctional_def]
    have hcongr : (∫ t in (0 : ℝ)..1,
        hNormSq (by decide : 1 ≤ 3) example1A example1ABar
          (trajectory example1X0 example1Z0 t) (example1Z0 t)) =
        ∫ _ in (0 : ℝ)..1, (65 : ℝ) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      obtain ⟨h0, h1, h2⟩ := example1_hCoord_init t
      rw [htraj t, hNormSq_def, Fin.sum_univ_three, h0, h1, h2]; norm_num
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]; ring
  have hchi : chiFunctional example1X0 example1XT example1J 1 example1Z0 = 9 / 2 := by
    rw [chiFunctional_eq_sum_trajectory, htraj 1]
    simp [example1J, example1X0, example1XT]; ring
  have homega : omegaFunctional example1X0 example1S 1 example1Z0 example1C0_v2 = 9 / 32 := by
    rw [omegaFunctional_def]
    have hcongr : (∫ t in (0 : ℝ)..1,
        ‖example1S (trajectory example1X0 example1Z0 t) example1C0_v2‖ ^ 2) =
        ∫ _ in (0 : ℝ)..1, (9 / 16 : ℝ) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [htraj t, EuclideanSpace.norm_sq_eq]
      simp [example1S, example1X0, example1C0_v2]; norm_num
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]; ring
  rw [totalFunctional_def, hphi, hchi, homega]; norm_num

private lemma lp_sub_add_add_apply {n : ℕ} (a b c d : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    ((a - b) + c + d) k = a k - b k + c k + d k := by
  simp only [PiLp.add_apply, PiLp.sub_apply]

/-- Gâteaux differentiability of $I$ at the initial benchmark point $(z_{\{0\}}, c_{\{0\}})$,
with nonvanishing Gâteaux gradient. -/
theorem example1_gateauxDeriv_init :
    HasGateauxDerivAt
      (fun p : WithLp 2 (PiecewiseContOn 3 1 × EuclideanSpace ℝ (Fin 2)) ↦
        totalFunctional (by decide : 1 ≤ 3) example1A example1ABar example1X0 example1XT example1J
          example1S 1 p.fst p.snd)
      (totalGradCLM (by decide : 1 ≤ 3) example1A example1ABar (fun _ ↦ zero_le_one)
        1 example1X0 example1XT example1J example1S example1S_contDiff 1 example1Z0 example1C0)
      (WithLp.toLp 2 (example1Z0, example1C0)) ∧
      totalGradCLM (by decide : 1 ≤ 3) example1A example1ABar (fun _ ↦ zero_le_one)
        1 example1X0 example1XT example1J example1S example1S_contDiff 1
          example1Z0 example1C0 ≠ 0 := by
  have ha1 : ∀ k : Fin 1, 0 ≤ example1ABar k := fun _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)
  have hiso : HasIsolatedZerosOn 1 (trajectory example1X0 example1Z0) := by
    intro i t _ ht
    have htraj : trajectory example1X0 example1Z0 t = example1X0 := by
      simp [trajectory_def, example1Z0]
    rw [htraj] at ht; fin_cases i <;> simp [example1X0] at ht
  have hg := theorem_1_gateauxDeriv (by decide : 1 ≤ 3) example1A example1ABar ha1
    (by norm_num : |(1 : ℝ)| = 1) example1X0 example1XT example1J example1S example1S_contDiff
    zero_le_one example1Z0 example1C0 hiso
  refine ⟨hg, fun hclm0 ↦ ?_⟩
  let v : PiecewiseContOn 3 1 :=
    PiecewiseContOn.ofContinuousOn (fun _ ↦ EuclideanSpace.single 2 (1 : ℝ)) continuousOn_const
  let zero2 : EuclideanSpace ℝ (Fin 2) := 0
  have hval := DFunLike.congr_fun hclm0 (WithLp.toLp 2 (v, zero2))
  rw [zero_apply] at hval
  have hclm_eq : (totalGradCLM (by decide : 1 ≤ 3) example1A example1ABar ha1
      1 example1X0 example1XT example1J example1S example1S_contDiff 1 example1Z0 example1C0)
      (WithLp.toLp 2 (v, zero2)) =
      (totalGradZ (by decide : 1 ≤ 3) example1A example1ABar ha1
        1 example1X0 example1XT example1J example1S example1S_contDiff 1
          example1Z0 example1C0).l2Inner v := by
    rw [totalGradCLM_apply (by decide : 1 ≤ 3) example1A example1ABar ha1,
      inner_zero_right, add_zero]
  rw [hclm_eq, l2Inner_eq] at hval
  have htraj : ∀ t : ℝ, trajectory example1X0 example1Z0 t = example1X0 := fun t ↦ by
    simp [trajectory_def, example1Z0]
  have hcongr : (∫ t in (0 : ℝ)..1,
      inner ℝ (totalGradZ (by decide : 1 ≤ 3) example1A example1ABar ha1
        1 example1X0 example1XT example1J example1S example1S_contDiff 1 example1Z0 example1C0 t)
        (v t)) =
      ∫ _ in (0 : ℝ)..1, (-4 : ℝ) := by
    refine intervalIntegral.integral_congr_ae
      (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Eventually.of_forall fun t ht ↦ ?_)
    have ht_icc := Set.Ioc_subset_Icc_self ht
    rw [totalGradZ_apply (by decide : 1 ≤ 3) example1A example1ABar ha1
      1 example1X0 example1XT example1J example1S example1S_contDiff 1 example1Z0 example1C0
      ht_icc, PiecewiseContOn.ofContinuousOn_apply _ continuousOn_const ht_icc]
    have hinn : ∀ u : EuclideanSpace ℝ (Fin 3),
        inner ℝ u (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = u 2 := fun u ↦ by
      rw [EuclideanSpace.inner_single_right]; simp
    rw [hinn]
    obtain ⟨h0, _, h2⟩ := example1_hCoord_init t
    have hpsi2 :
        psiStar (by decide : 1 ≤ 3) example1A example1ABar 1 2 example1X0 (example1Z0 t) = -1 := by
      rw [psiStar_def, ite_eq_left (by rw [h2]; norm_num)]
      have hu2 : ¬ (0 < example1Z0 t 2 - inner ℝ (rowVec example1A 2) example1X0) := by
        rw [inner_rowVec_eq_sum, Fin.sum_univ_three]; simp [example1Z0, example1A, example1X0]
      rw [ite_eq_right hu2]
    let fφ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) := fun i τ ↦
      hCoord (by decide : 1 ≤ 3) example1A example1ABar i
        (trajectory example1X0 example1Z0 τ) (example1Z0 τ) •
        supportGradX (by decide : 1 ≤ 3) example1A example1ABar i
          (psiStar (by decide : 1 ≤ 3) example1A example1ABar 1 i
            (trajectory example1X0 example1Z0 τ) (example1Z0 τ))
          (trajectory example1X0 example1Z0 τ)
    have hconst_phi : ∀ i : Fin 3, (∫ τ in t..1, fφ i τ) 2 = 0 := fun i ↦ by
      have hc : (∫ τ in t..1, fφ i τ) = ∫ _ in t..1, fφ i 0 :=
        intervalIntegral.integral_congr fun τ _ ↦ by
          dsimp only [fφ]; rw [htraj τ, htraj 0]; simp [example1Z0]
      rw [hc, intervalIntegral.integral_const, PiLp.smul_apply, smul_eq_mul]
      suffices hz : fφ i 0 2 = 0 by rw [hz, mul_zero]
      fin_cases i <;> dsimp [fφ] <;> rw [htraj 0]
      · simp [(example1_hCoord_init 0).1]
      · rw [supportGradX_ge (by decide : 1 ≤ 3) example1A example1ABar (by decide : 1 ≤ (1 : ℕ))]
        simp [rowVec_apply, example1A]
      · rw [supportGradX_ge (by decide : 1 ≤ 3) example1A example1ABar (by decide : 1 ≤ (2 : ℕ))]
        simp [rowVec_apply, example1A]
    have hconst_omega :
        (∫ τ in t..1, (example1S (trajectory example1X0 example1Z0 τ) example1C0 0) •
          gradient (fun y ↦ example1S y example1C0 0)
            (trajectory example1X0 example1Z0 τ)) 2 = 0 := by
      have hc : (∫ τ in t..1,
          (example1S (trajectory example1X0 example1Z0 τ) example1C0 0) •
            gradient (fun y ↦ example1S y example1C0 0)
              (trajectory example1X0 example1Z0 τ)) =
          ∫ _ in t..1, (0 : EuclideanSpace ℝ (Fin 3)) :=
        intervalIntegral.integral_congr fun τ _ ↦ by
          rw [htraj τ]
          have hs0 : example1S example1X0 example1C0 0 = 0 := by
            simp [example1S, example1X0, example1C0]; norm_num
          rw [hs0, zero_smul]
      rw [hc, intervalIntegral.integral_zero, PiLp.zero_apply]
    have hsum1 : (∑ i : Fin 3,
        (hCoord (by decide : 1 ≤ 3) example1A example1ABar i (trajectory example1X0 example1Z0 t)
          (example1Z0 t) *
          psiStar (by decide : 1 ≤ 3) example1A example1ABar 1 i
            (trajectory example1X0 example1Z0 t) (example1Z0 t)) •
          EuclideanSpace.single i (1 : ℝ)) 2 = -4 := by
      rw [Fin.sum_univ_three]; simp [htraj t, h2, hpsi2]
    have hsum2 : (∑ i : Fin 3, ∫ τ in t..1, fφ i τ) 2 = 0 := by
      rw [Fin.sum_univ_three]; simp only [PiLp.add_apply]
      rw [hconst_phi 0, hconst_phi 1, hconst_phi 2, add_zero, add_zero]
    have hsum3 : (∑ j ∈ example1J,
        (example1X0 j + (∫ τ in (0 : ℝ)..1, example1Z0 τ j) - example1XT j) •
          EuclideanSpace.single j (1 : ℝ)) 2 = 0 := by simp [example1J]
    have hsum4 : (∑ i : Fin 1, ∫ τ in t..1,
        (example1S (trajectory example1X0 example1Z0 τ) example1C0 i) •
          gradient (fun y ↦ example1S y example1C0 i)
            (trajectory example1X0 example1Z0 τ)) 2 = 0 := by
      rw [Fin.sum_univ_one]; exact hconst_omega
    rw [lp_sub_add_add_apply, hsum1, hsum2, hsum3, hsum4]; norm_num
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hval
  norm_num at hval

/-- Non-vacuity witness for `HasIsolatedZerosOn`, `theorem_1_gateauxDeriv`,
`theorem_2_necessary_min`, `theorem_2_necessary_global_min`, and
`totalGrad_eq_zero_of_totalFunctional_eq_zero` on a 2D sliding-mode system ($m = 1 < n = 2$,
$\ell = 1$, $T = 1$) whose trajectory crosses zero at $t = 1/2$. -/
theorem slidingWitness_nonvacuous :
    ∃ (hm : 1 ≤ 2) (A : Matrix (Fin 2) (Fin 2) ℝ) (aBar : Fin 1 → ℝ)
      (haBar : ∀ k, 0 ≤ aBar k) (x₀ xT : EuclideanSpace ℝ (Fin 2)) (J : Finset (Fin 2))
      (s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (hs : ContDiff ℝ 1 (Function.uncurry s))
      (zStar : PiecewiseContOn 2 1) (cStar : EuclideanSpace ℝ (Fin 1)),
      (∃ t ∈ Set.Icc (0 : ℝ) 1, trajectory x₀ zStar t 0 = 0) ∧
      HasIsolatedZerosOn 1 (trajectory x₀ zStar) ∧
      totalFunctional hm A aBar x₀ xT J s 1 zStar cStar = 0 ∧
      HasGateauxDerivAt
        (fun p : WithLp 2 (PiecewiseContOn 2 1 × EuclideanSpace ℝ (Fin 1)) ↦
          totalFunctional hm A aBar x₀ xT J s 1 p.fst p.snd)
        (totalGradCLM hm A aBar haBar 1 x₀ xT J s hs 1 zStar cStar)
        (WithLp.toLp 2 (zStar, cStar)) ∧
      totalGradCLM hm A aBar haBar 1 x₀ xT J s hs 1 zStar cStar = 0 ∧
      totalGradZ hm A aBar haBar 1 x₀ xT J s hs 1 zStar cStar = 0 ∧
      totalGradC x₀ s 1 zStar cStar = 0 := by
  let hm : 1 ≤ 2 := by decide
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  let aBar : Fin 1 → ℝ := fun _ ↦ 2
  have haBar : ∀ k, 0 ≤ aBar k := fun _ ↦ by norm_num
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
  let xT : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let J : Finset (Fin 2) := Finset.univ
  let s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x c ↦ WithLp.toLp 2 (fun _ ↦ x 1 - c 0)
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have hs : ContDiff ℝ 1 (Function.uncurry s) := by
    have heq : Function.uncurry s =
        fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦ (p.1 1 - p.2 0) • e₀ := by
      ext p i; fin_cases i
      change (p.1 1 - p.2 0) = ((p.1 1 - p.2 0) • e₀) 0
      rw [PiLp.smul_apply, smul_eq_mul]; simp [e₀]
    rw [heq]
    let E2 := EuclideanSpace ℝ (Fin 2)
    let E1 := EuclideanSpace ℝ (Fin 1)
    exact ((((EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ E2 E1)).contDiff).sub
      ((EuclideanSpace.proj 0 : E1 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ E2 E1)).contDiff).smul contDiff_const
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hz_cont : ContinuousOn (fun _ : ℝ ↦ v₀) (Set.Icc 0 1) := continuousOn_const
  let zStar : PiecewiseContOn 2 1 := PiecewiseContOn.ofContinuousOn (fun _ ↦ v₀) hz_cont
  let cStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have htraj : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      trajectory x₀ zStar t = WithLp.toLp 2 ![-1 + 2 * t, 1] := by
    intro t ht; rw [trajectory_def]
    have hcongr : (∫ τ in (0 : ℝ)..t, zStar τ) = ∫ _ in (0 : ℝ)..t, v₀ :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le ht.1] at hτ
        exact PiecewiseContOn.ofContinuousOn_apply (fun _ : ℝ ↦ v₀) hz_cont
          ⟨hτ.1, hτ.2.trans ht.2⟩
    rw [hcongr, intervalIntegral.integral_const, sub_zero]
    ext i; fin_cases i <;> simp [x₀, v₀]; ring
  have hzero_half : ∃ t ∈ Set.Icc (0 : ℝ) 1, trajectory x₀ zStar t 0 = 0 := by
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [htraj (1 / 2) ⟨by norm_num, by norm_num⟩]; simp
  have hiso : HasIsolatedZerosOn 1 (trajectory x₀ zStar) := by
    intro i t ht hti; rw [htraj t ht] at hti
    fin_cases i
    · simp at hti
      refine ⟨1, zero_lt_one, fun τ hτ hτne _ hτi ↦ ?_⟩
      rw [htraj τ hτ] at hτi; simp at hτi; exact hτne (by linarith)
    · simp at hti
  have hI0 : totalFunctional hm A aBar x₀ xT J s 1 zStar cStar = 0 := by
    have hs_cont : Continuous (fun x ↦ s x cStar) :=
      hs.continuous.comp (continuous_id.prodMk continuous_const)
    refine (totalFunctional_eq_zero_iff hm A aBar x₀ xT J s zero_le_one zStar cStar).mpr
      ⟨?_, ?_, ?_⟩
    · refine (phiFunctional_eq_zero_iff hm A aBar x₀ zero_lt_one zStar).mpr fun t ht ↦ ?_
      rw [mem_filippovField_iff]; intro i
      rw [mem_filippovCoord_iff, htraj t ht,
        PiecewiseContOn.ofContinuousOn_apply (fun _ : ℝ ↦ v₀) hz_cont ht]
      fin_cases i
      · rw [filippovRadius_lt hm aBar (by decide : (0 : ℕ) < 1), l1Norm_def, Fin.sum_univ_two,
          inner_rowVec_eq_sum, Fin.sum_univ_two]
        have h1 : (1 : ℝ) ≤ |-1 + 2 * t| + 1 := le_add_of_nonneg_left (abs_nonneg _)
        have hv0 : v₀ 0 = 2 := rfl
        have hA00 : A 0 0 = 0 := rfl
        have hA01 : A 0 1 = 1 := rfl
        have ha0 : aBar 0 = 2 := rfl
        simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, mul_one, abs_one]
        rw [hv0, hA00, hA01, ha0]
        constructor <;> linarith
      · rw [filippovRadius_ge hm aBar (by decide : 1 ≤ (1 : ℕ)),
          inner_rowVec_eq_sum, Fin.sum_univ_two]
        simp [A, v₀]
    · refine (chiFunctional_eq_zero_iff x₀ xT J 1 zStar).mpr fun j _ ↦ ?_
      rw [htraj 1 ⟨zero_le_one, le_rfl⟩]
      fin_cases j
      · simp [xT]; norm_num
      · simp [xT]
    · refine (omegaFunctional_eq_zero_iff x₀ s zero_lt_one hs_cont zStar).mpr fun t ht ↦ ?_
      rw [htraj t ht]; ext i; fin_cases i; simp [s, cStar]
  have hg := theorem_1_gateauxDeriv hm A aBar haBar (by norm_num : |(1 : ℝ)| = 1)
    x₀ xT J s hs zero_le_one zStar cStar hiso
  obtain ⟨hclm, hgradZ, hgradC⟩ :=
    theorem_2_necessary_global_min hm A aBar haBar (by norm_num : |(1 : ℝ)| = 1)
      x₀ xT J s hs zero_lt_one zStar cStar hiso
      (fun z c ↦ hI0.symm ▸ totalFunctional_nonneg hm A aBar x₀ xT J s zero_le_one z c)
  exact ⟨hm, A, aBar, haBar, x₀, xT, J, s, hs, zStar, cStar,
    hzero_half, hiso, hI0, hg, hclm, hgradZ, hgradC⟩

end BenchmarkAndWitnesses

end Papers.arxiv_2204_11266
