module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspard Beugnot, Julien Mairal, Alessandro
   Rudi, "On the Benefits of Large Learning Rates for Kernel Methods", arXiv:2202.13733 (v1),
   https://arxiv.org/abs/2202.13733. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2202_13733.SamplingOperators
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Reproducing Kernel and Classification Boundary Counterexamples

Compiling counterexamples on canonical reproducing kernel Hilbert spaces (`RKHS.OfKernel`) and
Borel probability spaces (`MeasureTheory.Measure`) verifying the regularized RKHS empirical-risk
operator and low-noise binary classification boundary discrepancies documented in
`README.md#formalization-notes` for `arXiv:2202.13733v1` under standard Lean axioms.

## Main declarations
- `counterexample_rkhs_reg_empirical_loss`: refutes unregularized `empiricalCovOp H x` as the
  quadratic operator of `rkhsEmpiricalRisk x y lam` when `lam > 0`.
- `counterexample_rkhs_low_noise_boundary`: exhibits `‖θ - νStar‖ = δ / (2 * C_K)` achieving excess
  binary classification error `1` on a 1D RKHS and Dirac probability measure.

## Source correspondence
- `arXiv:2202.13733v1`, `main.tex` (`\label{eq:def_empirical_risk_quadratic}` line 479);
  `sections/appendix.tex` (`\label{lem:small_hilbert_norm_statistically_optimal}` line 74).

## Formalization notes
1. **Regularized RKHS quadratic operator (`main.tex` line 479, `arXiv:2202.13733v1`)**: omits
   `λ I_H` from the quadratic operator of regularized RKHS empirical risk when `λ > 0`.
2. **Low-noise classification boundary (`sections/appendix.tex` Lemma 8 line 74,
   `arXiv:2202.13733v1`)**: weak inequality `‖θ - νStar‖ ≤ δ / (2 * C_K)` permits `θ(x) = 0` at
   boundary equality, giving `Real.sign 0 = 0` and positive excess classification error.
-/

public section
open scoped InnerProductSpace Matrix
namespace Papers.arxiv_2202_13733

/-- On the 1-point real RKHS `H = RKHS.OfKernel (RKHS.outerKernel ℝ (fun _ : Unit ↦ 1))` with
sample `x : Fin 1 → Unit`, `y = 0`, and `lam = 1 > 0`, `rkhsEmpiricalRisk x y lam` equals
`empiricalLoss (empiricalCovOp H x + lam • id) (rkhsRegMinimizer H x y lam)
(rkhsRegMinVal H x y lam)`, disagrees with unregularized `empiricalLoss (empiricalCovOp H x)` at
`rkhsFeature H ()`, and admits no `(θStar, cst)` matching `empiricalLoss (empiricalCovOp H x)`. -/
theorem counterexample_rkhs_reg_empirical_loss :
    let H := RKHS.OfKernel (RKHS.outerKernel ℝ (fun _ : Unit ↦ (1 : ℝ)))
    let x : Fin 1 → Unit := fun _ ↦ (); let y : Fin 1 → ℝ := 0; let lam : ℝ := 1
    0 < lam ∧ Function.Injective x ∧
    (∀ θ : H, rkhsEmpiricalRisk x y lam θ =
      empiricalLoss (empiricalCovOp H x + lam • ContinuousLinearMap.id ℝ H)
        (rkhsRegMinimizer H x y lam) (rkhsRegMinVal H x y lam) θ) ∧
    empiricalLoss (empiricalCovOp H x) (rkhsRegMinimizer H x y lam)
      (rkhsRegMinVal H x y lam) (rkhsFeature H ()) ≠
      rkhsEmpiricalRisk x y lam (rkhsFeature H ()) ∧
    ¬∃ (θStar : H) (cst : ℝ), ∀ θ : H,
      rkhsEmpiricalRisk x y lam θ = empiricalLoss (empiricalCovOp H x) θStar cst θ := by
  intro H x y lam; let φ : H := rkhsFeature H ()
  have hy0 : WithLp.toLp 2 y = 0 := by ext i; simp [y]
  have hφ_eval : φ () = 1 := by rw [rkhsFeature_apply]; simp [H]
  have hφ_norm_sq : ‖φ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, show ⟪φ, φ⟫_ℝ = φ () from inner_rkhsFeature_left () φ,
      hφ_eval]
  have hRisk (θ : H) :
      rkhsEmpiricalRisk x y lam θ = (1 / 2 : ℝ) * (θ ()) ^ 2 + (1 / 2 : ℝ) * ‖θ‖ ^ 2 := by
    rw [rkhsEmpiricalRisk_def, Fin.sum_univ_one]; simp [x, y, lam]
  have hUnreg (θStar θ : H) (cst : ℝ) : empiricalLoss (empiricalCovOp H x) θStar cst θ =
      (1 / 2 : ℝ) * (θ () - θStar ()) ^ 2 + cst := by
    rw [empiricalLoss_def, opNormSq_empiricalCovOp, Fin.sum_univ_one]; simp [x, RKHS.coe_sub]
  have hMin0 : rkhsRegMinimizer H x y lam = 0 := by
    rw [rkhsRegMinimizer_def, hy0, map_zero, map_zero, smul_zero]
  have hVal0 : rkhsRegMinVal H x y lam = 0 := by
    rw [rkhsRegMinVal_def, hy0, map_zero, inner_zero_left, mul_zero]
  refine ⟨one_pos, fun i j _ ↦ Subsingleton.elim i j,
    rkhsEmpiricalRisk_eq_empiricalLoss x y one_pos, ?_, ?_⟩
  · rw [hMin0, hVal0, hUnreg, hRisk, show (0 : H) () = 0 by simp, hφ_eval, hφ_norm_sq]; norm_num
  · rintro ⟨θStar, cst, hAll⟩; have h0 := hAll 0; have h1 := hAll φ; have h2 := hAll (-φ)
    rw [hRisk, hUnreg, norm_zero, show (0 : H) () = 0 by simp] at h0
    rw [hRisk, hUnreg, hφ_eval, hφ_norm_sq] at h1
    rw [hRisk, hUnreg, norm_neg, hφ_norm_sq,
      show (-φ) () = -1 by simp [RKHS.coe_neg, hφ_eval]] at h2
    have hpar : (1 - θStar ()) ^ 2 + (-1 - θStar ()) ^ 2 = 2 + 2 * (0 - θStar ()) ^ 2 := by ring
    linarith

/-- Complete real RKHS `H` over `Unit`, Borel probability measure `ρ` supported on `Unit × {-1, 1}`,
conditional expectation `gStar`, margin `δ ∈ (0, 1)`, kernel bound `C_K > 0`, target `νStar : H`,
and estimator `θ : H` satisfying `δ ≤ gStar x`, `δ / 2 ≤ Real.sign (gStar x) * νStar x`, and
`‖θ - νStar‖ = δ / (2 * C_K)` while binary error `B(θ) = 1` and `sInf (Set.range B) = 0`. -/
theorem counterexample_rkhs_low_noise_boundary :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H Unit ℝ)
      (ρ : MeasureTheory.Measure (Unit × ℝ)) (_ : MeasureTheory.IsProbabilityMeasure ρ)
      (gStar : Unit → ℝ) (δ C_K : ℝ) (νStar θ : H),
      let B : H → ℝ := fun f ↦ ρ.real {p : Unit × ℝ | Real.sign (f p.1) ≠ p.2}
      ρ ((Set.univ : Set Unit) ×ˢ ({(-1 : ℝ), 1} : Set ℝ)) = 1 ∧
      gStar () = ∫ p : Unit × ℝ, p.2 ∂ρ ∧ 0 < δ ∧ δ < 1 ∧ (∀ x : Unit, δ ≤ gStar x) ∧
      (∀ x : Unit, δ / 2 ≤ Real.sign (gStar x) * νStar x) ∧
      0 < C_K ∧ (∀ x : Unit, ‖rkhsFeature H x‖ = C_K) ∧
      ‖θ - νStar‖ = δ / (2 * C_K) ∧ ‖θ - νStar‖ ≤ δ / (2 * C_K) ∧
      B θ = 1 ∧ B νStar = 0 ∧ sInf (Set.range B) = 0 ∧ B θ - sInf (Set.range B) = 1 := by
  let K : Matrix Unit Unit (ℝ →L[ℝ] ℝ) := RKHS.outerKernel ℝ (fun _ : Unit ↦ (1 : ℝ))
  let H := RKHS.OfKernel K; let φ : H := rkhsFeature H ()
  have hφ_eval (x : Unit) : φ x = 1 := by rw [rkhsFeature_apply]; simp [H, K]
  have hφ_norm (x : Unit) : ‖rkhsFeature H x‖ = 1 := by
    rw [Subsingleton.elim x ()]
    have hsq : ‖φ‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, show ⟪φ, φ⟫_ℝ = φ () from inner_rkhsFeature_left () φ,
        hφ_eval ()]
    nlinarith [norm_nonneg φ]
  let ρ : MeasureTheory.Measure (Unit × ℝ) := MeasureTheory.Measure.dirac ((), (1 : ℝ))
  let νStar : H := (1 / 4 : ℝ) • φ; let θ : H := 0
  have hν_eval (x : Unit) : νStar x = 1 / 4 := by
    simp only [νStar, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hφ_eval x, mul_one]
  have hnorm_ν : ‖θ - νStar‖ = 1 / 4 := by
    simp only [θ, zero_sub, norm_neg, νStar, norm_smul, Real.norm_eq_abs, φ]
    rw [hφ_norm ()]; norm_num
  have hBθ : ρ.real {p : Unit × ℝ | Real.sign (θ p.1) ≠ p.2} = 1 := by
    rw [MeasureTheory.Measure.dirac_real_apply_of_mem]; simp [θ, Real.sign_zero]
  have hBν : ρ.real {p : Unit × ℝ | Real.sign (νStar p.1) ≠ p.2} = 0 := by
    rw [MeasureTheory.Measure.dirac_real_apply, Set.indicator_of_notMem]
    simp only [Set.mem_ofPred_eq, not_not, hν_eval (),
      Real.sign_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have hsInf : sInf (Set.range fun f : H ↦ ρ.real {p : Unit × ℝ | Real.sign (f p.1) ≠ p.2}) = 0 :=
    le_antisymm (hBν ▸ csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact MeasureTheory.measureReal_nonneg⟩
        ⟨νStar, rfl⟩)
      (le_csInf ⟨_, νStar, rfl⟩ (by rintro _ ⟨_, rfl⟩; exact MeasureTheory.measureReal_nonneg))
  exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance,
    ρ, inferInstance, fun _ ↦ 1, 1 / 2, 1, νStar, θ,
    MeasureTheory.Measure.dirac_apply_of_mem (by simp),
    (MeasureTheory.integral_dirac (fun p : Unit × ℝ ↦ p.2) ((), (1 : ℝ))).symm,
    by norm_num, by norm_num, fun _ ↦ by norm_num,
    fun x ↦ by rw [hν_eval x, Real.sign_one]; norm_num,
    one_pos, hφ_norm, by rw [hnorm_ν]; norm_num, by rw [hnorm_ν]; norm_num,
    hBθ, hBν, hsInf, by dsimp only; rw [hBθ, hsInf, sub_zero]⟩

end Papers.arxiv_2202_13733
