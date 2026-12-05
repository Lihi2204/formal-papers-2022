module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masako Kishida, "Risk-Aware Stability,
   Ultimate Boundedness, and Positive Invariance", arXiv:2204.07329 (v1),
   https://arxiv.org/abs/2204.07329, DOI: https://doi.org/10.1109/TAC.2023.3301817. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2204_07329.Defs
public import Papers.arxiv_2204_07329.Preliminaries
public import Papers.arxiv_2204_07329.QuadraticCVaR
public import Papers.arxiv_2204_07329.IidCVaR
public import Papers.arxiv_2204_07329.Lyapunov
public import Papers.arxiv_2204_07329.BoundedInput
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Static Event-Triggered Control: Ultimate Boundedness and Positive Invariance

Formalization of Section V (`eq. (28)–(37)`, `Corollary 5.1` `cor:et`, `Corollary 5.2` `cor:et2`,
`Corollary 5.3` `cor:et3`, and `Corollary 5.4` `cor:et4`) of Masako Kishida, *"Risk-Aware
Stability, Ultimate Boundedness, and Positive Invariance"* (`arXiv:2204.07329v1`).

## Main declarations

- `Papers.arxiv_2204_07329.eventTriggeredState_eq_linStateWithInput`: Closed-loop error-form
  reformulation `x_{t+1} = (A + B K) x_t + B K e_t + E w_t` (`eq. (35)`).
- `Papers.arxiv_2204_07329.eventTriggered_not_trigger`: Inter-event invariant
  `\neg \mathrm{trigger}(x_t, \hat{x}_t)` for all `t \geq 0` (`eq. (37)`).
- `Papers.arxiv_2204_07329.eventTriggeredHeld_eq_of_triggerTime`: Piecewise-constant held state
  `\hat{x}_t = x_{t_k}` on `[t_k, t_{k+1})` (`eq. (36)`).
- `Papers.arxiv_2204_07329.cor_et`: Ultimate boundedness under state-error static trigger
  `\|e_t\| > \sigma_1` (`Corollary 5.1`, `cor:et`).
- `Papers.arxiv_2204_07329.cor_et2`: Ultimate boundedness under input-error static trigger
  `\|K e_t\| > \sigma_2` (`Corollary 5.2`, `cor:et2`).
- `Papers.arxiv_2204_07329.cor_et3`: Positive invariance under state-error static trigger
  `\|e_t\| > \sigma_3` (`Corollary 5.3`, `cor:et3`).
- `Papers.arxiv_2204_07329.cor_et4`: Positive invariance under repaired input-error static
  trigger `\|K e_t\| > \sigma_4` (`Corollary 5.4`, `cor:et4`), paired with
  `Papers.arxiv_2204_07329.cor_et4_relative_trigger_counterexample` refuting the literal
  relative-threshold typo `\|K e_t\| > \sigma_4 \|x_t\|`.

## Source correspondence

- Equations `(35)–(37)` (`root2.tex:671-691`): `eventTriggeredState_eq_linStateWithInput`,
  `eventTriggeredHeld_eq_of_triggerTime`, `eventTriggered_not_trigger`.
- Corollary 5.1 (`root2.tex:699-722`, `cor:et`): `cor_et`.
- Corollary 5.2 (`root2.tex:725-740`, `cor:et2`): `cor_et2`.
- Corollary 5.3 (`root2.tex:746-764`, `cor:et3`): `cor_et3`.
- Corollary 5.4 (`root2.tex:767-781`, `cor:et4`): `cor_et4` and
  `cor_et4_relative_trigger_counterexample`.

## Formalization Notes

- In `Corollary 5.4` (`root2.tex:771`), equation `(33)` prints `\phi(x_t, \hat{x}_t) = \|K e_t\| >
  \sigma_4 \|x_t\|` while the prose calls it a *static* event-triggered function and equation `(34)`
  gives `\sigma_4` the dimensions of control-input error rather than a dimensionless gain.
  `cor_et4` formalizes the intended static threshold `\sigma_4 < \|K e_t\|`, and
  `cor_et4_relative_trigger_counterexample` proves that the literal relative threshold
  `\sigma_4 \|x_t\| < \|K e_t\|` violates positive invariance; see
  `README.md#formalization-notes`.
-/

open MeasureTheory Filter
open scoped Matrix Kronecker ENNReal NNReal Topology

namespace Papers.arxiv_2204_07329

section Helpers

private theorem toEuclideanLin_coord {ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    (M : Matrix ι₁ ι₂ ℝ) (x : EuclideanSpace ℝ ι₂) (i : ι₁) :
    (M.toEuclideanLin x).ofLp i = ∑ j : ι₂, M i j * x.ofLp j := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private theorem toEuclideanLin_mul {l m n : ℕ}
    (M : Matrix (Fin l) (Fin m) ℝ) (N : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  ext i
  rw [toEuclideanLin_coord, toEuclideanLin_coord]
  simp only [Matrix.mul_apply, toEuclideanLin_coord, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem toEuclideanLin_add {m n : ℕ}
    (M N : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (M + N).toEuclideanLin x = M.toEuclideanLin x + N.toEuclideanLin x := by
  ext i
  rw [PiLp.add_apply, toEuclideanLin_coord, toEuclideanLin_coord, toEuclideanLin_coord]
  simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private theorem toEuclideanLin_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
  ext i
  rw [toEuclideanLin_coord]
  simp [Matrix.one_apply]

private theorem continuous_euclidean_norm_sq {α : Type*} [TopologicalSpace α] {n : ℕ}
    {f : α → EuclideanSpace ℝ (Fin n)} (hf : Continuous f) :
    Continuous (fun x ↦ ‖f x‖ ^ 2) := by
  have heq : (fun x ↦ ‖f x‖ ^ 2) = fun x ↦ ∑ i : Fin n, ((f x).ofLp i) ^ 2 := by
    ext x
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [heq]
  have hsum : ∀ S : Finset (Fin n), Continuous (fun x ↦ ∑ i ∈ S, ((f x).ofLp i) ^ 2) := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a S ha ih =>
        have h1 : (fun x ↦ ∑ i ∈ insert a S, ((f x).ofLp i) ^ 2) =
            fun x ↦ ((f x).ofLp a) ^ 2 + ∑ i ∈ S, ((f x).ofLp i) ^ 2 := by
          ext x; rw [Finset.sum_insert ha]
        rw [h1]
        exact (((continuous_apply a).comp ((PiLp.continuous_ofLp 2 _).comp hf)).pow 2).add ih
  exact hsum Finset.univ

private theorem continuous_flattenVec {m n : ℕ} :
    Continuous (@flattenVec m n) := by
  let e_mn := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m × Fin n ↦ ℝ)
  let e_n := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  have heq : (@flattenVec m n) = fun ξ ↦ e_mn.symm (fun p ↦ e_n (ξ p.1) p.2) := by
    ext ξ p
    simp [e_mn, e_n]
  rw [heq]
  refine e_mn.symm.continuous.comp (continuous_pi fun p ↦ ?_)
  exact (continuous_apply p.2).comp (e_n.continuous.comp (continuous_apply p.1))

private theorem continuous_toEuclideanLin {ι₁ ι₂ : Type*} [Finite ι₁] [Fintype ι₂]
    [DecidableEq ι₂] (M : Matrix ι₁ ι₂ ℝ) :
    Continuous M.toEuclideanLin := by
  have : Fintype ι₁ := Fintype.ofFinite ι₁
  exact LinearMap.continuous_of_finiteDimensional M.toEuclideanLin

private theorem spectralNorm_pow_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix.spectralNorm (A ^ k) ≤ Matrix.spectralNorm A ^ k := by
  induction k with
  | zero =>
      rw [pow_zero, pow_zero, Matrix.spectralNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      simp
  | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (Matrix.spectralNorm_mul_le (A ^ k) A).trans
        (mul_le_mul_of_nonneg_right ih (Matrix.spectralNorm_nonneg A))

private theorem integrable_quad_of_iidAmbiguity {k n_w : ℕ}
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ}
    {P : Measure (Fin k → EuclideanSpace ℝ (Fin n_w))}
    (hP : P ∈ IidAmbiguitySet k Sigmaw) (C : ℝ)
    (f : (Fin k → EuclideanSpace ℝ (Fin n_w)) → ℝ)
    (hf_meas : AEStronglyMeasurable f P)
    (hf_bound : ∀ w : Fin k → EuclideanSpace ℝ (Fin n_w),
      ‖f w‖ ≤ C * (1 + ∑ s : Fin k, ‖w s‖ ^ 2)) :
    Integrable f P := by
  obtain ⟨_, hsq, _, _⟩ := (mem_iidAmbiguitySet_iff).mp hP
  have hsum_int : Integrable (fun w : Fin k → EuclideanSpace ℝ (Fin n_w) ↦
      ∑ s : Fin k, ‖w s‖ ^ 2) P := by
    have h : ∀ S : Finset (Fin k), Integrable (fun w ↦ ∑ s ∈ S, ‖w s‖ ^ 2) P := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
          have heq : (fun w : Fin k → EuclideanSpace ℝ (Fin n_w) ↦ ∑ s ∈ insert a S, ‖w s‖ ^ 2) =
              fun w ↦ ‖w a‖ ^ 2 + ∑ s ∈ S, ‖w s‖ ^ 2 := by
            ext w; rw [Finset.sum_insert ha]
          rw [heq]; exact (hsq a).add ih
    exact h Finset.univ
  have hdom : Integrable (fun w : Fin k → EuclideanSpace ℝ (Fin n_w) ↦
      C * (1 + ∑ s : Fin k, ‖w s‖ ^ 2)) P :=
    ((integrable_const (1 : ℝ)).add hsum_int).const_mul C
  exact hdom.mono' hf_meas (Filter.Eventually.of_forall hf_bound)

private theorem integrable_blockControllability_norm_sq {n_x n_w t : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ}
    {P : Measure (Fin t → EuclideanSpace ℝ (Fin n_w))}
    (hP : P ∈ IidAmbiguitySet t Sigmaw) :
    Integrable (fun w : Fin t → EuclideanSpace ℝ (Fin n_w) ↦
      ‖(blockControllabilityMatrix A E t).toEuclideanLin (flattenVec w)‖ ^ 2) P := by
  have hcont : Continuous (fun w : Fin t → EuclideanSpace ℝ (Fin n_w) ↦
      ‖(blockControllabilityMatrix A E t).toEuclideanLin (flattenVec w)‖ ^ 2) :=
    continuous_euclidean_norm_sq
      ((continuous_toEuclideanLin (blockControllabilityMatrix A E t)).comp continuous_flattenVec)
  refine integrable_quad_of_iidAmbiguity hP
    (Matrix.spectralNorm (blockControllabilityMatrix A E t) ^ 2) _
    hcont.aestronglyMeasurable fun w ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hflat_sq : ‖flattenVec w‖ ^ 2 = ∑ s : Fin t, ‖w s‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]; simp only [flattenVec_apply]
  have hn := Matrix.norm_toEuclideanLin_le_spectralNorm
    (blockControllabilityMatrix A E t) (flattenVec w)
  calc
    ‖(blockControllabilityMatrix A E t).toEuclideanLin (flattenVec w)‖ ^ 2
      ≤ (Matrix.spectralNorm (blockControllabilityMatrix A E t) * ‖flattenVec w‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ = Matrix.spectralNorm (blockControllabilityMatrix A E t) ^ 2 *
          ∑ s : Fin t, ‖w s‖ ^ 2 := by rw [← hflat_sq]; ring
    _ ≤ Matrix.spectralNorm (blockControllabilityMatrix A E t) ^ 2 *
          (1 + ∑ s : Fin t, ‖w s‖ ^ 2) := by
        nlinarith [sq_nonneg (Matrix.spectralNorm (blockControllabilityMatrix A E t))]

private theorem cvar_blockControllability_le {n_x n_w t : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ} (hSigma : Sigmaw.PosSemidef)
    (hA : Matrix.spectralNorm A < 1) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {P : Measure (Fin t → EuclideanSpace ℝ (Fin n_w))}
    (hP : P ∈ IidAmbiguitySet t Sigmaw) :
    cvar P ε (fun w ↦
      ‖(blockControllabilityMatrix A E t).toEuclideanLin (flattenVec w)‖ ^ 2) ≤
      ε⁻¹ * (discreteLyapunovSeries A E Sigmaw).trace := by
  have h0 := cvar_iid_shifted_quadratic_le hSigma hε hP (blockControllabilityMatrix A E t) 0
  simp only [add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
  exact h0.trans (mul_le_mul_of_nonneg_left
    (trace_kronecker_blockControllability_le_lyapunov A E hSigma hA t) (inv_nonneg.mpr hε.1.le))

private theorem posDef_trace_pos_of_ne_zero {n : ℕ} (hn : n ≠ 0)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    0 < M.trace := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hdot := (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2
  have hdiag : ∀ i : Fin n, 0 < M i i := by
    intro i
    let e : Fin n → ℝ := Pi.single i 1
    have he : e ≠ 0 := by
      intro h0
      have h1 : (1 : ℝ) = 0 := by simpa [e] using congrFun h0 i
      exact one_ne_zero h1
    have hp := hdot he
    simpa [e, dotProduct, Matrix.mulVec, Pi.single_apply] using hp
  simpa [Matrix.trace, Matrix.diag_apply] using
    Finset.sum_pos (fun i _ ↦ hdiag i) Finset.univ_nonempty

private theorem mul_le_of_le_div_of_nonneg {x a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : x ≤ a / b * c) :
    b * x ≤ a * c := by
  rcases hb.eq_or_lt with hb0 | hb_pos
  · rw [← hb0, zero_mul]
    exact mul_nonneg ha hc
  · have h1 : b * x ≤ b * (a / b * c) := mul_le_mul_of_nonneg_left h hb
    have h2 : b * (a / b * c) = a * c := by field_simp
    linarith

private theorem mul_le_of_le_inv_mul_of_nonneg {x b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (h : x ≤ b⁻¹ * c) :
    b * x ≤ c := by
  have h' : x ≤ 1 / b * c := by simpa [one_div] using h
  simpa [one_mul] using mul_le_of_le_div_of_nonneg zero_le_one hb hc h'

private theorem measurable_extendFin_eval {m n_w : ℕ} (τ : ℕ) :
    Measurable (fun w : Fin m → EuclideanSpace ℝ (Fin n_w) ↦ extendFin w τ) := by
  by_cases h : τ < m
  · have heq : (fun w : Fin m → EuclideanSpace ℝ (Fin n_w) ↦ extendFin w τ) =
        fun w ↦ w ⟨τ, h⟩ :=
      funext fun w ↦ extendFin_of_lt w h
    rw [heq]; exact measurable_pi_apply _
  · have heq : (fun w : Fin m → EuclideanSpace ℝ (Fin n_w) ↦ extendFin w τ) =
        fun _ ↦ 0 :=
      funext fun w ↦ extendFin_of_ge w (Nat.le_of_not_lt h)
    rw [heq]; exact measurable_const

private theorem measurable_eventTriggeredPair_norm_trigger {n_x n_u n_w n_l m : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ) (K : Matrix (Fin n_u) (Fin n_x) ℝ)
    (L : Matrix (Fin n_l) (Fin n_x) ℝ) (σ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (t : ℕ) :
    Measurable (fun w : Fin m → EuclideanSpace ℝ (Fin n_w) ↦
      eventTriggeredPair A B E K
        (fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖) x₀ (extendFin w) t) := by
  induction t with
  | zero =>
      simp only [eventTriggeredPair_zero]
      exact measurable_const
  | succ t ih =>
      have h1 : Measurable (fun w : Fin m → EuclideanSpace ℝ (Fin n_w) ↦
          (eventTriggeredPair A B E K
            (fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖) x₀ (extendFin w) t).1) :=
        measurable_fst.comp ih
      have h2 : Measurable (fun w : Fin m → EuclideanSpace ℝ (Fin n_w) ↦
          (eventTriggeredPair A B E K
            (fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖) x₀ (extendFin w) t).2) :=
        measurable_snd.comp ih
      have hx_next : Measurable (fun w : Fin m → EuclideanSpace ℝ (Fin n_w) ↦
          A.toEuclideanLin (eventTriggeredPair A B E K
              (fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖) x₀ (extendFin w) t).1 +
            B.toEuclideanLin (K.toEuclideanLin (eventTriggeredPair A B E K
              (fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖) x₀ (extendFin w) t).2) +
            E.toEuclideanLin (extendFin w t)) :=
        (((continuous_toEuclideanLin A).measurable.comp h1).add
          ((continuous_toEuclideanLin B).measurable.comp
            ((continuous_toEuclideanLin K).measurable.comp h2))).add
          ((continuous_toEuclideanLin E).measurable.comp (measurable_extendFin_eval t))
      have hset : MeasurableSet {w : Fin m → EuclideanSpace ℝ (Fin n_w) |
          σ < ‖L.toEuclideanLin
            ((eventTriggeredPair A B E K
                (fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖) x₀ (extendFin w) t).2 -
              (A.toEuclideanLin (eventTriggeredPair A B E K
                  (fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖) x₀ (extendFin w) t).1 +
                B.toEuclideanLin (K.toEuclideanLin (eventTriggeredPair A B E K
                  (fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖) x₀ (extendFin w) t).2) +
                E.toEuclideanLin (extendFin w t)))‖} :=
        measurableSet_lt measurable_const
          (continuous_norm.measurable.comp
            ((continuous_toEuclideanLin L).measurable.comp (h2.sub hx_next)))
      exact hx_next.prodMk (Measurable.ite hset hx_next h2)

end Helpers

public section

/-! ### 1. Closed-Loop Event-Triggered Dynamics (`eq. (35)–(37)`) -/

/-- **Equation `(35)`**: The event-triggered closed-loop system
`x_{t+1} = A x_t + B K \hat{x}_t + E w_t` is identically equal to the disturbed system
`x_{t+1} = (A + B K) x_t + B K e_t + E w_t` driven by `e_t = \hat{x}_t - x_t`. -/
theorem eventTriggeredState_eq_linStateWithInput {n_x n_u n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ) (K : Matrix (Fin n_u) (Fin n_x) ℝ)
    (trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) (t : ℕ) :
    eventTriggeredState A B E K trigger x₀ w t =
      linStateWithInput (A + B * K) (B * K) E x₀
        (fun k ↦ eventTriggeredError A B E K trigger x₀ w k) w t := by
  induction t with
  | zero =>
      rw [eventTriggeredState_zero, linStateWithInput_zero]
  | succ t ih =>
      rw [eventTriggeredState_succ, linStateWithInput_succ, ← ih, toEuclideanLin_add,
        toEuclideanLin_mul, toEuclideanLin_mul]
      have herr : eventTriggeredHeld A B E K trigger x₀ w t =
          eventTriggeredState A B E K trigger x₀ w t +
            eventTriggeredError A B E K trigger x₀ w t := by
        rw [eventTriggeredError_def]
        abel
      rw [herr, map_add, map_add]
      abel

/-- **Equation `(37)`**: Whenever `trigger x x` is false for all `x` (in particular, for any
non-negative threshold `\sigma \geq 0` with `trigger x \hat{x} := \sigma < \phi(x, \hat{x})`),
the triggering condition remains false at `(x_t, \hat{x}_t)` for every `t \geq 0`. -/
theorem eventTriggered_not_trigger {n_x n_u n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ) (K : Matrix (Fin n_u) (Fin n_x) ℝ)
    (trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop)
    (hdiag : ∀ x : EuclideanSpace ℝ (Fin n_x), ¬ trigger x x)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) (t : ℕ) :
    ¬ trigger (eventTriggeredState A B E K trigger x₀ w t)
      (eventTriggeredHeld A B E K trigger x₀ w t) := by
  cases t with
  | zero =>
      rw [eventTriggeredState_zero, eventTriggeredHeld_zero]
      exact hdiag x₀
  | succ t =>
      rw [eventTriggeredHeld_succ]
      split_ifs with htrig
      · exact hdiag _
      · exact htrig

/-- **Equation `(36)`**: At any realized triggering instant `t_k`, `\hat{x}_{t_k} = x_{t_k}`,
and `\hat{x}_t = x_{t_k}` holds throughout `[t_k, t_{k+1})` until the next trigger fires. -/
theorem eventTriggeredHeld_eq_of_triggerTime {n_x n_u n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ) (K : Matrix (Fin n_u) (Fin n_x) ℝ)
    (trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w))
    {k tk : ℕ}
    (htk : triggerTime trigger (eventTriggeredState A B E K trigger x₀ w) k = some tk) :
    eventTriggeredHeld A B E K trigger x₀ w tk =
      eventTriggeredState A B E K trigger x₀ w tk ∧
    ∀ t : ℕ, tk ≤ t →
      (∀ s : ℕ, tk < s → s ≤ t →
        ¬ trigger (eventTriggeredState A B E K trigger x₀ w s)
          (eventTriggeredState A B E K trigger x₀ w tk)) →
      eventTriggeredHeld A B E K trigger x₀ w t =
        eventTriggeredState A B E K trigger x₀ w tk := by
  have hat_tk : eventTriggeredHeld A B E K trigger x₀ w tk =
      eventTriggeredState A B E K trigger x₀ w tk := by
    classical
    induction k generalizing tk with
    | zero =>
        rw [triggerTime_zero, Option.some.injEq] at htk
        subst htk
        rw [eventTriggeredState_zero, eventTriggeredHeld_zero]
    | succ k ih =>
        rw [triggerTime_succ] at htk
        cases hprev : triggerTime trigger (eventTriggeredState A B E K trigger x₀ w) k with
        | none =>
            rw [hprev] at htk
            simp at htk
        | some tk0 =>
            rw [hprev] at htk
            dsimp only at htk
            split_ifs at htk with hex
            obtain ⟨rfl⟩ := Option.some.inj htk
            have hfind_spec := Nat.find_spec hex
            have hfind_min := fun s (hs : s < Nat.find hex) ↦ Nat.find_min hex hs
            have hprev_eq := ih hprev
            have hhold_before : ∀ m : ℕ, tk0 ≤ m → m < Nat.find hex →
                eventTriggeredHeld A B E K trigger x₀ w m =
                  eventTriggeredState A B E K trigger x₀ w tk0 := by
              intro m hm1 hm2
              obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm1
              induction d with
              | zero => simpa using hprev_eq
              | succ d ihd =>
                  have hm_lt : tk0 + d < Nat.find hex := by omega
                  have hnot : ¬ trigger
                      (eventTriggeredState A B E K trigger x₀ w (tk0 + d + 1))
                      (eventTriggeredState A B E K trigger x₀ w tk0) := by
                    intro htr
                    exact hfind_min (tk0 + d + 1) hm2 ⟨by omega, htr⟩
                  have hprev_d := ihd (by omega) hm_lt
                  rw [← Nat.add_assoc, eventTriggeredHeld_succ, hprev_d, ite_eq_right]
                  intro h; exact absurd h hnot
            generalize hN : Nat.find hex = N at hfind_spec hhold_before
            obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_le hfind_spec.1
            have hpred : N = (tk0 + d) + 1 := by omega
            have hbefore := hhold_before (tk0 + d) (by omega) (by omega)
            rw [hpred] at hfind_spec
            have htarget :
                eventTriggeredHeld A B E K trigger x₀ w (tk0 + d + 1) =
                  eventTriggeredState A B E K trigger x₀ w (tk0 + d + 1) := by
              rw [eventTriggeredHeld_succ, hbefore, ite_eq_left]
              exact hfind_spec.2
            have hfind_eq : @Nat.find _ (Classical.decPred _) hex = tk0 + d + 1 := by
              convert hN.trans hpred
            convert htarget using 2
  refine ⟨hat_tk, fun t ht hno ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => simpa using hat_tk
  | succ d ihd =>
      have hprev_d := ihd (by omega) fun s hs1 hs2 ↦ hno s hs1 (by omega)
      have hnot := hno (tk + d + 1) (by omega) le_rfl
      rw [← Nat.add_assoc, eventTriggeredHeld_succ, hprev_d, ite_eq_right]
      intro h; exact absurd h hnot

end

section EventTriggeredProofs

private theorem eventTriggeredPair_prefix {n_x n_u n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (E : Matrix (Fin n_x) (Fin n_w) ℝ) (K : Matrix (Fin n_u) (Fin n_x) ℝ)
    (trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) {k : ℕ}
    (w : Fin (k + 1) → EuclideanSpace ℝ (Fin n_w)) (t : ℕ) (ht : t ≤ k) :
    eventTriggeredPair A B E K trigger x₀ (extendFin w) t =
      eventTriggeredPair A B E K trigger x₀
        (extendFin fun s : Fin k ↦ w s.castSucc) t := by
  induction t with
  | zero => rw [eventTriggeredPair_zero, eventTriggeredPair_zero]
  | succ t ih =>
      have hprev := ih (Nat.le_of_succ_le ht)
      have hw1 : extendFin w t = w ⟨t, Nat.lt_succ_of_lt (Nat.lt_of_succ_le ht)⟩ :=
        extendFin_of_lt w (Nat.lt_succ_of_lt (Nat.lt_of_succ_le ht))
      have hw2 : extendFin (fun s : Fin k ↦ w s.castSucc) t =
          w ⟨t, Nat.lt_succ_of_lt (Nat.lt_of_succ_le ht)⟩ :=
        extendFin_of_lt (fun s : Fin k ↦ w s.castSucc) (Nat.lt_of_succ_le ht)
      rw [eventTriggeredPair_succ, eventTriggeredPair_succ, hprev, hw1, hw2]

private theorem eventTriggered_uub_of_error_factor {n_x n_u n_w n_l n_v : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {E : Matrix (Fin n_x) (Fin n_w) ℝ} {K : Matrix (Fin n_u) (Fin n_x) ℝ}
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ}
    (hSigma : Sigmaw.PosDef) (hABK : Matrix.spectralNorm (A + B * K) < 1)
    (hreach : IsReachable (A + B * K) E) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (L : Matrix (Fin n_l) (Fin n_x) ℝ)
    (D : Matrix (Fin n_x) (Fin n_v) ℝ)
    (v_err : EuclideanSpace ℝ (Fin n_x) → (ℕ → EuclideanSpace ℝ (Fin n_w)) → ℕ →
      EuclideanSpace ℝ (Fin n_v))
    {r σ : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ)
    (hdecomp : ∀ (y₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) (t : ℕ),
      eventTriggeredState A B E K
        (fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖) y₀ w t =
        linStateWithInput (A + B * K) D E y₀ (v_err y₀ w) w t)
    (hbound_err : ∀ (y₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) (τ : ℕ),
      ¬ (σ < ‖L.toEuclideanLin
          (eventTriggeredHeld A B E K
              (fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖) y₀ w τ -
            eventTriggeredState A B E K
              (fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖) y₀ w τ)‖) →
        ‖v_err y₀ w τ‖ ≤ σ)
    (hr_lyap : ε⁻¹ * (discreteLyapunovSeries (A + B * K) E Sigmaw).trace < r ^ 2)
    (hσ_bound :
      Matrix.spectralNorm D * σ ≤
        (1 - Matrix.spectralNorm (A + B * K)) *
          (r - Real.sqrt (ε⁻¹ * (discreteLyapunovSeries (A + B * K) E Sigmaw).trace)))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    ∃ T : ℕ, 0 < T ∧ ∀ t : ℕ, T ≤ t →
      worstCaseCVaR (IidAmbiguitySet t Sigmaw) ε
        (fun w ↦
          ‖eventTriggeredState A B E K
            (fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖) x₀ (extendFin w) t‖ ^ 2 -
          r ^ 2) ≤ 0 := by
  let trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop :=
    fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖
  change ∃ T : ℕ, 0 < T ∧ ∀ t : ℕ, T ≤ t →
    worstCaseCVaR (IidAmbiguitySet t Sigmaw) ε
      (fun w ↦ ‖eventTriggeredState A B E K trigger x₀ (extendFin w) t‖ ^ 2 - r ^ 2) ≤ 0
  have hne := fun t : ℕ ↦ iidAmbiguitySet_nonempty (m := t) hSigma.posSemidef
  by_cases hn_x : n_x = 0
  · subst hn_x
    refine ⟨1, Nat.one_pos, fun t _ ↦ ?_⟩
    refine worstCaseCVaR_le (hne t) ε _ fun P hP ↦ ?_
    have : IsProbabilityMeasure P := (mem_iidAmbiguitySet_iff.mp hP).1
    have hconst : (fun w : Fin t → EuclideanSpace ℝ (Fin n_w) ↦
        ‖eventTriggeredState A B E K trigger x₀ (extendFin w) t‖ ^ 2 - r ^ 2) =
        fun _ ↦ -r ^ 2 := by
      ext w
      have hz : eventTriggeredState A B E K trigger x₀ (extendFin w) t = 0 :=
        Subsingleton.elim _ _
      rw [hz, norm_zero, zero_pow two_ne_zero, zero_sub]
    rw [hconst, cvar_const P hε]
    nlinarith [sq_pos_of_pos hr]
  · have hP_pos := discreteLyapunovSeries_posDef (A + B * K) E hSigma hABK hreach
    have hP_tr_pos : 0 < (discreteLyapunovSeries (A + B * K) E Sigmaw).trace :=
      posDef_trace_pos_of_ne_zero hn_x hP_pos
    set trTerm : ℝ := ε⁻¹ * (discreteLyapunovSeries (A + B * K) E Sigmaw).trace
    have htr_pos : 0 < trTerm := mul_pos (inv_pos.mpr hε.1) hP_tr_pos
    set B₀ : ℝ := Real.sqrt trTerm
    have hB₀_pos : 0 < B₀ := Real.sqrt_pos.mpr htr_pos
    have hB₀_sq : B₀ ^ 2 = trTerm := Real.sq_sqrt htr_pos.le
    have hB₀_lt_r : B₀ < r := by nlinarith [hr_lyap, hB₀_sq, hr, hB₀_pos]
    set Δ : ℝ := r - B₀
    have hΔ_pos : 0 < Δ := sub_pos.mpr hB₀_lt_r
    set α₂ : ℝ := Real.sqrt (B₀ / Δ)
    have hα₂_pos : 0 < α₂ := Real.sqrt_pos.mpr (div_pos hB₀_pos hΔ_pos)
    have hα₂_sq : α₂ ^ 2 = B₀ / Δ := Real.sq_sqrt (div_nonneg hB₀_pos.le hΔ_pos.le)
    have hc_g : 1 + α₂ ^ 2 = r / Δ := by
      rw [hα₂_sq]
      have hne_d : Δ ≠ 0 := hΔ_pos.ne'
      dsimp [Δ]; field_simp; ring
    have hc_z : 1 + α₂⁻¹ ^ 2 = r / B₀ := by
      rw [inv_pow, hα₂_sq]
      have hne_b : B₀ ≠ 0 := hB₀_pos.ne'
      have hne_d : Δ ≠ 0 := hΔ_pos.ne'
      dsimp [Δ]; field_simp; ring
    set a : ℝ := Matrix.spectralNorm (A + B * K)
    have ha_nn : 0 ≤ a := Matrix.spectralNorm_nonneg _
    set C_x : ℝ := r * Δ + r / B₀ * (ε⁻¹ * ‖x₀‖ ^ 2)
    have hCx_pos : 0 < C_x := by
      dsimp [C_x]
      have h1 : 0 < r * Δ := mul_pos hr hΔ_pos
      have h2 : 0 ≤ r / B₀ * (ε⁻¹ * ‖x₀‖ ^ 2) :=
        mul_nonneg (div_nonneg hr.le hB₀_pos.le)
          (mul_nonneg (inv_nonneg.mpr hε.1.le) (sq_nonneg _))
      linarith
    have htend : Tendsto (fun t : ℕ ↦ C_x * a ^ t) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha_nn hABK).const_mul C_x
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend (2 * r * Δ) (by positivity)
    have hdiag : ∀ x : EuclideanSpace ℝ (Fin n_x), ¬ trigger x x := fun x ↦ by
      simp [trigger, hσ]
    refine ⟨N + 1, Nat.succ_pos N, fun t ht ↦ ?_⟩
    have hdist := hN t (Nat.le_of_succ_le ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hCx_pos.le (pow_nonneg ha_nn t))] at hdist
    refine worstCaseCVaR_le (hne t) ε _ fun P hP ↦ ?_
    have : IsProbabilityMeasure P := (mem_iidAmbiguitySet_iff.mp hP).1
    let b_t : EuclideanSpace ℝ (Fin n_x) := ((A + B * K) ^ t).toEuclideanLin x₀
    let H_t : Matrix (Fin n_x) (Fin t × Fin n_w) ℝ := blockControllabilityMatrix (A + B * K) E t
    have hmeas_x : Measurable (fun w : Fin t → EuclideanSpace ℝ (Fin n_w) ↦
        ‖eventTriggeredState A B E K trigger x₀ (extendFin w) t‖ ^ 2) :=
      (continuous_norm.pow 2).measurable.comp
        (measurable_fst.comp (measurable_eventTriggeredPair_norm_trigger A B E K L σ x₀ t))
    set c_const : ℝ := r * Δ * (1 - a ^ t) ^ 2
    have hpoint : ∀ w : Fin t → EuclideanSpace ℝ (Fin n_w),
        ‖eventTriggeredState A B E K trigger x₀ (extendFin w) t‖ ^ 2 ≤
          (r / B₀) * ‖H_t.toEuclideanLin (flattenVec w) + b_t‖ ^ 2 + c_const := by
      intro w
      have hrew : eventTriggeredState A B E K trigger x₀ (extendFin w) t =
          (blockControllabilityMatrix (A + B * K) D t).toEuclideanLin
              (flattenVec fun s : Fin t ↦ v_err x₀ (extendFin w) s.1) +
            (H_t.toEuclideanLin (flattenVec w) + b_t) := by
        rw [hdecomp x₀ (extendFin w) t, linStateWithInput_extendFin_eq]
        dsimp [b_t, H_t]
        abel
      rw [hrew]
      have hsp := norm_add_sq_le_of_pos
        ((blockControllabilityMatrix (A + B * K) D t).toEuclideanLin
          (flattenVec fun s : Fin t ↦ v_err x₀ (extendFin w) s.1))
        (H_t.toEuclideanLin (flattenVec w) + b_t) hα₂_pos
      rw [hc_g, hc_z] at hsp
      have hv_le : ∀ τ : ℕ, ‖v_err x₀ (extendFin w) τ‖ ≤ σ := fun τ ↦
        hbound_err x₀ (extendFin w) τ (eventTriggered_not_trigger A B E K trigger hdiag x₀ _ τ)
      have hGv := norm_blockControllability_input_sq_le_geom (A + B * K) D hABK
        hσ_bound hv_le t
      have hm := mul_le_mul_of_nonneg_left hGv (div_nonneg hr.le hΔ_pos.le)
      have hsimp : r / Δ * ((1 - a ^ t) ^ 2 * Δ ^ 2) = c_const := by
        have hne_d : Δ ≠ 0 := hΔ_pos.ne'
        dsimp [c_const, a]
        field_simp
      linarith
    have hint_Z := integrable_iid_shifted_quadratic hP H_t b_t
    have hint_rhs : Integrable (fun w : Fin t → EuclideanSpace ℝ (Fin n_w) ↦
        (r / B₀) * ‖H_t.toEuclideanLin (flattenVec w) + b_t‖ ^ 2 + c_const) P :=
      (hint_Z.const_mul _).add (integrable_const _)
    have hint_lhs : Integrable (fun w : Fin t → EuclideanSpace ℝ (Fin n_w) ↦
        ‖eventTriggeredState A B E K trigger x₀ (extendFin w) t‖ ^ 2) P := by
      refine hint_rhs.mono' hmeas_x.aestronglyMeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpoint w
    have hfn : (fun w : Fin t → EuclideanSpace ℝ (Fin n_w) ↦
        ‖eventTriggeredState A B E K trigger x₀ (extendFin w) t‖ ^ 2 - r ^ 2) =
        fun w ↦ ‖eventTriggeredState A B E K trigger x₀ (extendFin w) t‖ ^ 2 + (-r ^ 2) := by
      ext w; ring
    rw [hfn, cvar_add_const hint_lhs hε (-r ^ 2)]
    have hmon := cvar_monotone hint_lhs hint_rhs hε (Filter.Eventually.of_forall hpoint)
    have hadd := cvar_add_const (hint_Z.const_mul (r / B₀)) hε c_const
    have hsmul := cvar_smul_nonneg hint_Z hε (div_nonneg hr.le hB₀_pos.le)
    have hZ_cvar := cvar_iid_shifted_quadratic_le hSigma.posSemidef hε hP H_t b_t
    have htr_le := trace_kronecker_blockControllability_le_lyapunov
      (A + B * K) E hSigma.posSemidef hABK t
    have hbt_sq : ‖b_t‖ ^ 2 ≤ (a ^ t) ^ 2 * ‖x₀‖ ^ 2 := by
      have hn := (Matrix.norm_toEuclideanLin_le_spectralNorm ((A + B * K) ^ t) x₀).trans
        (mul_le_mul_of_nonneg_right (spectralNorm_pow_le (A + B * K) t) (norm_nonneg x₀))
      calc
        ‖b_t‖ ^ 2 ≤ (a ^ t * ‖x₀‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
        _ = (a ^ t) ^ 2 * ‖x₀‖ ^ 2 := by ring
    have hZ_le : cvar P ε (fun w ↦ ‖H_t.toEuclideanLin (flattenVec w) + b_t‖ ^ 2) ≤
        B₀ ^ 2 + (ε⁻¹ * ‖x₀‖ ^ 2) * (a ^ t) ^ 2 := by
      have hsum_le : (((1 : Matrix (Fin t) (Fin t) ℝ) ⊗ₖ Sigmaw) * H_tᵀ * H_t).trace + ‖b_t‖ ^ 2 ≤
          (discreteLyapunovSeries (A + B * K) E Sigmaw).trace + (a ^ t) ^ 2 * ‖x₀‖ ^ 2 :=
        add_le_add htr_le hbt_sq
      have hm := hZ_cvar.trans (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hε.1.le))
      have hrw : ε⁻¹ *
          ((discreteLyapunovSeries (A + B * K) E Sigmaw).trace + (a ^ t) ^ 2 * ‖x₀‖ ^ 2) =
          B₀ ^ 2 + (ε⁻¹ * ‖x₀‖ ^ 2) * (a ^ t) ^ 2 := by
        rw [hB₀_sq]
        dsimp [trTerm]
        ring
      linarith
    have hmZ := mul_le_mul_of_nonneg_left hZ_le (div_nonneg hr.le hB₀_pos.le)
    have hmul_B₀ : r / B₀ * (B₀ ^ 2 + (ε⁻¹ * ‖x₀‖ ^ 2) * (a ^ t) ^ 2) =
        r * B₀ + (r / B₀ * (ε⁻¹ * ‖x₀‖ ^ 2)) * (a ^ t) ^ 2 := by
      have hne_b : B₀ ≠ 0 := hB₀_pos.ne'
      field_simp
    have hB₀_eq : B₀ = r - Δ := by dsimp [Δ]; ring
    have hpoly : r * B₀ + (r / B₀ * (ε⁻¹ * ‖x₀‖ ^ 2)) * (a ^ t) ^ 2 + c_const - r ^ 2 =
        a ^ t * (C_x * a ^ t - 2 * r * Δ) := by
      dsimp [c_const, C_x]
      rw [hB₀_eq]
      ring
    have hprod_le : a ^ t * (C_x * a ^ t - 2 * r * Δ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ha_nn t) (by linarith)
    linarith

private theorem eventTriggeredState_norm_sq_le {n_x n_u n_w n_l n_v : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {E : Matrix (Fin n_x) (Fin n_w) ℝ} {K : Matrix (Fin n_u) (Fin n_x) ℝ}
    (hABK : Matrix.spectralNorm (A + B * K) < 1)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (L : Matrix (Fin n_l) (Fin n_x) ℝ)
    (D : Matrix (Fin n_x) (Fin n_v) ℝ)
    (v_err : EuclideanSpace ℝ (Fin n_x) → (ℕ → EuclideanSpace ℝ (Fin n_w)) → ℕ →
      EuclideanSpace ℝ (Fin n_v))
    (hdecomp : ∀ (y₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) (t : ℕ),
      eventTriggeredState A B E K
        (fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖) y₀ w t =
        linStateWithInput (A + B * K) D E y₀ (v_err y₀ w) w t)
    (hbound_err : ∀ (y₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) (τ : ℕ),
      ¬ (σ < ‖L.toEuclideanLin
          (eventTriggeredHeld A B E K
              (fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖) y₀ w τ -
            eventTriggeredState A B E K
              (fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖) y₀ w τ)‖) →
        ‖v_err y₀ w τ‖ ≤ σ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (m : ℕ) (w : Fin m → EuclideanSpace ℝ (Fin n_w)) :
    ‖eventTriggeredState A B E K
      (fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖) x₀ (extendFin w) m‖ ^ 2 ≤
      4 * ‖(blockControllabilityMatrix (A + B * K) E m).toEuclideanLin (flattenVec w)‖ ^ 2 +
        2 * (‖((A + B * K) ^ m).toEuclideanLin x₀‖ ^ 2 +
          2 * ((Matrix.spectralNorm D / (1 - Matrix.spectralNorm (A + B * K))) ^ 2 * σ ^ 2)) := by
  let trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop :=
    fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖
  have hdiag : ∀ x : EuclideanSpace ℝ (Fin n_x), ¬ trigger x x := fun x ↦ by simp [trigger, hσ]
  rw [hdecomp x₀ (extendFin w) m, linStateWithInput_extendFin_eq, add_assoc]
  have hsp1 := norm_add_sq_le_of_pos (((A + B * K) ^ m).toEuclideanLin x₀)
    ((blockControllabilityMatrix (A + B * K) D m).toEuclideanLin
        (flattenVec fun s : Fin m ↦ v_err x₀ (extendFin w) s.1) +
      (blockControllabilityMatrix (A + B * K) E m).toEuclideanLin (flattenVec w)) zero_lt_one
  have hsp2 := norm_add_sq_le_of_pos
    ((blockControllabilityMatrix (A + B * K) D m).toEuclideanLin
      (flattenVec fun s : Fin m ↦ v_err x₀ (extendFin w) s.1))
    ((blockControllabilityMatrix (A + B * K) E m).toEuclideanLin (flattenVec w)) zero_lt_one
  have h2a : (1 : ℝ) + 1⁻¹ ^ 2 = 2 := by norm_num
  have h2b : (1 : ℝ) + 1 ^ 2 = 2 := by norm_num
  rw [h2a, h2b] at hsp1 hsp2
  have hGv := norm_blockControllability_input_sq_le_of_bound (A + B * K) D hABK hσ
    (fun τ ↦ hbound_err x₀ (extendFin w) τ
      (eventTriggered_not_trigger A B E K trigger hdiag x₀ _ τ)) m
  linarith

private theorem eventTriggered_inv_step {n_x n_u n_w n_l n_v : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {E : Matrix (Fin n_x) (Fin n_w) ℝ} {K : Matrix (Fin n_u) (Fin n_x) ℝ}
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ}
    (hSigma : Sigmaw.PosDef) (hABK : Matrix.spectralNorm (A + B * K) < 1)
    {ε r σ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 ≤ σ)
    (L : Matrix (Fin n_l) (Fin n_x) ℝ)
    (D : Matrix (Fin n_x) (Fin n_v) ℝ)
    (v_err : EuclideanSpace ℝ (Fin n_x) → (ℕ → EuclideanSpace ℝ (Fin n_w)) → ℕ →
      EuclideanSpace ℝ (Fin n_v))
    (hdecomp : ∀ (y₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) (t : ℕ),
      eventTriggeredState A B E K
        (fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖) y₀ w t =
        linStateWithInput (A + B * K) D E y₀ (v_err y₀ w) w t)
    (hbound_err : ∀ (y₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) (τ : ℕ),
      ¬ (σ < ‖L.toEuclideanLin
          (eventTriggeredHeld A B E K
              (fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖) y₀ w τ -
            eventTriggeredState A B E K
              (fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖) y₀ w τ)‖) →
        ‖v_err y₀ w τ‖ ≤ σ)
    (hr_bound :
      (1 - Matrix.spectralNorm (A + B * K))⁻¹ ^ 2 *
        (Matrix.spectralNorm D * σ +
          Real.sqrt (ε⁻¹ * (Sigmaw * Eᵀ * E).trace)) ^ 2 ≤ r ^ 2)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (k : ℕ)
    (ih : worstCaseCVaR (IidAmbiguitySet k Sigmaw) ε
      (fun w ↦ ‖eventTriggeredState A B E K
        (fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖) x₀ (extendFin w) k‖ ^ 2) ≤ r ^ 2) :
    worstCaseCVaR (IidAmbiguitySet (k + 1) Sigmaw) ε
      (fun w ↦
        ‖eventTriggeredState A B E K
          (fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖) x₀ (extendFin w) (k + 1)‖ ^ 2) ≤
      r ^ 2 := by
  let trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop :=
    fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖
  have hdiag : ∀ x : EuclideanSpace ℝ (Fin n_x), ¬ trigger x x := fun x ↦ by simp [trigger, hσ]
  have h1m_pos : 0 < 1 - Matrix.spectralNorm (A + B * K) := sub_pos.mpr hABK
  have hAnn : 0 ≤ Matrix.spectralNorm (A + B * K) := Matrix.spectralNorm_nonneg _
  have hDnn : 0 ≤ Matrix.spectralNorm D := Matrix.spectralNorm_nonneg D
  set trE : ℝ := ε⁻¹ * (Sigmaw * Eᵀ * E).trace
  have htrE_nn : 0 ≤ trE := by
    have h0 := worstCaseCVaR_zero_mean_quadratic_eq hSigma.posSemidef hε E
    obtain ⟨Q₀, hQ₀⟩ := momentAmbiguitySet_nonempty (n := n_w) hSigma.posSemidef
    have : IsProbabilityMeasure Q₀ := (mem_momentAmbiguitySet_iff.mp hQ₀).1
    have hint0 := integrable_quadratic_loss_of_mem_momentAmbiguitySet hQ₀ E 0 0
    simp only [add_zero] at hint0
    have hge := integral_le_cvar hint0 hε
    have hpos_int : 0 ≤ ∫ ξ : EuclideanSpace ℝ (Fin n_w), ‖E.toEuclideanLin ξ‖ ^ 2 ∂Q₀ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hbdd : BddAbove ((fun Q ↦ cvar Q ε (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦
        ‖E.toEuclideanLin ξ‖ ^ 2)) '' MomentAmbiguitySet 0 Sigmaw) := by
      refine ⟨trE, ?_⟩
      rintro _ ⟨Q, hQ, rfl⟩
      have : IsProbabilityMeasure Q := (mem_momentAmbiguitySet_iff.mp hQ).1
      have hintQ := integrable_quadratic_loss_of_mem_momentAmbiguitySet hQ E 0 0
      simp only [add_zero] at hintQ
      have hobj := cvar_le_obj hintQ hε 0
      have hmax : (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦
          max (‖E.toEuclideanLin ξ‖ ^ 2 - 0) 0) = fun ξ ↦ ‖E.toEuclideanLin ξ‖ ^ 2 := by
        ext ξ; simp
      rw [hmax, zero_add] at hobj
      have hexp := integral_quadratic_loss_of_mem_momentAmbiguitySet hQ E 0 0
      simp only [add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at hexp
      rw [hexp] at hobj; exact hobj
    have hnonneg := (hpos_int.trans hge).trans (le_worstCaseCVaR hQ₀ ε _ hbdd)
    rw [h0] at hnonneg; exact hnonneg
  set a : ℝ := Matrix.spectralNorm D * σ
  set b : ℝ := Real.sqrt trE
  have ha_nn : 0 ≤ a := mul_nonneg hDnn hσ
  have hb_nn : 0 ≤ b := Real.sqrt_nonneg trE
  have hb_sq : b ^ 2 = trE := Real.sq_sqrt htrE_nn
  have hab_bound : (1 - Matrix.spectralNorm (A + B * K))⁻¹ * (a + b) ^ 2 ≤
      (1 - Matrix.spectralNorm (A + B * K)) * r ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hr_bound
      (sq_nonneg (1 - Matrix.spectralNorm (A + B * K)))
    have h1 : 1 - Matrix.spectralNorm (A + B * K) ≠ 0 := h1m_pos.ne'
    have hlhs : (1 - Matrix.spectralNorm (A + B * K)) ^ 2 *
        ((1 - Matrix.spectralNorm (A + B * K))⁻¹ ^ 2 * (a + b) ^ 2) = (a + b) ^ 2 := by
      field_simp
    rw [hlhs] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h1m_pos.le)
    have hrhs : (1 - Matrix.spectralNorm (A + B * K))⁻¹ *
        ((1 - Matrix.spectralNorm (A + B * K)) ^ 2 * r ^ 2) =
        (1 - Matrix.spectralNorm (A + B * K)) * r ^ 2 := by
      field_simp
    rw [hrhs] at hmul2
    exact hmul2
  have hne := iidAmbiguitySet_nonempty (m := k + 1) hSigma.posSemidef
  refine worstCaseCVaR_le hne ε _ fun P hP ↦ ?_
  have : IsProbabilityMeasure P := (mem_iidAmbiguitySet_iff.mp hP).1
  let π_init : (Fin (k + 1) → EuclideanSpace ℝ (Fin n_w)) →
      (Fin k → EuclideanSpace ℝ (Fin n_w)) := fun w s ↦ w s.castSucc
  let π_last : (Fin (k + 1) → EuclideanSpace ℝ (Fin n_w)) →
      EuclideanSpace ℝ (Fin n_w) := fun w ↦ w (Fin.last k)
  have hmeas_init : Measurable π_init :=
    (continuous_pi fun s : Fin k ↦ continuous_apply s.castSucc).measurable
  have hmeas_last : Measurable π_last := measurable_pi_apply (Fin.last k)
  have hP_init : P.map π_init ∈ IidAmbiguitySet k Sigmaw := map_init_mem_iidAmbiguitySet hP
  have hP_last : P.map π_last ∈ MomentAmbiguitySet 0 Sigmaw := map_last_mem_momentAmbiguitySet hP
  have : IsProbabilityMeasure (P.map π_init) := (mem_iidAmbiguitySet_iff.mp hP_init).1
  have : IsProbabilityMeasure (P.map π_last) := (mem_momentAmbiguitySet_iff.mp hP_last).1
  have hmeas_xk : Measurable (fun w' : Fin k → EuclideanSpace ℝ (Fin n_w) ↦
      ‖eventTriggeredState A B E K trigger x₀ (extendFin w') k‖ ^ 2) :=
    (continuous_norm.pow 2).measurable.comp
      (measurable_fst.comp (measurable_eventTriggeredPair_norm_trigger A B E K L σ x₀ k))
  have hmeas_xk1 : Measurable (fun w : Fin (k + 1) → EuclideanSpace ℝ (Fin n_w) ↦
      ‖eventTriggeredState A B E K trigger x₀ (extendFin w) (k + 1)‖ ^ 2) :=
    (continuous_norm.pow 2).measurable.comp
      (measurable_fst.comp (measurable_eventTriggeredPair_norm_trigger A B E K L σ x₀ (k + 1)))
  have hint_init_map : Integrable (fun w' : Fin k → EuclideanSpace ℝ (Fin n_w) ↦
      ‖eventTriggeredState A B E K trigger x₀ (extendFin w') k‖ ^ 2) (P.map π_init) := by
    have hint_Hk := integrable_blockControllability_norm_sq (A + B * K) E hP_init
    set Ck : ℝ := 2 * (‖((A + B * K) ^ k).toEuclideanLin x₀‖ ^ 2 +
      2 * ((Matrix.spectralNorm D / (1 - Matrix.spectralNorm (A + B * K))) ^ 2 * σ ^ 2))
    refine ((hint_Hk.const_mul 4).add (integrable_const Ck)).mono'
      hmeas_xk.aestronglyMeasurable (Filter.Eventually.of_forall fun w' ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact eventTriggeredState_norm_sq_le hABK hσ L D v_err hdecomp hbound_err x₀ k w'
  have hint_L1_base : Integrable (fun w : Fin (k + 1) → EuclideanSpace ℝ (Fin n_w) ↦
      ‖eventTriggeredState A B E K trigger x₀ (extendFin (π_init w)) k‖ ^ 2) P :=
    (integrable_map_measure hmeas_xk.aestronglyMeasurable hmeas_init.aemeasurable).mp hint_init_map
  have hint_last_map : Integrable (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦
      ‖E.toEuclideanLin ξ‖ ^ 2) (P.map π_last) := by
    have h := integrable_quadratic_loss_of_mem_momentAmbiguitySet hP_last E 0 0
    simpa only [add_zero] using h
  have hint_L2_base : Integrable (fun w : Fin (k + 1) → EuclideanSpace ℝ (Fin n_w) ↦
      ‖E.toEuclideanLin (π_last w)‖ ^ 2) P :=
    (integrable_map_measure
      (continuous_euclidean_norm_sq (continuous_toEuclideanLin E)).aestronglyMeasurable
      hmeas_last.aemeasurable).mp hint_last_map
  have hint_lhs : Integrable (fun w : Fin (k + 1) → EuclideanSpace ℝ (Fin n_w) ↦
      ‖eventTriggeredState A B E K trigger x₀ (extendFin w) (k + 1)‖ ^ 2) P := by
    have hint_Hk1 := integrable_blockControllability_norm_sq (A + B * K) E hP
    set Ck1 : ℝ := 2 * (‖((A + B * K) ^ (k + 1)).toEuclideanLin x₀‖ ^ 2 +
      2 * ((Matrix.spectralNorm D / (1 - Matrix.spectralNorm (A + B * K))) ^ 2 * σ ^ 2))
    refine ((hint_Hk1.const_mul 4).add (integrable_const Ck1)).mono'
      hmeas_xk1.aestronglyMeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact eventTriggeredState_norm_sq_le hABK hσ L D v_err hdecomp hbound_err x₀ (k + 1) w
  obtain ⟨c_err, c_w, hc_err_nn, hc_w_nn, hae_cw, hbound_cw⟩ :
      ∃ c_err c_w : ℝ, 0 ≤ c_err ∧ 0 ≤ c_w ∧
        (∀ᵐ w ∂P,
          ‖D.toEuclideanLin (v_err x₀ (extendFin w) k) + E.toEuclideanLin (π_last w)‖ ^ 2 ≤
            c_err * a ^ 2 + c_w * ‖E.toEuclideanLin (π_last w)‖ ^ 2) ∧
        c_err * a ^ 2 + c_w * trE ≤ (a + b) ^ 2 := by
    rcases ha_nn.eq_or_lt with ha0 | ha_pos
    · refine ⟨0, 1, le_rfl, zero_le_one, Filter.Eventually.of_forall fun w ↦ ?_, ?_⟩
      · have hu := hbound_err x₀ (extendFin w) k
          (eventTriggered_not_trigger A B E K trigger hdiag x₀ _ k)
        have hDu0 : D.toEuclideanLin (v_err x₀ (extendFin w) k) = 0 := norm_le_zero_iff.mp (by
          have h1 := (Matrix.norm_toEuclideanLin_le_spectralNorm D _).trans
            (mul_le_mul_of_nonneg_left hu hDnn)
          dsimp [a] at ha0; linarith)
        rw [hDu0, zero_add]; ring_nf; exact le_rfl
      · rw [← ha0, zero_add, hb_sq]; ring_nf; exact le_rfl
    · rcases hb_nn.eq_or_lt with hb0 | hb_pos
      · have htr0 : trE = 0 := by rw [← hb_sq, ← hb0]; norm_num
        have htrE_zero : (Sigmaw * Eᵀ * E).trace = 0 := by
          dsimp [trE] at htr0
          exact (mul_eq_zero.mp htr0).resolve_left (inv_ne_zero hε.1.ne')
        have hexpE := integral_quadratic_loss_of_mem_momentAmbiguitySet hP_last E 0 0
        simp only [add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, htrE_zero] at hexpE
        have hae_map : ∀ᵐ ξ ∂(P.map π_last), ‖E.toEuclideanLin ξ‖ ^ 2 = 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_last_map).mp hexpE
        have hae_P : ∀ᵐ w ∂P, ‖E.toEuclideanLin (π_last w)‖ ^ 2 = 0 := by
          have hset : MeasurableSet {ξ : EuclideanSpace ℝ (Fin n_w) |
              ‖E.toEuclideanLin ξ‖ ^ 2 = 0} :=
            measurableSet_eq_fun
              (continuous_euclidean_norm_sq (continuous_toEuclideanLin E)).measurable
              measurable_const
          exact (ae_map_iff hmeas_last.aemeasurable hset).mp hae_map
        refine ⟨1, 0, zero_le_one, le_rfl, ?_, ?_⟩
        · filter_upwards [hae_P] with w hw
          have hE0 : E.toEuclideanLin (π_last w) = 0 :=
            norm_eq_zero.mp (sq_eq_zero_iff.mp hw)
          rw [hE0, add_zero, one_mul, zero_mul, add_zero]
          have hu := hbound_err x₀ (extendFin w) k
            (eventTriggered_not_trigger A B E K trigger hdiag x₀ _ k)
          have h1 := (Matrix.norm_toEuclideanLin_le_spectralNorm D _).trans
            (mul_le_mul_of_nonneg_left hu hDnn)
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        · rw [← hb0, add_zero, htr0, mul_zero, add_zero, one_mul]
      · set α₂ : ℝ := Real.sqrt (b / a)
        have hα₂_pos : 0 < α₂ := Real.sqrt_pos.mpr (div_pos hb_pos ha_pos)
        have hα₂_sq : α₂ ^ 2 = b / a := Real.sq_sqrt (div_nonneg hb_nn ha_nn)
        refine ⟨1 + α₂ ^ 2, 1 + α₂⁻¹ ^ 2, by positivity, by positivity,
          Filter.Eventually.of_forall fun w ↦ ?_, ?_⟩
        · have hu := hbound_err x₀ (extendFin w) k
            (eventTriggered_not_trigger A B E K trigger hdiag x₀ _ k)
          have hsp := norm_add_sq_le_of_pos (D.toEuclideanLin (v_err x₀ (extendFin w) k))
            (E.toEuclideanLin (π_last w)) hα₂_pos
          have hDu_sq : ‖D.toEuclideanLin (v_err x₀ (extendFin w) k)‖ ^ 2 ≤ a ^ 2 := by
            have h1 := (Matrix.norm_toEuclideanLin_le_spectralNorm D _).trans
              (mul_le_mul_of_nonneg_left hu hDnn)
            exact pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg α₂]
        · rw [← hb_sq, inv_pow, hα₂_sq]
          have ha_ne : a ≠ 0 := ha_pos.ne'
          have hb_ne : b ≠ 0 := hb_pos.ne'
          field_simp; ring_nf; exact le_rfl
  have hstep_ae :
      (fun w : Fin (k + 1) → EuclideanSpace ℝ (Fin n_w) ↦
        ‖eventTriggeredState A B E K trigger x₀ (extendFin w) (k + 1)‖ ^ 2) ≤ᵐ[P]
      fun w ↦
        (Matrix.spectralNorm (A + B * K) *
            ‖eventTriggeredState A B E K trigger x₀ (extendFin (π_init w)) k‖ ^ 2 +
          (1 - Matrix.spectralNorm (A + B * K))⁻¹ * c_w *
            ‖E.toEuclideanLin (π_last w)‖ ^ 2) +
        (1 - Matrix.spectralNorm (A + B * K))⁻¹ * (c_err * a ^ 2) := by
    filter_upwards [hae_cw] with w hw
    have hx_split :
        eventTriggeredState A B E K trigger x₀ (extendFin w) (k + 1) =
          (A + B * K).toEuclideanLin
              (eventTriggeredState A B E K trigger x₀ (extendFin (π_init w)) k) +
            (D.toEuclideanLin (v_err x₀ (extendFin w) k) + E.toEuclideanLin (π_last w)) := by
      rw [hdecomp x₀ (extendFin w) (k + 1), linStateWithInput_succ, ← hdecomp x₀ (extendFin w) k]
      have hpref : eventTriggeredState A B E K trigger x₀ (extendFin w) k =
          eventTriggeredState A B E K trigger x₀ (extendFin (π_init w)) k :=
        congrArg Prod.fst (eventTriggeredPair_prefix A B E K trigger x₀ w k le_rfl)
      have hwlast : extendFin w k = π_last w := by
        rw [extendFin_of_lt w (Nat.lt_succ_self k)]; rfl
      rw [hpref, hwlast, add_assoc]
    rw [hx_split]
    have hnorm_sp := norm_mulVec_add_sq_le (A + B * K) hABK
      (eventTriggeredState A B E K trigger x₀ (extendFin (π_init w)) k)
      (D.toEuclideanLin (v_err x₀ (extendFin w) k) + E.toEuclideanLin (π_last w))
    have hmul_w := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr h1m_pos.le)
    linarith
  let L1 : (Fin (k + 1) → EuclideanSpace ℝ (Fin n_w)) → ℝ :=
    fun w ↦ Matrix.spectralNorm (A + B * K) *
      ‖eventTriggeredState A B E K trigger x₀ (extendFin (π_init w)) k‖ ^ 2
  let L2 : (Fin (k + 1) → EuclideanSpace ℝ (Fin n_w)) → ℝ :=
    fun w ↦ (1 - Matrix.spectralNorm (A + B * K))⁻¹ * c_w *
      ‖E.toEuclideanLin (π_last w)‖ ^ 2
  have hint_L1 : Integrable L1 P := hint_L1_base.const_mul _
  have hint_L2 : Integrable L2 P := hint_L2_base.const_mul _
  have hmon := cvar_monotone hint_lhs
    ((hint_L1.add hint_L2).add (integrable_const _)) hε hstep_ae
  have hadd := cvar_add_const (hint_L1.add hint_L2) hε
    ((1 - Matrix.spectralNorm (A + B * K))⁻¹ * (c_err * a ^ 2))
  have hsub := cvar_subadditive hint_L1 hint_L2 hε
  have hsmul1 := cvar_smul_nonneg hint_L1_base hε hAnn
  have hsmul2 := cvar_smul_nonneg hint_L2_base hε
    (mul_nonneg (inv_nonneg.mpr h1m_pos.le) hc_w_nn)
  have hcvar1 : cvar P ε (fun w ↦
      ‖eventTriggeredState A B E K trigger x₀ (extendFin (π_init w)) k‖ ^ 2) ≤ r ^ 2 := by
    have hmap := cvar_map hmeas_init hint_init_map ε
    have hbdd_k : BddAbove ((fun Q ↦ cvar Q ε (fun w' ↦
        ‖eventTriggeredState A B E K trigger x₀ (extendFin w') k‖ ^ 2)) ''
        IidAmbiguitySet k Sigmaw) := by
      refine ⟨2 * (‖((A + B * K) ^ k).toEuclideanLin x₀‖ ^ 2 +
        2 * ((Matrix.spectralNorm D / (1 - Matrix.spectralNorm (A + B * K))) ^ 2 * σ ^ 2)) +
        4 * (ε⁻¹ * (discreteLyapunovSeries (A + B * K) E Sigmaw).trace), ?_⟩
      rintro _ ⟨Q, hQ, rfl⟩
      have : IsProbabilityMeasure Q := (mem_iidAmbiguitySet_iff.mp hQ).1
      have hint_HQ := integrable_blockControllability_norm_sq (A + B * K) E hQ
      set CQ : ℝ := 2 * (‖((A + B * K) ^ k).toEuclideanLin x₀‖ ^ 2 +
        2 * ((Matrix.spectralNorm D / (1 - Matrix.spectralNorm (A + B * K))) ^ 2 * σ ^ 2))
      have hint_LQ : Integrable (fun w' : Fin k → EuclideanSpace ℝ (Fin n_w) ↦
          ‖eventTriggeredState A B E K trigger x₀ (extendFin w') k‖ ^ 2) Q := by
        refine ((hint_HQ.const_mul 4).add (integrable_const CQ)).mono'
          hmeas_xk.aestronglyMeasurable (Filter.Eventually.of_forall fun w' ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact eventTriggeredState_norm_sq_le hABK hσ L D v_err hdecomp hbound_err x₀ k w'
      have hm := cvar_monotone hint_LQ
        ((hint_HQ.const_mul 4).add (integrable_const CQ)) hε
        (Filter.Eventually.of_forall fun w' ↦
          eventTriggeredState_norm_sq_le hABK hσ L D v_err hdecomp hbound_err x₀ k w')
      have ha := cvar_add_const (hint_HQ.const_mul 4) hε CQ
      have hs := cvar_smul_nonneg hint_HQ hε (by norm_num : (0 : ℝ) ≤ 4)
      have hH := cvar_blockControllability_le (A + B * K) E hSigma.posSemidef hABK hε hQ
      have hm1 : cvar Q ε (fun w' ↦
          ‖eventTriggeredState A B E K trigger x₀ (extendFin w') k‖ ^ 2) ≤
          4 * cvar Q ε (fun w' ↦
            ‖(blockControllabilityMatrix (A + B * K) E k).toEuclideanLin
              (flattenVec w')‖ ^ 2) + CQ :=
        hm.trans (ha.trans (congrArg (· + CQ) hs)).le
      have hH4 := mul_le_mul_of_nonneg_left hH (by norm_num : (0 : ℝ) ≤ 4)
      dsimp [CQ] at hm1
      linarith
    have hle := le_worstCaseCVaR hP_init ε
      (fun w' ↦ ‖eventTriggeredState A B E K trigger x₀ (extendFin w') k‖ ^ 2) hbdd_k
    change cvar P ε
      ((fun w' ↦ ‖eventTriggeredState A B E K trigger x₀ (extendFin w') k‖ ^ 2) ∘ π_init) ≤ r ^ 2
    rw [← hmap]
    exact hle.trans ih
  have hcvar2 : cvar P ε (fun w ↦ ‖E.toEuclideanLin (π_last w)‖ ^ 2) ≤ trE := by
    have hmap := cvar_map hmeas_last hint_last_map ε
    have hbdd_0 : BddAbove
        ((fun Q ↦ cvar Q ε (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦
          ‖E.toEuclideanLin ξ‖ ^ 2)) '' MomentAmbiguitySet 0 Sigmaw) := by
      refine ⟨trE, ?_⟩
      rintro _ ⟨Q, hQ, rfl⟩
      have : IsProbabilityMeasure Q := (mem_momentAmbiguitySet_iff.mp hQ).1
      have hintQ := integrable_quadratic_loss_of_mem_momentAmbiguitySet hQ E 0 0
      simp only [add_zero] at hintQ
      have hobj := cvar_le_obj hintQ hε 0
      have hmax : (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦
          max (‖E.toEuclideanLin ξ‖ ^ 2 - 0) 0) = fun ξ ↦ ‖E.toEuclideanLin ξ‖ ^ 2 := by
        ext ξ; simp
      rw [hmax, zero_add] at hobj
      have hexp := integral_quadratic_loss_of_mem_momentAmbiguitySet hQ E 0 0
      simp only [add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at hexp
      rw [hexp] at hobj; exact hobj
    have hle := le_worstCaseCVaR hP_last ε
      (fun ξ : EuclideanSpace ℝ (Fin n_w) ↦ ‖E.toEuclideanLin ξ‖ ^ 2) hbdd_0
    rw [worstCaseCVaR_zero_mean_quadratic_eq hSigma.posSemidef hε E] at hle
    change cvar P ε
      ((fun ξ : EuclideanSpace ℝ (Fin n_w) ↦ ‖E.toEuclideanLin ξ‖ ^ 2) ∘ π_last) ≤ trE
    rw [← hmap]
    exact hle
  have hm1 := mul_le_mul_of_nonneg_left hcvar1 hAnn
  have hm2 := mul_le_mul_of_nonneg_left hcvar2 (mul_nonneg (inv_nonneg.mpr h1m_pos.le) hc_w_nn)
  have hm3 := mul_le_mul_of_nonneg_left hbound_cw (inv_nonneg.mpr h1m_pos.le)
  have hring1 : (1 - Matrix.spectralNorm (A + B * K))⁻¹ * c_w * trE +
      (1 - Matrix.spectralNorm (A + B * K))⁻¹ * (c_err * a ^ 2) =
      (1 - Matrix.spectralNorm (A + B * K))⁻¹ * (c_err * a ^ 2 + c_w * trE) := by ring
  have hring2 : Matrix.spectralNorm (A + B * K) * r ^ 2 +
      (1 - Matrix.spectralNorm (A + B * K)) * r ^ 2 = r ^ 2 := by ring
  have hmon_pt : cvar P ε (fun w ↦
      ‖eventTriggeredState A B E K trigger x₀ (extendFin w) (k + 1)‖ ^ 2) ≤
      cvar P ε (fun ω ↦ L1 ω + L2 ω +
        (1 - Matrix.spectralNorm (A + B * K))⁻¹ * (c_err * a ^ 2)) := hmon
  have hadd_pt : cvar P ε (fun ω ↦ L1 ω + L2 ω +
      (1 - Matrix.spectralNorm (A + B * K))⁻¹ * (c_err * a ^ 2)) =
      cvar P ε (fun ω ↦ L1 ω + L2 ω) +
        (1 - Matrix.spectralNorm (A + B * K))⁻¹ * (c_err * a ^ 2) := hadd
  dsimp [L1, L2] at hmon_pt hadd_pt hsub
  dsimp [trigger] at hmon_pt
  linarith

private theorem eventTriggered_inv_of_error_factor {n_x n_u n_w n_l n_v : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {E : Matrix (Fin n_x) (Fin n_w) ℝ} {K : Matrix (Fin n_u) (Fin n_x) ℝ}
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ}
    (hSigma : Sigmaw.PosDef) (hABK : Matrix.spectralNorm (A + B * K) < 1)
    {ε r σ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hr : 0 < r) (hσ : 0 ≤ σ)
    (L : Matrix (Fin n_l) (Fin n_x) ℝ)
    (D : Matrix (Fin n_x) (Fin n_v) ℝ)
    (v_err : EuclideanSpace ℝ (Fin n_x) → (ℕ → EuclideanSpace ℝ (Fin n_w)) → ℕ →
      EuclideanSpace ℝ (Fin n_v))
    (hdecomp : ∀ (y₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) (t : ℕ),
      eventTriggeredState A B E K
        (fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖) y₀ w t =
        linStateWithInput (A + B * K) D E y₀ (v_err y₀ w) w t)
    (hbound_err : ∀ (y₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) (τ : ℕ),
      ¬ (σ < ‖L.toEuclideanLin
          (eventTriggeredHeld A B E K
              (fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖) y₀ w τ -
            eventTriggeredState A B E K
              (fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖) y₀ w τ)‖) →
        ‖v_err y₀ w τ‖ ≤ σ)
    (hr_bound :
      (1 - Matrix.spectralNorm (A + B * K))⁻¹ ^ 2 *
        (Matrix.spectralNorm D * σ +
          Real.sqrt (ε⁻¹ * (Sigmaw * Eᵀ * E).trace)) ^ 2 ≤ r ^ 2)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (hx₀ : ‖x₀‖ ^ 2 - r ^ 2 ≤ 0)
    (k : ℕ) (hk : 0 < k) :
    worstCaseCVaR (IidAmbiguitySet k Sigmaw) ε
      (fun w ↦ ‖eventTriggeredState A B E K
        (fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖) x₀ (extendFin w) k‖ ^ 2 - r ^ 2) ≤ 0 := by
  let trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop :=
    fun x xhat ↦ σ < ‖L.toEuclideanLin (xhat - x)‖
  change worstCaseCVaR (IidAmbiguitySet k Sigmaw) ε
    (fun w ↦ ‖eventTriggeredState A B E K trigger x₀ (extendFin w) k‖ ^ 2 - r ^ 2) ≤ 0
  have hr_pos : 0 < r := hr
  have hdiag : ∀ x : EuclideanSpace ℝ (Fin n_x), ¬ trigger x x := fun x ↦ by simp [trigger, hσ]
  have hinv_all : ∀ m : ℕ,
      worstCaseCVaR (IidAmbiguitySet m Sigmaw) ε
        (fun w ↦ ‖eventTriggeredState A B E K trigger x₀ (extendFin w) m‖ ^ 2) ≤ r ^ 2 := by
    intro m
    induction m with
    | zero =>
        have hne0 := iidAmbiguitySet_nonempty (m := 0) hSigma.posSemidef
        refine worstCaseCVaR_le hne0 ε _ fun P hP ↦ ?_
        have : IsProbabilityMeasure P := (mem_iidAmbiguitySet_iff.mp hP).1
        have hconst : (fun w : Fin 0 → EuclideanSpace ℝ (Fin n_w) ↦
            ‖eventTriggeredState A B E K trigger x₀ (extendFin w) 0‖ ^ 2) =
            fun _ ↦ ‖x₀‖ ^ 2 := by
          ext w; rw [eventTriggeredState_zero]
        rw [hconst, cvar_const P hε]; linarith
    | succ m ih =>
        exact eventTriggered_inv_step hSigma hABK hε hσ L D v_err hdecomp hbound_err hr_bound
          x₀ m ih
  have _ := hk
  have hne := iidAmbiguitySet_nonempty (m := k) hSigma.posSemidef
  refine worstCaseCVaR_le hne ε _ fun P hP ↦ ?_
  have : IsProbabilityMeasure P := (mem_iidAmbiguitySet_iff.mp hP).1
  have hmeas_xk : Measurable (fun w : Fin k → EuclideanSpace ℝ (Fin n_w) ↦
      ‖eventTriggeredState A B E K trigger x₀ (extendFin w) k‖ ^ 2) :=
    (continuous_norm.pow 2).measurable.comp
      (measurable_fst.comp (measurable_eventTriggeredPair_norm_trigger A B E K L σ x₀ k))
  have hint_Hk := integrable_blockControllability_norm_sq (A + B * K) E hP
  set Ck : ℝ := 2 * (‖((A + B * K) ^ k).toEuclideanLin x₀‖ ^ 2 +
    2 * ((Matrix.spectralNorm D / (1 - Matrix.spectralNorm (A + B * K))) ^ 2 * σ ^ 2))
  have hint_P : Integrable (fun w : Fin k → EuclideanSpace ℝ (Fin n_w) ↦
      ‖eventTriggeredState A B E K trigger x₀ (extendFin w) k‖ ^ 2) P := by
    refine ((hint_Hk.const_mul 4).add (integrable_const Ck)).mono'
      hmeas_xk.aestronglyMeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact eventTriggeredState_norm_sq_le hABK hσ L D v_err hdecomp hbound_err x₀ k w
  have hfn : (fun w : Fin k → EuclideanSpace ℝ (Fin n_w) ↦
      ‖eventTriggeredState A B E K trigger x₀ (extendFin w) k‖ ^ 2 - r ^ 2) =
      fun w ↦ ‖eventTriggeredState A B E K trigger x₀ (extendFin w) k‖ ^ 2 + (-r ^ 2) := by
    ext w; ring
  rw [hfn, cvar_add_const hint_P hε (-r ^ 2)]
  have hbdd_k : BddAbove ((fun Q ↦ cvar Q ε (fun w ↦
      ‖eventTriggeredState A B E K trigger x₀ (extendFin w) k‖ ^ 2)) ''
      IidAmbiguitySet k Sigmaw) := by
    refine ⟨Ck + 4 * (ε⁻¹ * (discreteLyapunovSeries (A + B * K) E Sigmaw).trace), ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    have : IsProbabilityMeasure Q := (mem_iidAmbiguitySet_iff.mp hQ).1
    have hint_HQ := integrable_blockControllability_norm_sq (A + B * K) E hQ
    have hint_LQ : Integrable (fun w : Fin k → EuclideanSpace ℝ (Fin n_w) ↦
        ‖eventTriggeredState A B E K trigger x₀ (extendFin w) k‖ ^ 2) Q := by
      refine ((hint_HQ.const_mul 4).add (integrable_const Ck)).mono'
        hmeas_xk.aestronglyMeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact eventTriggeredState_norm_sq_le hABK hσ L D v_err hdecomp hbound_err x₀ k w
    have hm := cvar_monotone hint_LQ
      ((hint_HQ.const_mul 4).add (integrable_const Ck)) hε
      (Filter.Eventually.of_forall fun w ↦
        eventTriggeredState_norm_sq_le hABK hσ L D v_err hdecomp hbound_err x₀ k w)
    have ha := cvar_add_const (hint_HQ.const_mul 4) hε Ck
    have hs := cvar_smul_nonneg hint_HQ hε (by norm_num : (0 : ℝ) ≤ 4)
    have hH := cvar_blockControllability_le (A + B * K) E hSigma.posSemidef hABK hε hQ
    have hm1 : cvar Q ε (fun w ↦
        ‖eventTriggeredState A B E K trigger x₀ (extendFin w) k‖ ^ 2) ≤
        4 * cvar Q ε (fun w ↦
          ‖(blockControllabilityMatrix (A + B * K) E k).toEuclideanLin
            (flattenVec w)‖ ^ 2) + Ck :=
      hm.trans (ha.trans (congrArg (· + Ck) hs)).le
    have hH4 := mul_le_mul_of_nonneg_left hH (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  have hle_P := le_worstCaseCVaR hP ε
    (fun w ↦ ‖eventTriggeredState A B E K trigger x₀ (extendFin w) k‖ ^ 2) hbdd_k
  linarith [hinv_all k]

end EventTriggeredProofs

public section

/-! ### 2. Static Event-Triggered Ultimate Boundedness (`Corollaries 5.1–5.2`) -/

/-- **Corollary 5.1 (`cor:et`)**: Under `\|A + B K\| < 1`, `(A + B K, E)` reachable, and
`r^2 > \varepsilon^{-1}\mathrm{Tr}(P)` where `P` solves
`(A+BK)P(A+BK)^\top - P + E\Sigma_w E^\top = 0`, the static state-error trigger
`\phi(x_t, \hat{x}_t) = \|\hat{x}_t - x_t\| > \sigma_1` with `0 \leq \sigma_1` and
`\|B K\| \sigma_1 \leq (1 - \|A + B K\|)(r - \sqrt{\varepsilon^{-1}\mathrm{Tr}(P)})` (`eq. (31)`,
written with cleared denominator so it remains well-defined when `\|B K\| = 0`) guarantees
worst-case CVaR ultimate boundedness with `\{x : \|x\|^2 - r^2 \leq 0\}`. -/
theorem cor_et {n_x n_u n_w : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {E : Matrix (Fin n_x) (Fin n_w) ℝ} {K : Matrix (Fin n_u) (Fin n_x) ℝ}
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ}
    (hSigma : Sigmaw.PosDef) (hABK : Matrix.spectralNorm (A + B * K) < 1)
    (hreach : IsReachable (A + B * K) E) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {r σ₁ : ℝ} (hr : 0 < r) (hσ₁ : 0 ≤ σ₁)
    (hr_bound : ε⁻¹ * (discreteLyapunovSeries (A + B * K) E Sigmaw).trace < r ^ 2)
    (hσ₁_bound : Matrix.spectralNorm (B * K) * σ₁ ≤
      (1 - Matrix.spectralNorm (A + B * K)) *
        (r - Real.sqrt (ε⁻¹ * (discreteLyapunovSeries (A + B * K) E Sigmaw).trace))) :
    let trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop :=
      fun x xhat ↦ σ₁ < ‖xhat - x‖
    ∀ x₀ : EuclideanSpace ℝ (Fin n_x), ∃ T : ℕ, 0 < T ∧ ∀ t : ℕ, T ≤ t →
      worstCaseCVaR (IidAmbiguitySet t Sigmaw) ε
        (fun w ↦ ‖eventTriggeredState A B E K trigger x₀ (extendFin w) t‖ ^ 2 - r ^ 2) ≤ 0 := by
  intro trigger x₀
  let L : Matrix (Fin n_x) (Fin n_x) ℝ := 1
  have htrig_eq : trigger = fun x xhat ↦ σ₁ < ‖L.toEuclideanLin (xhat - x)‖ := by
    ext x xhat; simp [trigger, L]
  rw [htrig_eq]
  exact eventTriggered_uub_of_error_factor hSigma hABK hreach hε L (B * K)
    (eventTriggeredError A B E K (fun x xhat ↦ σ₁ < ‖L.toEuclideanLin (xhat - x)‖))
    hr hσ₁
    (eventTriggeredState_eq_linStateWithInput A B E K
      (fun x xhat ↦ σ₁ < ‖L.toEuclideanLin (xhat - x)‖))
    (fun _ _ _ hnot ↦ by
      rw [not_lt, toEuclideanLin_one] at hnot
      exact hnot)
    hr_bound
    hσ₁_bound
    x₀

/-- **Corollary 5.2 (`cor:et2`)**: Under the hypotheses of `cor_et`, the static control-input-error
trigger `\phi(x_t, \hat{x}_t) = \|K(\hat{x}_t - x_t)\| > \sigma_2` with `0 \leq \sigma_2` and
`\|B\| \sigma_2 \leq (1 - \|A + B K\|)(r - \sqrt{\varepsilon^{-1}\mathrm{Tr}(P)})` (`eq. (32)`,
with cleared denominator) guarantees worst-case CVaR ultimate boundedness with
`\{x : \|x\|^2 - r^2 \leq 0\}`. -/
theorem cor_et2 {n_x n_u n_w : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {E : Matrix (Fin n_x) (Fin n_w) ℝ} {K : Matrix (Fin n_u) (Fin n_x) ℝ}
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ}
    (hSigma : Sigmaw.PosDef) (hABK : Matrix.spectralNorm (A + B * K) < 1)
    (hreach : IsReachable (A + B * K) E) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {r σ₂ : ℝ} (hr : 0 < r) (hσ₂ : 0 ≤ σ₂)
    (hr_bound : ε⁻¹ * (discreteLyapunovSeries (A + B * K) E Sigmaw).trace < r ^ 2)
    (hσ₂_bound : Matrix.spectralNorm B * σ₂ ≤
      (1 - Matrix.spectralNorm (A + B * K)) *
        (r - Real.sqrt (ε⁻¹ * (discreteLyapunovSeries (A + B * K) E Sigmaw).trace))) :
    let trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop :=
      fun x xhat ↦ σ₂ < ‖K.toEuclideanLin (xhat - x)‖
    ∀ x₀ : EuclideanSpace ℝ (Fin n_x), ∃ T : ℕ, 0 < T ∧ ∀ t : ℕ, T ≤ t →
      worstCaseCVaR (IidAmbiguitySet t Sigmaw) ε
        (fun w ↦ ‖eventTriggeredState A B E K trigger x₀ (extendFin w) t‖ ^ 2 - r ^ 2) ≤ 0 := by
  intro trigger x₀
  exact eventTriggered_uub_of_error_factor hSigma hABK hreach hε K B
    (fun y₀ w τ ↦ K.toEuclideanLin
      (eventTriggeredError A B E K (fun x xhat ↦ σ₂ < ‖K.toEuclideanLin (xhat - x)‖) y₀ w τ))
    hr hσ₂
    (fun y₀ w t ↦ by
      rw [eventTriggeredState_eq_linStateWithInput]
      induction t with
      | zero => simp
      | succ t ih =>
          rw [linStateWithInput_succ, linStateWithInput_succ, ih, toEuclideanLin_mul])
    (fun _ _ _ hnot ↦ not_lt.mp hnot)
    hr_bound
    hσ₂_bound
    x₀

/-! ### 3. Static Event-Triggered Positive Invariance (`Corollaries 5.3–5.4`) -/

/-- **Corollary 5.3 (`cor:et3`)**: Under `\|A + B K\| < 1`, `(A + B K, E)` reachable, and
`r^2 > (1 - \|A + B K\|)^{-2} \varepsilon^{-1}\mathrm{Tr}(\Sigma_w E^\top E)`, the static
state-error trigger `\phi(x_t, \hat{x}_t) = \|\hat{x}_t - x_t\| > \sigma_3` with
`0 \leq \sigma_3 \leq \|B K\|^{-1} ((1 - \|A + B K\|) r -`
`\sqrt{\varepsilon^{-1}\mathrm{Tr}(\Sigma_w E^\top E)})`
guarantees worst-case CVaR positive invariance of `\{x : \|x\|^2 - r^2 \leq 0\}`. -/
theorem cor_et3 {n_x n_u n_w : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {E : Matrix (Fin n_x) (Fin n_w) ℝ} {K : Matrix (Fin n_u) (Fin n_x) ℝ}
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ}
    (hSigma : Sigmaw.PosDef) (hABK : Matrix.spectralNorm (A + B * K) < 1)
    (hreach : IsReachable (A + B * K) E) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {r σ₃ : ℝ} (hr : 0 < r) (hσ₃ : 0 ≤ σ₃)
    (hr_bound : (1 - Matrix.spectralNorm (A + B * K))⁻¹ ^ 2 *
      (ε⁻¹ * (Sigmaw * Eᵀ * E).trace) < r ^ 2)
    (hσ₃_bound : σ₃ ≤ (Matrix.spectralNorm (B * K))⁻¹ *
      ((1 - Matrix.spectralNorm (A + B * K)) * r -
        Real.sqrt (ε⁻¹ * (Sigmaw * Eᵀ * E).trace))) :
    let trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop :=
      fun x xhat ↦ σ₃ < ‖xhat - x‖
    ∀ x₀ : EuclideanSpace ℝ (Fin n_x), ‖x₀‖ ^ 2 - r ^ 2 ≤ 0 →
      ∀ k : ℕ, 0 < k →
        worstCaseCVaR (IidAmbiguitySet k Sigmaw) ε
          (fun w ↦ ‖eventTriggeredState A B E K trigger x₀ (extendFin w) k‖ ^ 2 - r ^ 2) ≤ 0 := by
  intro trigger x₀ hx₀ k hk
  have _ := discreteLyapunovSeries_posDef (A + B * K) E hSigma hABK hreach
  have h1m_pos : 0 < 1 - Matrix.spectralNorm (A + B * K) := sub_pos.mpr hABK
  have hBK_nn : 0 ≤ Matrix.spectralNorm (B * K) := Matrix.spectralNorm_nonneg _
  set trE : ℝ := ε⁻¹ * (Sigmaw * Eᵀ * E).trace
  have htrE_le : Real.sqrt trE ≤ (1 - Matrix.spectralNorm (A + B * K)) * r := by
    have hmul : trE ≤ ((1 - Matrix.spectralNorm (A + B * K)) * r) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hr_bound.le
        (sq_nonneg (1 - Matrix.spectralNorm (A + B * K)))
      have hne : 1 - Matrix.spectralNorm (A + B * K) ≠ 0 := h1m_pos.ne'
      have hlhs : (1 - Matrix.spectralNorm (A + B * K)) ^ 2 *
          ((1 - Matrix.spectralNorm (A + B * K))⁻¹ ^ 2 * trE) = trE := by field_simp
      rw [hlhs] at h1
      calc
        trE ≤ (1 - Matrix.spectralNorm (A + B * K)) ^ 2 * r ^ 2 := h1
        _ = ((1 - Matrix.spectralNorm (A + B * K)) * r) ^ 2 := by ring
    exact Real.sqrt_le_iff.mpr ⟨mul_nonneg h1m_pos.le hr.le, hmul⟩
  have hBK_mul : Matrix.spectralNorm (B * K) * σ₃ ≤
      (1 - Matrix.spectralNorm (A + B * K)) * r - Real.sqrt trE :=
    mul_le_of_le_inv_mul_of_nonneg hBK_nn (sub_nonneg.mpr htrE_le) hσ₃_bound
  have hsum_nn : 0 ≤ Matrix.spectralNorm (B * K) * σ₃ + Real.sqrt trE := by positivity
  have hsum_le : Matrix.spectralNorm (B * K) * σ₃ + Real.sqrt trE ≤
      (1 - Matrix.spectralNorm (A + B * K)) * r := by linarith
  have hsq_le : (1 - Matrix.spectralNorm (A + B * K))⁻¹ ^ 2 *
      (Matrix.spectralNorm (B * K) * σ₃ + Real.sqrt trE) ^ 2 ≤ r ^ 2 := by
    have hsq := pow_le_pow_left₀ hsum_nn hsum_le 2
    have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg (1 - Matrix.spectralNorm (A + B * K))⁻¹)
    have hne : 1 - Matrix.spectralNorm (A + B * K) ≠ 0 := h1m_pos.ne'
    have hrhs : (1 - Matrix.spectralNorm (A + B * K))⁻¹ ^ 2 *
        ((1 - Matrix.spectralNorm (A + B * K)) * r) ^ 2 = r ^ 2 := by field_simp
    linarith
  let L : Matrix (Fin n_x) (Fin n_x) ℝ := 1
  have htrig_eq : trigger = fun x xhat ↦ σ₃ < ‖L.toEuclideanLin (xhat - x)‖ := by
    ext x xhat; simp [trigger, L]
  rw [htrig_eq]
  exact eventTriggered_inv_of_error_factor hSigma hABK hε hr hσ₃ L (B * K)
    (eventTriggeredError A B E K (fun x xhat ↦ σ₃ < ‖L.toEuclideanLin (xhat - x)‖))
    (eventTriggeredState_eq_linStateWithInput A B E K
      (fun x xhat ↦ σ₃ < ‖L.toEuclideanLin (xhat - x)‖))
    (fun _ _ _ hnot ↦ by
      rw [not_lt, toEuclideanLin_one] at hnot
      exact hnot)
    hsq_le
    x₀ hx₀ k hk

/-- **Corollary 5.4 (`cor:et4`, repaired static threshold)**: Under the hypotheses of `cor_et3`,
the static control-input-error trigger `\phi(x_t, \hat{x}_t) = \|K(\hat{x}_t - x_t)\| > \sigma_4`
with `0 \leq \sigma_4 \leq \|B\|^{-1} ((1 - \|A + B K\|) r -`
`\sqrt{\varepsilon^{-1}\mathrm{Tr}(\Sigma_w E^\top E)})`
guarantees worst-case CVaR positive invariance of `\{x : \|x\|^2 - r^2 \leq 0\}`. -/
theorem cor_et4 {n_x n_u n_w : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {E : Matrix (Fin n_x) (Fin n_w) ℝ} {K : Matrix (Fin n_u) (Fin n_x) ℝ}
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ}
    (hSigma : Sigmaw.PosDef) (hABK : Matrix.spectralNorm (A + B * K) < 1)
    (hreach : IsReachable (A + B * K) E) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {r σ₄ : ℝ} (hr : 0 < r) (hσ₄ : 0 ≤ σ₄)
    (hr_bound : (1 - Matrix.spectralNorm (A + B * K))⁻¹ ^ 2 *
      (ε⁻¹ * (Sigmaw * Eᵀ * E).trace) < r ^ 2)
    (hσ₄_bound : σ₄ ≤ (Matrix.spectralNorm B)⁻¹ *
      ((1 - Matrix.spectralNorm (A + B * K)) * r -
        Real.sqrt (ε⁻¹ * (Sigmaw * Eᵀ * E).trace))) :
    let trigger : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Prop :=
      fun x xhat ↦ σ₄ < ‖K.toEuclideanLin (xhat - x)‖
    ∀ x₀ : EuclideanSpace ℝ (Fin n_x), ‖x₀‖ ^ 2 - r ^ 2 ≤ 0 →
      ∀ k : ℕ, 0 < k →
        worstCaseCVaR (IidAmbiguitySet k Sigmaw) ε
          (fun w ↦ ‖eventTriggeredState A B E K trigger x₀ (extendFin w) k‖ ^ 2 - r ^ 2) ≤ 0 := by
  intro trigger x₀ hx₀ k hk
  have _ := discreteLyapunovSeries_posDef (A + B * K) E hSigma hABK hreach
  have h1m_pos : 0 < 1 - Matrix.spectralNorm (A + B * K) := sub_pos.mpr hABK
  have hB_nn : 0 ≤ Matrix.spectralNorm B := Matrix.spectralNorm_nonneg _
  set trE : ℝ := ε⁻¹ * (Sigmaw * Eᵀ * E).trace
  have htrE_le : Real.sqrt trE ≤ (1 - Matrix.spectralNorm (A + B * K)) * r := by
    have hmul : trE ≤ ((1 - Matrix.spectralNorm (A + B * K)) * r) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hr_bound.le
        (sq_nonneg (1 - Matrix.spectralNorm (A + B * K)))
      have hne : 1 - Matrix.spectralNorm (A + B * K) ≠ 0 := h1m_pos.ne'
      have hlhs : (1 - Matrix.spectralNorm (A + B * K)) ^ 2 *
          ((1 - Matrix.spectralNorm (A + B * K))⁻¹ ^ 2 * trE) = trE := by field_simp
      rw [hlhs] at h1
      calc
        trE ≤ (1 - Matrix.spectralNorm (A + B * K)) ^ 2 * r ^ 2 := h1
        _ = ((1 - Matrix.spectralNorm (A + B * K)) * r) ^ 2 := by ring
    exact Real.sqrt_le_iff.mpr ⟨mul_nonneg h1m_pos.le hr.le, hmul⟩
  have hB_mul : Matrix.spectralNorm B * σ₄ ≤
      (1 - Matrix.spectralNorm (A + B * K)) * r - Real.sqrt trE :=
    mul_le_of_le_inv_mul_of_nonneg hB_nn (sub_nonneg.mpr htrE_le) hσ₄_bound
  have hsum_nn : 0 ≤ Matrix.spectralNorm B * σ₄ + Real.sqrt trE := by positivity
  have hsum_le : Matrix.spectralNorm B * σ₄ + Real.sqrt trE ≤
      (1 - Matrix.spectralNorm (A + B * K)) * r := by linarith
  have hsq_le : (1 - Matrix.spectralNorm (A + B * K))⁻¹ ^ 2 *
      (Matrix.spectralNorm B * σ₄ + Real.sqrt trE) ^ 2 ≤ r ^ 2 := by
    have hsq := pow_le_pow_left₀ hsum_nn hsum_le 2
    have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg (1 - Matrix.spectralNorm (A + B * K))⁻¹)
    have hne : 1 - Matrix.spectralNorm (A + B * K) ≠ 0 := h1m_pos.ne'
    have hrhs : (1 - Matrix.spectralNorm (A + B * K))⁻¹ ^ 2 *
        ((1 - Matrix.spectralNorm (A + B * K)) * r) ^ 2 = r ^ 2 := by field_simp
    linarith
  exact eventTriggered_inv_of_error_factor hSigma hABK hε hr hσ₄ K B
    (fun y₀ w τ ↦ K.toEuclideanLin
      (eventTriggeredError A B E K (fun x xhat ↦ σ₄ < ‖K.toEuclideanLin (xhat - x)‖) y₀ w τ))
    (fun y₀ w t ↦ by
      rw [eventTriggeredState_eq_linStateWithInput]
      induction t with
      | zero => simp
      | succ t ih =>
          rw [linStateWithInput_succ, linStateWithInput_succ, ih, toEuclideanLin_mul])
    (fun _ _ _ hnot ↦ not_lt.mp hnot)
    hsq_le
    x₀ hx₀ k hk

end

end Papers.arxiv_2204_07329

