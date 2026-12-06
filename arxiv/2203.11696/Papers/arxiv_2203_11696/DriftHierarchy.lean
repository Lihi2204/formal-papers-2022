module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Henrik Metsch, Jonathan Neuhauser,
   Jerome Jouffroy, Taous-Meriem Laleg-Kirati, Johann Reger, "Accelerating Extremum Seeking
   Convergence by Richardson Extrapolation Methods", arXiv:2203.11696 (v1),
   https://arxiv.org/abs/2203.11696. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11696.CalculusLemmas
public import Papers.arxiv_2203_11696.DriftDefs
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Drift-Perturbed Extremum Seeking: ODEs, Mode Hierarchy, and $\mathcal{O}(\epsilon^2)$ Bounds

This module formalizes the drift-modified extremum seeking ODE derivations, periodic-exponential
mode expansions, unconditional series resummation on $[0, \infty)$, and Grönwall
$\mathcal{O}(\epsilon^2)$ comparison between the full drift loop ODE and its first-order Riccati
truncation from Metsch, Neuhauser, Jouffroy, Laleg-Kirati, and Reger, *Accelerating Extremum
Seeking Convergence by Richardson Extrapolation Methods* (`arXiv:2203.11696v1`), proved under
standard Lean axioms.

## Main declarations
- Drift ODE derivations:
  `Papers.arxiv_2203_11696.hasDerivAt_driftSignal`,
  `Papers.arxiv_2203_11696.deriv_driftSignal`,
  `Papers.arxiv_2203_11696.drift_error_ode_of_integral_loop`,
  `Papers.arxiv_2203_11696.drift_riccati_of_first_order_y`,
  `Papers.arxiv_2203_11696.drift_riccati_of_first_order_y_on`.
- Periodic-exponential mode expansions and finite/general resummation:
  `Papers.arxiv_2203_11696.supplemma2_zero`,
  `Papers.arxiv_2203_11696.supplemma2_succ`,
  `Papers.arxiv_2203_11696.periodic_driftTruncatedModeCoeff`,
  `Papers.arxiv_2203_11696.drifttheorem_partial_sum`,
  `Papers.arxiv_2203_11696.periodic_driftResummedModeCoeff`,
  `Papers.arxiv_2203_11696.drifttheorem_resum`.
- Unconditional mode-series convergence and resummation on $[0, \infty)$:
  `Papers.arxiv_2203_11696.driftModeBoundZero`,
  `Papers.arxiv_2203_11696.driftModeOpConst`,
  `Papers.arxiv_2203_11696.drifttheorem_of_bound`,
  `Papers.arxiv_2203_11696.drifttheorem`.
- Quantitative and asymptotic $\mathcal{O}(\epsilon^2)$ comparison between the full drift loop ODE
  and the first-order Riccati ODE:
  `Papers.arxiv_2203_11696.drift_full_loop_sub_riccati_bound`,
  `Papers.arxiv_2203_11696.drift_full_loop_y_sub_riccati_inv_bound`,
  `Papers.arxiv_2203_11696.drift_full_loop_sub_riccati_isBigO_eps_sq`.

## Source correspondence
- Section III.B, Equations (14)–(15):
  `drift_error_ode_of_integral_loop`, `drift_riccati_of_first_order_y`,
  `drift_riccati_of_first_order_y_on`, `drift_full_loop_sub_riccati_bound`,
  `drift_full_loop_y_sub_riccati_inv_bound`, `drift_full_loop_sub_riccati_isBigO_eps_sq`
  (unconditional non-degenerate joint witness in
  `DriftFullLoop.drift_full_loop_sub_riccati_witness`).
- Section III.B, Proposition III.2, Equations (16)–(18), Appendix D, and
  Supplementary Section H, Equations (35)–(40) and Lemma H.1:
  `supplemma2_zero`, `supplemma2_succ`, `drifttheorem_partial_sum`, `drifttheorem_resum`,
  `drifttheorem_of_bound`, `drifttheorem` (resummation step for `driftPerturbSeq`, bridged to
  `IsDriftRiccatiSolOn` in `DriftSeriesSolution.drift_perturbSeries_solves_riccati` and to
  `IsDriftLoopSolOn` in `DriftFullLoop.drifttheorem_full_loop_bound` and
  `DriftAsymptotics.drifttheorem_full_loop_isBigO_eps_sq`).
-/

public section

namespace Papers.arxiv_2203_11696

/-! ### Private Utility Lemmas -/

private theorem continuous_finset_sum_real {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t : ℝ ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun t : ℝ ↦ ∑ i ∈ insert a s, f i t) =
        fun t : ℝ ↦ f a t + ∑ i ∈ s, f i t := funext (fun _ ↦ Finset.sum_insert ha)
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private theorem periodic_finset_sum_real {α : Type*} (s : Finset α) {T : ℝ} {f : α → ℝ → ℝ}
    (hf : ∀ i ∈ s, Function.Periodic (f i) T) :
    Function.Periodic (fun t : ℝ ↦ ∑ i ∈ s, f i t) T :=
  fun t ↦ Finset.sum_congr rfl (fun i hi ↦ hf i hi t)

private theorem sum_Icc_zero_eq_add_Icc_one (F : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 0 n, F j = F 0 + ∑ j ∈ Finset.Icc 1 n, F j := by
  have h : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h, Finset.sum_insert (by simp)]

private theorem sum_range_succ_eq_zero_add_Icc_one (F : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), F j = F 0 + ∑ j ∈ Finset.Icc 1 n, F j := by
  have h : Finset.range (n + 1) = Finset.Icc 0 n := by
    ext x; simp only [Finset.mem_range, Finset.mem_Icc]; omega
  rw [h, sum_Icc_zero_eq_add_Icc_one]

private theorem sum_range_triangle_eq (a b : ℕ → ℝ) (M : ℕ) :
    (∑ j ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M - j + 1), a j * b k) =
      ∑ n ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (n + 1), a j * b (n - j) := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hsplit : (∑ j ∈ Finset.range (m + 2), ∑ k ∈ Finset.range (m + 1 - j + 1), a j * b k) =
        (∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m - j + 1), a j * b k) +
          ∑ j ∈ Finset.range (m + 2), a j * b (m + 1 - j) := by
      rw [Finset.sum_range_succ (fun j ↦ ∑ k ∈ Finset.range (m + 1 - j + 1), a j * b k) (m + 1),
        Finset.sum_range_succ (fun j ↦ a j * b (m + 1 - j)) (m + 1)]
      have hlast : (∑ k ∈ Finset.range (m + 1 - (m + 1) + 1), a (m + 1) * b k) =
          a (m + 1) * b (m + 1 - (m + 1)) := by simp
      rw [hlast, ← add_assoc, ← Finset.sum_add_distrib]; congr 1
      refine Finset.sum_congr rfl (fun j hj ↦ ?_)
      rw [Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), Finset.sum_range_succ]
    rw [hsplit, ih, Finset.sum_range_succ (fun n ↦
      ∑ j ∈ Finset.range (n + 1), a j * b (n - j)) (m + 1)]

private theorem sum_mode_rearrange (n : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 1 (n + 1), ∑ k ∈ Finset.range (j + 2),
      ∑ a ∈ Finset.range (n + 1),
        ∑ j₁ ∈ Finset.Icc 0 a, ∑ k₁ ∈ Finset.range (j₁ + 2),
          ∑ j₂ ∈ Finset.Icc 0 (n - a), ∑ k₂ ∈ Finset.range (j₂ + 2),
            if j₁ + j₂ + 1 = j ∧ k₁ + k₂ = k then F a j₁ k₁ j₂ k₂ else 0) =
    ∑ a ∈ Finset.range (n + 1),
      ∑ j₁ ∈ Finset.Icc 0 a, ∑ k₁ ∈ Finset.range (j₁ + 2),
        ∑ j₂ ∈ Finset.Icc 0 (n - a), ∑ k₂ ∈ Finset.range (j₂ + 2), F a j₁ k₁ j₂ k₂ := by
  have hswap : ∀ {s₁ : Finset ℕ} (g : ℕ → ℕ → ℕ → ℝ),
      (∑ j ∈ Finset.Icc 1 (n + 1), ∑ k ∈ Finset.range (j + 2), ∑ x ∈ s₁, g j k x) =
        ∑ x ∈ s₁, ∑ j ∈ Finset.Icc 1 (n + 1), ∑ k ∈ Finset.range (j + 2), g j k x := by
    intro s₁ g
    rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
  rw [hswap]; refine Finset.sum_congr rfl (fun a ha ↦ ?_)
  have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [hswap]; refine Finset.sum_congr rfl (fun j₁ hj₁ ↦ ?_)
  rw [hswap]; refine Finset.sum_congr rfl (fun k₁ hk₁ ↦ ?_)
  rw [hswap]; refine Finset.sum_congr rfl (fun j₂ hj₂ ↦ ?_)
  rw [hswap]; refine Finset.sum_congr rfl (fun k₂ hk₂ ↦ ?_)
  have hj₁_le : j₁ ≤ a := (Finset.mem_Icc.mp hj₁).2
  have hk₁_lt : k₁ < j₁ + 2 := Finset.mem_range.mp hk₁
  have hj₂_le : j₂ ≤ n - a := (Finset.mem_Icc.mp hj₂).2
  have hk₂_lt : k₂ < j₂ + 2 := Finset.mem_range.mp hk₂
  rw [Finset.sum_eq_single (j₁ + j₂ + 1)]
  · rw [Finset.sum_eq_single (k₁ + k₂)]
    · simp
    · intro k _ hk_ne; exact ite_eq_right_iff.mpr (fun h ↦ (hk_ne h.2.symm).elim)
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · intro j _ hj_ne; refine Finset.sum_eq_zero (fun k _ ↦ ?_)
    exact ite_eq_right_iff.mpr (fun h ↦ (hj_ne h.1.symm).elim)
  · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim

private theorem eq_driftPerturbSeq_aux {ε ω q₀ δ z₀_init : ℝ} (hω : ω ≠ 0)
    {z : ℕ → ℝ → ℝ} (hz : IsDriftPerturbHierarchy ε ω q₀ δ z₀_init z) (n : ℕ) (t : ℝ) :
    z n t = driftPerturbSeq ε ω q₀ δ z₀_init n t := by
  revert t
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    intro t; rcases k with _ | m
    · rw [driftPerturbSeq_zero, ← hz.zero_init]
      exact eq_linearDitherSolution_of_ode ε hω (by fun_prop) (hz.differentiable 0) hz.zero_ode t
    · rw [driftPerturbSeq_succ]
      have hR_eq : (fun s : ℝ ↦ -driftSignal q₀ δ s *
            ∑ j ∈ Finset.range (m + 1), z j s * z (m - j) s) =
          (fun s : ℝ ↦ -driftSignal q₀ δ s * ∑ j ∈ Finset.range (m + 1),
            driftPerturbSeq ε ω q₀ δ z₀_init j s *
              driftPerturbSeq ε ω q₀ δ z₀_init (m - j) s) := by
        ext s; congr 1; refine Finset.sum_congr rfl (fun j hj ↦ ?_)
        rw [ih j (Finset.mem_range.mp hj) s, ih (m - j) (Nat.lt_succ_of_le (Nat.sub_le m j)) s]
      have hR_cont : Continuous (fun s : ℝ ↦ -driftSignal q₀ δ s *
          ∑ j ∈ Finset.range (m + 1), z j s * z (m - j) s) :=
        (continuous_driftSignal q₀ δ).neg.mul (continuous_finset_sum_real _ (fun j _ ↦
          (hz.continuous j).mul (hz.continuous (m - j))))
      have hsol := eq_linearDitherSolution_of_ode ε hω hR_cont
        (hz.differentiable (m + 1)) (hz.succ_ode m) t
      rwa [hz.succ_init m, hR_eq] at hsol

/-! ### Part 1: Drift Signal Derivatives and Drift ODE Derivations -/

/-- Time derivative of the exponential drift signal: $\dot{q}(t) = -\delta q(t)$. -/
theorem hasDerivAt_driftSignal (q₀ δ t : ℝ) :
    HasDerivAt (driftSignal q₀ δ) (-δ * driftSignal q₀ δ t) t := by
  have hfun : driftSignal q₀ δ = fun s : ℝ ↦ q₀ * Real.exp (-δ * s) :=
    funext (driftSignal_def q₀ δ)
  rw [hfun]
  have hlin : HasDerivAt (fun s : ℝ ↦ -δ * s) (-δ) t := by
    simpa using (hasDerivAt_id t).const_mul (-δ)
  convert hlin.exp.const_mul q₀ using 1; ring

/-- The derivative of `driftSignal q₀ δ` at $t$ equals $-\delta q(t)$. -/
theorem deriv_driftSignal (q₀ δ t : ℝ) :
    deriv (driftSignal q₀ δ) t = -δ * driftSignal q₀ δ t :=
  (hasDerivAt_driftSignal q₀ δ t).deriv

/-- Differentiating the integral loop equation for a continuous state trajectory $x$ yields
$\dot{y}(t) + 2\epsilon\sin^2(\omega t) y(t) + y(t)^2 \sin(\omega t) - \delta q(t) =
-\epsilon^2 \sin^3(\omega t)$ for $y(t) := x(t) - L - q(t)$. -/
theorem drift_error_ode_of_integral_loop (L ε ω q₀ δ : ℝ) {x : ℝ → ℝ} (hx : Continuous x)
    (hloop : ∀ t : ℝ, x t = x 0 - ∫ s in (0 : ℝ)..t,
      (x s - L - driftSignal q₀ δ s + ε * Real.sin (ω * s)) ^ 2 * Real.sin (ω * s)) (t : ℝ) :
    let y : ℝ → ℝ := fun s ↦ x s - L - driftSignal q₀ δ s
    deriv y t + 2 * ε * Real.sin (ω * t) ^ 2 * y t +
      y t ^ 2 * Real.sin (ω * t) - δ * driftSignal q₀ δ t = -ε ^ 2 * Real.sin (ω * t) ^ 3 := by
  intro y
  let F : ℝ → ℝ := fun s ↦
    (x s - L - driftSignal q₀ δ s + ε * Real.sin (ω * s)) ^ 2 * Real.sin (ω * s)
  have hF_cont : Continuous F := by dsimp [F]; fun_prop
  have hint_deriv : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, F s) (F t) t :=
    intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable 0 t)
      (hF_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t)) hF_cont.continuousAt
  have hx_deriv : HasDerivAt x (0 - F t) t := by
    rw [funext hloop]; exact (hasDerivAt_const t (x 0)).sub hint_deriv
  have hy_deriv : HasDerivAt y ((0 - F t) - (-δ * driftSignal q₀ δ t)) t :=
    (hx_deriv.sub_const L).sub (hasDerivAt_driftSignal q₀ δ t)
  rw [hy_deriv.deriv]; dsimp [F, y]; ring

/-- For any differentiable solution $y$ of the first-order truncated error equation
$\dot{y}(t) + 2\epsilon\sin^2(\omega t) y(t) + y(t)^2 \sin(\omega t) - \delta q(t) = 0$ with
$y(t) \neq 0$, its reciprocal $z(t) = (y(t))^{-1}$ satisfies the Riccati equation
$\dot{z}(t) - 2\epsilon\sin^2(\omega t) z(t) + \delta q(t) z(t)^2 = \sin(\omega t)$. -/
theorem drift_riccati_of_first_order_y (ε ω q₀ δ : ℝ) {y : ℝ → ℝ} {t : ℝ}
    (hy_diff : DifferentiableAt ℝ y t) (hy_ne : y t ≠ 0)
    (hy_ode : deriv y t + 2 * ε * Real.sin (ω * t) ^ 2 * y t +
      y t ^ 2 * Real.sin (ω * t) - δ * driftSignal q₀ δ t = 0) :
    let z : ℝ → ℝ := fun s ↦ (y s)⁻¹
    deriv z t - 2 * ε * Real.sin (ω * t) ^ 2 * z t +
      δ * driftSignal q₀ δ t * z t ^ 2 = Real.sin (ω * t) := by
  intro z
  have hz_deriv : HasDerivAt z (-deriv y t / y t ^ 2) t := hy_diff.hasDerivAt.inv hy_ne
  rw [hz_deriv.deriv]; dsimp [z]
  have hderiv_y : deriv y t = -2 * ε * Real.sin (ω * t) ^ 2 * y t -
      y t ^ 2 * Real.sin (ω * t) + δ * driftSignal q₀ δ t := by linarith
  rw [hderiv_y]; field_simp [hy_ne]; ring

/-- Interval version of the Riccati transformation: if $y$ is continuous and nowhere vanishing on
$[0, T_{\max}]$ and solves the first-order truncated error ODE within $[0, T_{\max}]$, then its
reciprocal $z(s) = (y(s))^{-1}$ solves `IsDriftRiccatiSolOn ε ω q₀ δ Tmax`. -/
theorem drift_riccati_of_first_order_y_on (ε ω q₀ δ Tmax : ℝ) {y : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Set.Icc 0 Tmax))
    (hy_ne : ∀ s ∈ Set.Icc 0 Tmax, y s ≠ 0)
    (hy_ode : ∀ s ∈ Set.Icc 0 Tmax,
      HasDerivWithinAt y
        (-2 * ε * Real.sin (ω * s) ^ 2 * y s - y s ^ 2 * Real.sin (ω * s) +
          δ * driftSignal q₀ δ s)
        (Set.Icc 0 Tmax) s) :
    IsDriftRiccatiSolOn ε ω q₀ δ Tmax (fun s ↦ (y s)⁻¹) := by
  refine ⟨hy_cont.inv₀ hy_ne, fun s hs ↦ ?_⟩
  have hinv := (hy_ode s hs).inv (hy_ne s hs)
  have hval : -(-2 * ε * Real.sin (ω * s) ^ 2 * y s - y s ^ 2 * Real.sin (ω * s) +
      δ * driftSignal q₀ δ s) / y s ^ 2 =
      2 * ε * Real.sin (ω * s) ^ 2 * (y s)⁻¹ - δ * driftSignal q₀ δ s * ((y s)⁻¹) ^ 2 +
        Real.sin (ω * s) := by
    have hys : y s ≠ 0 := hy_ne s hs
    field_simp [hys]; ring
  rwa [hval] at hinv

/-! ### Part 2: Canonical Bounded Mode Tables and Periodic-Exponential Mode Expansion -/

/-- Explicit zeroth-order total mode-norm bound
$M_0(\epsilon, \omega, z_{0,\mathrm{init}}) = |z_{0,\mathrm{init}}| e^{\frac{\epsilon}{2\omega}} +
\frac{2 e^{\epsilon / \omega}}{\epsilon}$ for the canonical mode decomposition of $z_0$. -/
noncomputable def driftModeBoundZero (ε ω z₀_init : ℝ) : ℝ :=
  |z₀_init| * Real.exp (ε / (2 * ω)) + 2 * Real.exp (ε / ω) / ε

/-- Unfolding lemma for `driftModeBoundZero`. -/
theorem driftModeBoundZero_def (ε ω z₀_init : ℝ) :
    driftModeBoundZero ε ω z₀_init =
      |z₀_init| * Real.exp (ε / (2 * ω)) + 2 * Real.exp (ε / ω) / ε := by rfl

/-- Explicit mode-operator norm constant
$K(\epsilon, \omega, \delta) = \frac{2 e^{\epsilon / \omega}}{\delta - \epsilon}$ arising from
applying `driftcalclem_zero_init_bounded` to each mode $(j, k)$ with $1 \le j$ and
$0 \le k \le j + 1$. -/
noncomputable def driftModeOpConst (ε ω δ : ℝ) : ℝ :=
  2 * Real.exp (ε / ω) / (δ - ε)

/-- Unfolding lemma for `driftModeOpConst`. -/
theorem driftModeOpConst_def (ε ω δ : ℝ) :
    driftModeOpConst ε ω δ = 2 * Real.exp (ε / ω) / (δ - ε) := by rfl

private theorem linearDitherSolution_zero_finset_sum {α : Type*} (ε ω : ℝ) (s : Finset α)
    {R : α → ℝ → ℝ} (hR : ∀ i ∈ s, Continuous (R i)) (t : ℝ) :
    linearDitherSolution ε ω 0 (fun u ↦ ∑ i ∈ s, R i u) t =
      ∑ i ∈ s, linearDitherSolution ε ω 0 (R i) t := by
  classical
  have hfac : Continuous (fun u : ℝ ↦ (linearDitherFactor ε ω u)⁻¹) :=
    (continuous_linearDitherFactor ε ω).inv₀ (fun u ↦ (linearDitherFactor_pos ε ω u).ne')
  induction s using Finset.induction_on with
  | empty => simp [linearDitherSolution_def]
  | @insert a s ha ih =>
    have hRs : ∀ i ∈ s, Continuous (R i) := fun i hi ↦ hR i (Finset.mem_insert_of_mem hi)
    have hsum_cont : Continuous (fun u : ℝ ↦ ∑ i ∈ s, R i u) := continuous_finset_sum_real s hRs
    have hia : IntervalIntegrable (fun u : ℝ ↦ (linearDitherFactor ε ω u)⁻¹ * R a u)
        MeasureTheory.volume 0 t :=
      (hfac.mul (hR a (Finset.mem_insert_self a s))).intervalIntegrable 0 t
    have his : IntervalIntegrable (fun u : ℝ ↦ (linearDitherFactor ε ω u)⁻¹ * ∑ i ∈ s, R i u)
        MeasureTheory.volume 0 t := (hfac.mul hsum_cont).intervalIntegrable 0 t
    rw [Finset.sum_insert ha, ← ih hRs]
    simp only [linearDitherSolution_def, zero_add]
    have hcongr : (∫ u in (0 : ℝ)..t, (linearDitherFactor ε ω u)⁻¹ * ∑ i ∈ insert a s, R i u) =
        ∫ u in (0 : ℝ)..t,
          ((linearDitherFactor ε ω u)⁻¹ * R a u +
            (linearDitherFactor ε ω u)⁻¹ * ∑ i ∈ s, R i u) :=
      intervalIntegral.integral_congr (fun u _ ↦ by rw [Finset.sum_insert ha, mul_add])
    rw [hcongr, intervalIntegral.integral_add hia his, mul_add]

private noncomputable def modeMajorant (M₀ Kq : ℝ) : ℕ → ℝ
  | 0 => M₀
  | n + 1 =>
    Kq * ∑ a ∈ (Finset.range (n + 1)).attach,
      have : a.1 < n + 1 := Finset.mem_range.mp a.2
      have : n - a.1 < n + 1 := Nat.lt_succ_of_le (Nat.sub_le n a.1)
      modeMajorant M₀ Kq a.1 * modeMajorant M₀ Kq (n - a.1)

private theorem modeMajorant_zero (M₀ Kq : ℝ) : modeMajorant M₀ Kq 0 = M₀ := by
  rw [modeMajorant]

private theorem modeMajorant_succ (M₀ Kq : ℝ) (n : ℕ) :
    modeMajorant M₀ Kq (n + 1) =
      Kq * ∑ a ∈ Finset.range (n + 1), modeMajorant M₀ Kq a * modeMajorant M₀ Kq (n - a) := by
  rw [modeMajorant]; congr 1
  exact Finset.sum_attach (Finset.range (n + 1)) (fun a ↦
    modeMajorant M₀ Kq a * modeMajorant M₀ Kq (n - a))

private theorem modeMajorant_nonneg {M₀ Kq : ℝ} (hM₀ : 0 ≤ M₀) (hKq : 0 ≤ Kq) (n : ℕ) :
    0 ≤ modeMajorant M₀ Kq n := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | m
    · rw [modeMajorant_zero]; exact hM₀
    · rw [modeMajorant_succ]
      refine mul_nonneg hKq (Finset.sum_nonneg (fun a ha ↦ ?_))
      exact mul_nonneg (ih a (Finset.mem_range.mp ha))
        (ih (m - a) (Nat.lt_succ_of_le (Nat.sub_le m a)))

private theorem modeMajorant_summable {M₀ Kq x : ℝ} (hM₀ : 0 ≤ M₀) (hKq : 0 ≤ Kq) (hx : 0 ≤ x)
    (hcrit : 4 * Kq * M₀ * x ≤ 1) :
    Summable (fun n : ℕ ↦ modeMajorant M₀ Kq n * x ^ n) ∧
      (∑' n : ℕ, modeMajorant M₀ Kq n * x ^ n) ≤ 2 * M₀ := by
  let β : ℕ → ℝ := modeMajorant M₀ Kq
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ β n * x ^ n :=
    fun n ↦ mul_nonneg (modeMajorant_nonneg hM₀ hKq n) (pow_nonneg hx n)
  have htri_le_sq : ∀ N : ℕ, (∑ n ∈ Finset.range (N + 1),
        ∑ j ∈ Finset.range (n + 1), (β j * x ^ j) * (β (n - j) * x ^ (n - j))) ≤
      (∑ j ∈ Finset.range (N + 1), β j * x ^ j) ^ 2 := by
    intro N
    rw [← sum_range_triangle_eq (fun j ↦ β j * x ^ j) (fun k ↦ β k * x ^ k) N,
      sq, Finset.sum_mul]
    refine Finset.sum_le_sum (fun j _ ↦ ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ (Nat.sub_le N j)))
      (fun k _ _ ↦ mul_nonneg (hterm_nonneg j) (hterm_nonneg k))
  have hpart_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, β n * x ^ n ≤ 2 * M₀ := by
    intro N; induction N with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
    | succ M ih =>
      rcases M with _ | K
      · rw [Finset.sum_range_one]; dsimp [β]; rw [modeMajorant_zero]; linarith
      · have hsplit : (∑ n ∈ Finset.range (K + 2), β n * x ^ n) =
            M₀ + Kq * x * ∑ n ∈ Finset.range (K + 1),
              ∑ j ∈ Finset.range (n + 1), (β j * x ^ j) * (β (n - j) * x ^ (n - j)) := by
          rw [Finset.sum_range_succ' _ (K + 1)]
          have h0 : β 0 * x ^ 0 = M₀ := by dsimp [β]; rw [modeMajorant_zero, pow_zero, mul_one]
          rw [h0, add_comm, Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl (fun n _ ↦ ?_)
          dsimp [β]; rw [modeMajorant_succ]
          calc
            Kq * (∑ j ∈ Finset.range (n + 1), β j * β (n - j)) * x ^ (n + 1)
                = Kq * x * (x ^ n * ∑ j ∈ Finset.range (n + 1), β j * β (n - j)) := by
                  rw [pow_succ']; ring
            _ = Kq * x * ∑ j ∈ Finset.range (n + 1),
                  (β j * x ^ j) * (β (n - j) * x ^ (n - j)) := by
                  congr 1; rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun j hj ↦ ?_)
                  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                  have hxpow : x ^ n = x ^ j * x ^ (n - j) := by
                    rw [← pow_add, Nat.add_sub_of_le hj_le]
                  rw [hxpow]; ring
        rw [hsplit]
        have hsq_le : (∑ j ∈ Finset.range (K + 1), β j * x ^ j) ^ 2 ≤ (2 * M₀) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg (fun j _ ↦ hterm_nonneg j)) ih 2
        have h2 := mul_le_mul_of_nonneg_left ((htri_le_sq K).trans hsq_le) (mul_nonneg hKq hx)
        have h3 : Kq * x * (2 * M₀) ^ 2 = (4 * Kq * M₀ * x) * M₀ := by ring
        have h4 := mul_le_mul_of_nonneg_right hcrit hM₀
        linarith
  have hsum : Summable (fun n : ℕ ↦ β n * x ^ n) := summable_of_sum_range_le hterm_nonneg hpart_le
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart_le⟩

private structure BoundedModeRow (ε ω q₀ δ z₀_init : ℝ) (n : ℕ) where
  c : ℕ → ℕ → ℝ → ℝ
  b : ℕ → ℕ → ℝ
  per_c1 : ∀ j k : ℕ, Function.Periodic (c j k) (2 * Real.pi / ω) ∧ ContDiff ℝ 1 (c j k)
  b_nonneg : ∀ j k : ℕ, 0 ≤ b j k
  abs_le : ∀ j k : ℕ, ∀ t : ℝ, |c j k t| ≤ b j k
  zero_zero : 1 ≤ n → c 0 0 = 0 ∧ b 0 0 = 0
  tot_le : ∑ j ∈ Finset.Icc 0 n, ∑ k ∈ Finset.range (j + 2), b j k ≤
    modeMajorant (driftModeBoundZero ε ω z₀_init) (driftModeOpConst ε ω δ * |q₀|) n
  eq_seq : ∀ t : ℝ, driftPerturbSeq ε ω q₀ δ z₀_init n t =
    ∑ j ∈ Finset.Icc 0 n, ∑ k ∈ Finset.range (j + 2),
      Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) * c j k t

private theorem boundedModeRow_zero {ε ω q₀ δ z₀_init : ℝ} (hε : 0 < ε) (hω : 0 < ω) :
    Nonempty (BoundedModeRow ε ω q₀ δ z₀_init 0) := by
  let T : ℝ := 2 * Real.pi / ω
  have hsin_per : Function.Periodic (fun s : ℝ ↦ Real.sin (ω * s)) T := fun t ↦ by
    dsimp only
    have harg : ω * (t + T) = ω * t + 2 * Real.pi := by
      dsimp [T]; have hω0 : ω ≠ 0 := hω.ne'; field_simp
    rw [harg, Real.sin_add_two_pi]
  obtain ⟨p₁_part, p₂_part, hp₁_per, hp₂_per, hp₁_c1, hp₂_c1, hpart_eq, hp₁_le, hp₂_le⟩ :=
    driftcalclem_zero_init_bounded (ε := ε) (η := 0) (ω := ω) (M := 1)
      hω (by linarith) zero_le_one (by fun_prop) hsin_per (fun s ↦ Real.abs_sin_le_one _)
  rw [abs_of_pos hε, sub_zero, mul_one] at hp₁_le hp₂_le
  let p_hom : ℝ → ℝ := fun t ↦ z₀_init * Real.exp (-(ε * Real.sin (2 * ω * t) / (2 * ω)))
  have hphom_per : Function.Periodic p_hom T := fun t ↦ by
    dsimp [p_hom, T]
    have harg : 2 * ω * (t + 2 * Real.pi / ω) = (2 * ω * t + 2 * Real.pi) + 2 * Real.pi := by
      have hω0 : ω ≠ 0 := hω.ne'; field_simp; ring
    rw [harg, Real.sin_add_two_pi, Real.sin_add_two_pi]
  have hphom_c1 : ContDiff ℝ 1 p_hom :=
    contDiff_const.mul
      (((contDiff_const.mul ((contDiff_const.mul contDiff_id).sin)).div_const (2 * ω)).neg.exp)
  have hphom_le : ∀ t : ℝ, |p_hom t| ≤ |z₀_init| * Real.exp (ε / (2 * ω)) := fun t ↦ by
    dsimp [p_hom]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    have h1 : -(ε * Real.sin (2 * ω * t)) ≤ ε := by nlinarith [Real.neg_one_le_sin (2 * ω * t)]
    have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * ω)
    linarith [neg_div (2 * ω) (ε * Real.sin (2 * ω * t))]
  let B₀ : ℝ := Real.exp (ε / ω) / ε
  let B₁ : ℝ := |z₀_init| * Real.exp (ε / (2 * ω)) + Real.exp (ε / ω) / ε
  let coeff : ℕ → ℕ → ℝ → ℝ := fun j k ↦
    if j = 0 ∧ k = 0 then p₂_part else if j = 0 ∧ k = 1 then fun t ↦ p_hom t + p₁_part t else 0
  let bound : ℕ → ℕ → ℝ := fun j k ↦
    if j = 0 ∧ k = 0 then B₀ else if j = 0 ∧ k = 1 then B₁ else 0
  refine ⟨⟨coeff, bound, ?_, ?_, ?_, fun h ↦ by omega, ?_, ?_⟩⟩
  · intro j k; dsimp [coeff]; split_ifs
    · exact ⟨hp₂_per, hp₂_c1⟩
    · exact ⟨hphom_per.add hp₁_per, hphom_c1.add hp₁_c1⟩
    · exact ⟨fun _ ↦ rfl, contDiff_const⟩
  · intro j k; dsimp [bound, B₀, B₁]; split_ifs <;> positivity
  · intro j k t; dsimp [coeff, bound]; split_ifs
    · exact hp₂_le t
    · dsimp [B₁]; exact (abs_add_le _ _).trans (add_le_add (hphom_le t) (hp₁_le t))
    · simp
  · rw [Finset.Icc_self, Finset.sum_singleton, Finset.sum_range_succ, Finset.sum_range_one,
      modeMajorant_zero]
    simp only [bound, B₀, B₁, driftModeBoundZero_def, and_self, ↓reduceIte, one_ne_zero, and_false]
    ring_nf; exact le_rfl
  · intro t
    rw [Finset.Icc_self, Finset.sum_singleton, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [coeff, and_self, ↓reduceIte, one_ne_zero, and_false,
      Nat.cast_zero, zero_mul, sub_zero, Real.exp_zero, one_mul, Nat.cast_one]
    rw [driftPerturbSeq_zero, linearDitherSolution_def, mul_add]
    have hhom : linearDitherFactor ε ω t * z₀_init = Real.exp (ε * t) * p_hom t := by
      rw [linearDitherFactor_def]; dsimp [p_hom]
      rw [sub_eq_add_neg, Real.exp_add]; ring
    have hpart : linearDitherFactor ε ω t *
          ∫ s in (0 : ℝ)..t, (linearDitherFactor ε ω s)⁻¹ * Real.sin (ω * s) =
        Real.exp (ε * t) * p₁_part t + p₂_part t := by
      have ht := hpart_eq t
      simp only [zero_mul, Real.exp_zero, one_mul] at ht
      rwa [linearDitherSolution_def, zero_add] at ht
    rw [hhom, hpart]; ring

private theorem boundedModeRow_step {ε ω q₀ δ z₀_init : ℝ}
    (hε : 0 < ε) (hεδ : ε < δ) (hω : 0 < ω) (n : ℕ)
    (prev : ∀ a < n + 1, BoundedModeRow ε ω q₀ δ z₀_init a) :
    Nonempty (BoundedModeRow ε ω q₀ δ z₀_init (n + 1)) := by
  let T : ℝ := 2 * Real.pi / ω
  let c_op : ℝ := Real.exp (ε / ω) / (δ - ε)
  have hc_op_pos : 0 < c_op := div_pos (Real.exp_pos _) (by linarith)
  let M₀ : ℝ := driftModeBoundZero ε ω z₀_init
  let Kq : ℝ := driftModeOpConst ε ω δ * |q₀|
  have hM₀_nonneg : 0 ≤ M₀ := by dsimp [M₀]; rw [driftModeBoundZero_def]; positivity
  have hKq_nonneg : 0 ≤ Kq := by
    dsimp [Kq]; rw [driftModeOpConst_def]
    exact mul_nonneg (div_nonneg (by positivity) (by linarith)) (abs_nonneg q₀)
  let cp (a : ℕ) : ℕ → ℕ → ℝ → ℝ := if h : a < n + 1 then (prev a h).c else 0
  let bp (a : ℕ) : ℕ → ℕ → ℝ := if h : a < n + 1 then (prev a h).b else 0
  have hcp_eq : ∀ a (ha : a < n + 1), cp a = (prev a ha).c := fun a ha ↦ by
    simp only [cp, ha, ↓reduceDIte]
  have hbp_eq : ∀ a (ha : a < n + 1), bp a = (prev a ha).b := fun a ha ↦ by
    simp only [bp, ha, ↓reduceDIte]
  let q_for : ℕ → ℕ → ℝ → ℝ := fun j k t ↦
    ∑ a ∈ Finset.range (n + 1),
      ∑ j₁ ∈ Finset.Icc 0 a, ∑ k₁ ∈ Finset.range (j₁ + 2),
        ∑ j₂ ∈ Finset.Icc 0 (n - a), ∑ k₂ ∈ Finset.range (j₂ + 2),
          if j₁ + j₂ + 1 = j ∧ k₁ + k₂ = k then -q₀ * (cp a j₁ k₁ t * cp (n - a) j₂ k₂ t) else 0
  let B_for : ℕ → ℕ → ℝ := fun j k ↦
    ∑ a ∈ Finset.range (n + 1),
      ∑ j₁ ∈ Finset.Icc 0 a, ∑ k₁ ∈ Finset.range (j₁ + 2),
        ∑ j₂ ∈ Finset.Icc 0 (n - a), ∑ k₂ ∈ Finset.range (j₂ + 2),
          if j₁ + j₂ + 1 = j ∧ k₁ + k₂ = k then |q₀| * (bp a j₁ k₁ * bp (n - a) j₂ k₂) else 0
  have hq_per : ∀ j k : ℕ, Function.Periodic (q_for j k) T := fun j k ↦
    periodic_finset_sum_real _ (fun a ha ↦
      periodic_finset_sum_real _ (fun j₁ _ ↦ periodic_finset_sum_real _ (fun k₁ _ ↦
        periodic_finset_sum_real _ (fun j₂ _ ↦ periodic_finset_sum_real _ (fun k₂ _ t ↦ by
          split_ifs
          · have ha1 : a < n + 1 := Finset.mem_range.mp ha
            have ha2 : n - a < n + 1 := Nat.lt_succ_of_le (Nat.sub_le n a)
            rw [hcp_eq a ha1, hcp_eq (n - a) ha2,
              ((prev a ha1).per_c1 j₁ k₁).1 t, ((prev (n - a) ha2).per_c1 j₂ k₂).1 t]
          · rfl)))))
  have hq_c1 : ∀ j k : ℕ, ContDiff ℝ 1 (q_for j k) := fun j k ↦
    ContDiff.sum (fun a ha ↦ ContDiff.sum (fun j₁ _ ↦ ContDiff.sum (fun k₁ _ ↦
      ContDiff.sum (fun j₂ _ ↦ ContDiff.sum (fun k₂ _ ↦ by
        split_ifs
        · have ha1 : a < n + 1 := Finset.mem_range.mp ha
          have ha2 : n - a < n + 1 := Nat.lt_succ_of_le (Nat.sub_le n a)
          rw [hcp_eq a ha1, hcp_eq (n - a) ha2]
          exact contDiff_const.mul
            (((prev a ha1).per_c1 j₁ k₁).2.mul ((prev (n - a) ha2).per_c1 j₂ k₂).2)
        · exact contDiff_const)))))
  have hB_nonneg : ∀ j k : ℕ, 0 ≤ B_for j k := fun j k ↦
    Finset.sum_nonneg (fun a ha ↦ Finset.sum_nonneg (fun j₁ _ ↦ Finset.sum_nonneg (fun k₁ _ ↦
      Finset.sum_nonneg (fun j₂ _ ↦ Finset.sum_nonneg (fun k₂ _ ↦ by
        split_ifs
        · have ha1 : a < n + 1 := Finset.mem_range.mp ha
          have ha2 : n - a < n + 1 := Nat.lt_succ_of_le (Nat.sub_le n a)
          rw [hbp_eq a ha1, hbp_eq (n - a) ha2]
          exact mul_nonneg (abs_nonneg q₀)
            (mul_nonneg ((prev a ha1).b_nonneg j₁ k₁) ((prev (n - a) ha2).b_nonneg j₂ k₂))
        · exact le_rfl)))))
  have hq_abs : ∀ j k : ℕ, ∀ t : ℝ, |q_for j k t| ≤ B_for j k := fun j k t ↦ by
    dsimp [q_for, B_for]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun a ha ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j₁ _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k₁ _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j₂ _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k₂ _ ↦ by
              split_ifs
              · have ha1 : a < n + 1 := Finset.mem_range.mp ha
                have ha2 : n - a < n + 1 := Nat.lt_succ_of_le (Nat.sub_le n a)
                rw [hcp_eq a ha1, hcp_eq (n - a) ha2, hbp_eq a ha1, hbp_eq (n - a) ha2,
                  abs_mul, abs_neg, abs_mul]
                exact mul_le_mul_of_nonneg_left (mul_le_mul ((prev a ha1).abs_le j₁ k₁ t)
                  ((prev (n - a) ha2).abs_le j₂ k₂ t) (abs_nonneg _)
                  ((prev a ha1).b_nonneg j₁ k₁)) (abs_nonneg q₀)
              · simp))))))))))
  have hB_sum : (∑ j ∈ Finset.Icc 1 (n + 1), ∑ k ∈ Finset.range (j + 2), B_for j k) =
      |q₀| * ∑ a ∈ Finset.range (n + 1),
        (∑ j₁ ∈ Finset.Icc 0 a, ∑ k₁ ∈ Finset.range (j₁ + 2), bp a j₁ k₁) *
        (∑ j₂ ∈ Finset.Icc 0 (n - a), ∑ k₂ ∈ Finset.range (j₂ + 2), bp (n - a) j₂ k₂) := by
    dsimp [B_for]
    rw [sum_mode_rearrange n (fun a j₁ k₁ j₂ k₂ ↦ |q₀| * (bp a j₁ k₁ * bp (n - a) j₂ k₂)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ ↦ ?_)
    rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl (fun j₁ _ ↦ ?_)
    rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl (fun k₁ _ ↦ ?_)
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun j₂ _ ↦ ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
  have hR_eq : ∀ t : ℝ,
      -driftSignal q₀ δ t * ∑ a ∈ Finset.range (n + 1),
        driftPerturbSeq ε ω q₀ δ z₀_init a t * driftPerturbSeq ε ω q₀ δ z₀_init (n - a) t =
      ∑ j ∈ Finset.Icc 1 (n + 1), ∑ k ∈ Finset.range (j + 2),
        Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) * q_for j k t := fun t ↦ by
    have hrhs_rew : (∑ j ∈ Finset.Icc 1 (n + 1), ∑ k ∈ Finset.range (j + 2),
          Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) * q_for j k t) =
        ∑ j ∈ Finset.Icc 1 (n + 1), ∑ k ∈ Finset.range (j + 2),
          ∑ a ∈ Finset.range (n + 1),
            ∑ j₁ ∈ Finset.Icc 0 a, ∑ k₁ ∈ Finset.range (j₁ + 2),
              ∑ j₂ ∈ Finset.Icc 0 (n - a), ∑ k₂ ∈ Finset.range (j₂ + 2),
                if j₁ + j₂ + 1 = j ∧ k₁ + k₂ = k then
                  Real.exp ((((k₁ + k₂ : ℕ) : ℝ) * ε - ((j₁ + j₂ + 1 : ℕ) : ℝ) * δ) * t) *
                    (-q₀ * (cp a j₁ k₁ t * cp (n - a) j₂ k₂ t)) else 0 := by
      refine Finset.sum_congr rfl (fun j _ ↦ Finset.sum_congr rfl (fun k _ ↦ ?_))
      dsimp [q_for]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ ↦ Finset.sum_congr rfl (fun j₁ _ ↦
        Finset.sum_congr rfl (fun k₁ _ ↦ Finset.sum_congr rfl (fun j₂ _ ↦
          Finset.sum_congr rfl (fun k₂ _ ↦ ?_)))))
      split_ifs with hcond
      · rcases hcond with ⟨rfl, rfl⟩; rfl
      · rw [mul_zero]
    rw [hrhs_rew, sum_mode_rearrange, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a ha ↦ ?_)
    have ha1 : a < n + 1 := Finset.mem_range.mp ha
    have ha2 : n - a < n + 1 := Nat.lt_succ_of_le (Nat.sub_le n a)
    rw [(prev a ha1).eq_seq t, (prev (n - a) ha2).eq_seq t, hcp_eq a ha1, hcp_eq (n - a) ha2,
      driftSignal_def]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j₁ _ ↦ Finset.sum_congr rfl (fun k₁ _ ↦
      Finset.sum_congr rfl (fun j₂ _ ↦ Finset.sum_congr rfl (fun k₂ _ ↦ ?_))))
    push_cast
    have hexp : Real.exp (-δ * t) * Real.exp (((k₁ : ℝ) * ε - (j₁ : ℝ) * δ) * t) *
          Real.exp (((k₂ : ℝ) * ε - (j₂ : ℝ) * δ) * t) =
        Real.exp ((((k₁ : ℝ) + (k₂ : ℝ)) * ε - ((j₁ : ℝ) + (j₂ : ℝ) + 1) * δ) * t) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [← hexp]; ring
  have hmode_exists : ∀ j k : ℕ, 1 ≤ j ∧ k ≤ j + 1 →
      ∃ pair : (ℝ → ℝ) × (ℝ → ℝ),
        Function.Periodic pair.1 T ∧ Function.Periodic pair.2 T ∧
        ContDiff ℝ 1 pair.1 ∧ ContDiff ℝ 1 pair.2 ∧
        (∀ t : ℝ, linearDitherSolution ε ω 0
          (fun s ↦ Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * s) * q_for j k s) t =
          Real.exp (ε * t) * pair.1 t +
            Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) * pair.2 t) ∧
        (∀ t : ℝ, |pair.1 t| ≤ c_op * B_for j k) ∧ (∀ t : ℝ, |pair.2 t| ≤ c_op * B_for j k) := by
    intro j k ⟨hj1, hk_le⟩
    have hgap : δ - ε ≤ ε - ((k : ℝ) * ε - (j : ℝ) * δ) := by
      have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have hk_cast : (k : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast hk_le
      nlinarith
    obtain ⟨p₁, p₂, hp₁_per, hp₂_per, hp₁_c1, hp₂_c1, hsol, hp₁_le, hp₂_le⟩ :=
      driftcalclem_zero_init_bounded hω (lt_of_lt_of_le (by linarith) hgap) (hB_nonneg j k)
        (hq_c1 j k).continuous (hq_per j k) (hq_abs j k)
    have hcoeff_le : Real.exp (|ε| / ω) / (ε - ((k : ℝ) * ε - (j : ℝ) * δ)) * B_for j k ≤
        c_op * B_for j k := by
      rw [abs_of_pos hε]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith) hgap) (hB_nonneg j k)
    exact ⟨(p₁, p₂), hp₁_per, hp₂_per, hp₁_c1, hp₂_c1, hsol,
      fun t ↦ (hp₁_le t).trans hcoeff_le, fun t ↦ (hp₂_le t).trans hcoeff_le⟩
  classical
  let pair_ch : ℕ → ℕ → (ℝ → ℝ) × (ℝ → ℝ) := fun j k ↦
    if h : 1 ≤ j ∧ k ≤ j + 1 then (hmode_exists j k h).choose else (0, 0)
  have hp_spec : ∀ j k : ℕ, 1 ≤ j → k ≤ j + 1 →
      Function.Periodic (pair_ch j k).1 T ∧ Function.Periodic (pair_ch j k).2 T ∧
      ContDiff ℝ 1 (pair_ch j k).1 ∧ ContDiff ℝ 1 (pair_ch j k).2 ∧
      (∀ t : ℝ, linearDitherSolution ε ω 0
        (fun s ↦ Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * s) * q_for j k s) t =
        Real.exp (ε * t) * (pair_ch j k).1 t +
          Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) * (pair_ch j k).2 t) ∧
      (∀ t : ℝ, |(pair_ch j k).1 t| ≤ c_op * B_for j k) ∧
      (∀ t : ℝ, |(pair_ch j k).2 t| ≤ c_op * B_for j k) := fun j k hj hk ↦ by
    have hdef : pair_ch j k = (hmode_exists j k ⟨hj, hk⟩).choose := by simp [pair_ch, hj, hk]
    rw [hdef]; exact (hmode_exists j k ⟨hj, hk⟩).choose_spec
  let coeff_next : ℕ → ℕ → ℝ → ℝ := fun j k ↦
    if j = 0 then
      if k = 1 then fun t ↦ ∑ j' ∈ Finset.Icc 1 (n + 1), ∑ k' ∈ Finset.range (j' + 2),
        (pair_ch j' k').1 t
      else 0
    else if j ≤ n + 1 ∧ k ≤ j + 1 then (pair_ch j k).2 else 0
  let bound_next : ℕ → ℕ → ℝ := fun j k ↦
    if j = 0 then
      if k = 1 then c_op * ∑ j' ∈ Finset.Icc 1 (n + 1), ∑ k' ∈ Finset.range (j' + 2), B_for j' k'
      else 0
    else if j ≤ n + 1 ∧ k ≤ j + 1 then c_op * B_for j k else 0
  refine ⟨⟨coeff_next, bound_next, ?_, ?_, ?_, fun _ ↦ ⟨by simp [coeff_next], by simp [bound_next]⟩,
    ?_, ?_⟩⟩
  · intro j k; dsimp [coeff_next]; split_ifs with hj hk hjk
    · exact ⟨periodic_finset_sum_real _ (fun j' hj' ↦ periodic_finset_sum_real _ (fun k' hk' ↦
          (hp_spec j' k' (Finset.mem_Icc.mp hj').1
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk'))).1)),
        ContDiff.sum (fun j' hj' ↦ ContDiff.sum (fun k' hk' ↦
          (hp_spec j' k' (Finset.mem_Icc.mp hj').1
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk'))).2.2.1))⟩
    · exact ⟨fun _ ↦ rfl, contDiff_const⟩
    · exact ⟨(hp_spec j k (Nat.one_le_iff_ne_zero.mpr hj) hjk.2).2.1,
        (hp_spec j k (Nat.one_le_iff_ne_zero.mpr hj) hjk.2).2.2.2.1⟩
    · exact ⟨fun _ ↦ rfl, contDiff_const⟩
  · intro j k; dsimp [bound_next]; split_ifs
    · exact mul_nonneg hc_op_pos.le (Finset.sum_nonneg (fun j' _ ↦
        Finset.sum_nonneg (fun k' _ ↦ hB_nonneg j' k')))
    · exact le_rfl
    · exact mul_nonneg hc_op_pos.le (hB_nonneg j k)
    · exact le_rfl
  · intro j k t; dsimp [coeff_next, bound_next]; split_ifs with hj hk hjk
    · rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j' hj' ↦ ?_))
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k' hk' ↦ ?_))
      exact (hp_spec j' k' (Finset.mem_Icc.mp hj').1
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk'))).2.2.2.2.2.1 t
    · simp
    · exact (hp_spec j k (Nat.one_le_iff_ne_zero.mpr hj) hjk.2).2.2.2.2.2.2 t
    · simp
  · rw [sum_Icc_zero_eq_add_Icc_one, modeMajorant_succ]
    have hj0 : ∑ k ∈ Finset.range (0 + 2), bound_next 0 k =
        c_op * ∑ j' ∈ Finset.Icc 1 (n + 1), ∑ k' ∈ Finset.range (j' + 2), B_for j' k' := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [bound_next]
    have hj_pos : (∑ j ∈ Finset.Icc 1 (n + 1), ∑ k ∈ Finset.range (j + 2), bound_next j k) =
        c_op * ∑ j ∈ Finset.Icc 1 (n + 1), ∑ k ∈ Finset.range (j + 2), B_for j k := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj ↦ Finset.sum_congr rfl (fun k hk ↦ ?_))
      have hj_bounds := Finset.mem_Icc.mp hj
      have hj_ne : j ≠ 0 := by omega
      have hk_le : k ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp [bound_next]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hj_ne h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h ⟨hj_bounds.2, hk_le⟩).elim)]
    rw [hj0, hj_pos, ← add_mul, hB_sum]
    have hcoeff : c_op + c_op = driftModeOpConst ε ω δ := by
      dsimp [c_op]; rw [driftModeOpConst_def]; ring
    rw [hcoeff, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a ha ↦ ?_)) hKq_nonneg
    have ha1 : a < n + 1 := Finset.mem_range.mp ha
    have ha2 : n - a < n + 1 := Nat.lt_succ_of_le (Nat.sub_le n a)
    rw [hbp_eq a ha1, hbp_eq (n - a) ha2]
    exact mul_le_mul (prev a ha1).tot_le (prev (n - a) ha2).tot_le
      (Finset.sum_nonneg (fun j₂ _ ↦
        Finset.sum_nonneg (fun k₂ _ ↦ (prev (n - a) ha2).b_nonneg j₂ k₂)))
      (modeMajorant_nonneg hM₀_nonneg hKq_nonneg a)
  · intro t
    rw [driftPerturbSeq_succ, funext hR_eq]
    have hcont_j : ∀ j ∈ Finset.Icc 1 (n + 1),
        Continuous (fun u : ℝ ↦ ∑ k ∈ Finset.range (j + 2),
          Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * u) * q_for j k u) := fun j _ ↦
      continuous_finset_sum_real _ (fun k _ ↦ by have := (hq_c1 j k).continuous; fun_prop)
    rw [linearDitherSolution_zero_finset_sum ε ω _ hcont_j t]
    have hinner : ∀ j ∈ Finset.Icc 1 (n + 1),
        linearDitherSolution ε ω 0 (fun u ↦ ∑ k ∈ Finset.range (j + 2),
          Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * u) * q_for j k u) t =
        Real.exp (ε * t) * (∑ k ∈ Finset.range (j + 2), (pair_ch j k).1 t) +
          ∑ k ∈ Finset.range (j + 2),
            Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) * (pair_ch j k).2 t := fun j hj ↦ by
      have hcont_k : ∀ k ∈ Finset.range (j + 2),
          Continuous (fun u : ℝ ↦ Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * u) * q_for j k u) :=
        fun k _ ↦ by have := (hq_c1 j k).continuous; fun_prop
      rw [linearDitherSolution_zero_finset_sum ε ω _ hcont_k t, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k hk ↦ (hp_spec j k (Finset.mem_Icc.mp hj).1
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).2.2.2.2.1 t)
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_Icc_zero_eq_add_Icc_one]
    congr 1
    · rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [coeff_next]
    · refine Finset.sum_congr rfl (fun j hj ↦ Finset.sum_congr rfl (fun k hk ↦ ?_))
      have hj_bounds := Finset.mem_Icc.mp hj
      have hj_ne : j ≠ 0 := by omega
      have hk_le : k ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp [coeff_next]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hj_ne h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h ⟨hj_bounds.2, hk_le⟩).elim)]

private noncomputable def canonicalModeRow {ε ω q₀ δ z₀_init : ℝ}
    (hε : 0 < ε) (hεδ : ε < δ) (hω : 0 < ω) :
    ∀ n : ℕ, BoundedModeRow ε ω q₀ δ z₀_init n
  | 0 => Classical.choice (boundedModeRow_zero hε hω)
  | n + 1 =>
    Classical.choice (boundedModeRow_step hε hεδ hω n (fun a _ ↦ canonicalModeRow hε hεδ hω a))

/-- Zeroth-order periodic-exponential mode decomposition: if $z$ solves the drift perturbation
hierarchy with $\omega > 0$ and $\epsilon \neq 0$, then there exist $\frac{2\pi}{\omega}$-periodic
$C^1$ functions $p_0^{(0)}, p_1^{(0)}$ such that
$z_0(t) = p_0^{(0)}(t) + e^{\epsilon t} p_1^{(0)}(t)$. -/
theorem supplemma2_zero {ε ω q₀ δ z₀_init : ℝ} (hω : 0 < ω) (hε : ε ≠ 0)
    {z : ℕ → ℝ → ℝ} (hz : IsDriftPerturbHierarchy ε ω q₀ δ z₀_init z) :
    ∃ p₀ p₁ : ℝ → ℝ, Function.Periodic p₀ (2 * Real.pi / ω) ∧
      Function.Periodic p₁ (2 * Real.pi / ω) ∧ ContDiff ℝ 1 p₀ ∧ ContDiff ℝ 1 p₁ ∧
      ∀ t : ℝ, z 0 t = p₀ t + Real.exp (ε * t) * p₁ t := by
  let q : ℝ → ℝ := fun t ↦ Real.sin (ω * t)
  have hq_per : Function.Periodic q (2 * Real.pi / ω) := by
    intro t; dsimp [q]
    have harg : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by
      have hω0 : ω ≠ 0 := hω.ne'; field_simp
    rw [harg, Real.sin_add_two_pi]
  have hode : ∀ t : ℝ,
      deriv (z 0) t + 2 * (-ε) * Real.sin (ω * t) ^ 2 * z 0 t = Real.exp (0 * t) * q t := by
    intro t; dsimp [q]; rw [zero_mul, Real.exp_zero, one_mul]; linarith [hz.zero_ode t]
  obtain ⟨p₁, p₂, hp₁_per, hp₂_per, hp₁_c1, hp₂_c1, hz0_eq, _⟩ :=
    driftcalclem hω (by simpa using neg_ne_zero.mpr hε) (by dsimp [q]; fun_prop)
      hq_per (hz.contDiff 0) hode
  refine ⟨p₂, p₁, hp₂_per, hp₁_per, hp₂_c1, hp₁_c1, fun t ↦ ?_⟩
  have ht := hz0_eq t; rw [neg_neg, zero_mul, Real.exp_zero, one_mul, add_comm] at ht; exact ht

/-- Higher-order periodic-exponential mode decomposition: if $z$ solves the drift perturbation
hierarchy with $0 < \epsilon < \delta$ and $\omega > 0$, then for every $n \ge 1$, there exist
$\frac{2\pi}{\omega}$-periodic $C^1$ functions $p_0, p_{jk}$ such that
$z_n(t) = e^{\epsilon t} p_0(t) + \sum_{j=1}^n \sum_{k=0}^{j+1} e^{(k\epsilon - j\delta) t}
p_{jk}(t)$. -/
theorem supplemma2_succ {ε ω q₀ δ z₀_init : ℝ} (hε : 0 < ε) (hεδ : ε < δ) (hω : 0 < ω)
    {z : ℕ → ℝ → ℝ} (hz : IsDriftPerturbHierarchy ε ω q₀ δ z₀_init z)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ p₀ : ℝ → ℝ, ∃ p : ℕ → ℕ → ℝ → ℝ,
      Function.Periodic p₀ (2 * Real.pi / ω) ∧ ContDiff ℝ 1 p₀ ∧
      (∀ j k : ℕ, Function.Periodic (p j k) (2 * Real.pi / ω) ∧ ContDiff ℝ 1 (p j k)) ∧
      ∀ t : ℝ, z n t = Real.exp (ε * t) * p₀ t + ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.range (j + 2),
          Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) * p j k t := by
  let row := canonicalModeRow (q₀ := q₀) (z₀_init := z₀_init) hε hεδ hω n
  refine ⟨row.c 0 1, row.c, (row.per_c1 0 1).1, (row.per_c1 0 1).2, row.per_c1, fun t ↦ ?_⟩
  rw [eq_driftPerturbSeq_aux hω.ne' hz n t, row.eq_seq t, sum_Icc_zero_eq_add_Icc_one,
    Finset.sum_range_succ, Finset.sum_range_one]
  have h0t : row.c 0 0 t = 0 := congrFun (row.zero_zero hn).1 t
  simp [h0t]

/-! ### Part 3: Truncated, General, and Unconditional Perturbation Series Resummation -/

/-- If the component mode functions are $T$-periodic, every truncated mode coefficient
`driftTruncatedModeCoeff` is $T$-periodic. -/
theorem periodic_driftTruncatedModeCoeff {T : ℝ} {p₀_0 p₁_0 : ℝ → ℝ} {p₀ : ℕ → ℝ → ℝ}
    {p : ℕ → ℕ → ℕ → ℝ → ℝ} (hp₀_0 : Function.Periodic p₀_0 T)
    (hp₁_0 : Function.Periodic p₁_0 T) (hp₀ : ∀ n : ℕ, Function.Periodic (p₀ n) T)
    (hp : ∀ n j k : ℕ, Function.Periodic (p n j k) T) (δ : ℝ) (N j k : ℕ) :
    Function.Periodic (driftTruncatedModeCoeff p₀_0 p₁_0 p₀ p δ N j k) T := by
  intro t
  simp only [driftTruncatedModeCoeff_def, hp₀_0 t, hp₁_0 t, hp₀ _ t, hp _ _ _ t]

/-- Finite-truncation resummation identity:
$\sum_{n=0}^N z_n(t)\delta^n = \sum_{j=0}^N \delta^j e^{-j\delta t} \sum_{k=0}^{j+1} e^{k\epsilon t}
p_{jk}^{[N]}(t)$. -/
theorem drifttheorem_partial_sum (ε δ : ℝ) (z : ℕ → ℝ → ℝ)
    (p₀_0 p₁_0 : ℝ → ℝ) (p₀ : ℕ → ℝ → ℝ) (p : ℕ → ℕ → ℕ → ℝ → ℝ)
    (hz0 : ∀ t : ℝ, z 0 t = p₀_0 t + Real.exp (ε * t) * p₁_0 t)
    (hzn : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, z n t = Real.exp (ε * t) * p₀ n t +
      ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.range (j + 2),
        Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) * p n j k t) (N : ℕ) (t : ℝ) :
    ∑ n ∈ Finset.range (N + 1), z n t * δ ^ n =
      ∑ j ∈ Finset.range (N + 1), δ ^ j * Real.exp (-(j : ℝ) * δ * t) *
        ∑ k ∈ Finset.range (j + 2),
          Real.exp ((k : ℝ) * ε * t) * driftTruncatedModeCoeff p₀_0 p₁_0 p₀ p δ N j k t := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one, Finset.sum_range_one, hz0 t,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [driftTruncatedModeCoeff_def]
  | succ M ih =>
    rw [Finset.sum_range_succ _ (M + 1), ih, hzn (M + 1) (Nat.le_add_left 1 M) t]
    rw [sum_range_succ_eq_zero_add_Icc_one _ (M + 1), sum_range_succ_eq_zero_add_Icc_one _ M]
    have hj0_M : δ ^ 0 * Real.exp (-(0 : ℕ) * δ * t) * ∑ k ∈ Finset.range (0 + 2),
          Real.exp ((k : ℝ) * ε * t) * driftTruncatedModeCoeff p₀_0 p₁_0 p₀ p δ M 0 k t =
        p₀_0 t + Real.exp (ε * t) * (p₁_0 t + ∑ n ∈ Finset.Icc 1 M, δ ^ n * p₀ n t) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [driftTruncatedModeCoeff_def]
    have hj0_M1 : δ ^ 0 * Real.exp (-(0 : ℕ) * δ * t) * ∑ k ∈ Finset.range (0 + 2),
          Real.exp ((k : ℝ) * ε * t) * driftTruncatedModeCoeff p₀_0 p₁_0 p₀ p δ (M + 1) 0 k t =
        p₀_0 t + Real.exp (ε * t) * (p₁_0 t + ∑ n ∈ Finset.Icc 1 M, δ ^ n * p₀ n t) +
          Real.exp (ε * t) * p₀ (M + 1) t * δ ^ (M + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [driftTruncatedModeCoeff_def]
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 M)]; simp; ring
    have hempty : (∑ j ∈ Finset.Icc 1 M, δ ^ j * Real.exp (-(j : ℝ) * δ * t) *
          ∑ k ∈ Finset.range (j + 2),
            Real.exp ((k : ℝ) * ε * t) * driftTruncatedModeCoeff p₀_0 p₁_0 p₀ p δ M j k t) =
        ∑ j ∈ Finset.Icc 1 (M + 1), δ ^ j * Real.exp (-(j : ℝ) * δ * t) *
          ∑ k ∈ Finset.range (j + 2),
            Real.exp ((k : ℝ) * ε * t) * driftTruncatedModeCoeff p₀_0 p₁_0 p₀ p δ M j k t := by
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 M)]
      have htop : δ ^ (M + 1) * Real.exp (-((M + 1 : ℕ) : ℝ) * δ * t) *
          ∑ k ∈ Finset.range (M + 1 + 2), Real.exp ((k : ℝ) * ε * t) *
            driftTruncatedModeCoeff p₀_0 p₁_0 p₀ p δ M (M + 1) k t = 0 := by
        simp [driftTruncatedModeCoeff_def]
      rw [htop, add_zero]
    have hrest : (∑ j ∈ Finset.Icc 1 (M + 1), δ ^ j * Real.exp (-(j : ℝ) * δ * t) *
          ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * t) *
            driftTruncatedModeCoeff p₀_0 p₁_0 p₀ p δ (M + 1) j k t) =
        (∑ j ∈ Finset.Icc 1 M, δ ^ j * Real.exp (-(j : ℝ) * δ * t) *
          ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * t) *
            driftTruncatedModeCoeff p₀_0 p₁_0 p₀ p δ M j k t) +
        (∑ j ∈ Finset.Icc 1 (M + 1), ∑ k ∈ Finset.range (j + 2),
          Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) * p (M + 1) j k t) * δ ^ (M + 1) := by
      rw [hempty, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j hj ↦ ?_)
      have hj_bounds := Finset.mem_Icc.mp hj
      have hj_ne : j ≠ 0 := by omega
      have hj_le : j ≤ M + 1 := hj_bounds.2
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      have hM1 : driftTruncatedModeCoeff p₀_0 p₁_0 p₀ p δ (M + 1) j k t =
          ∑ n ∈ Finset.Icc j (M + 1), δ ^ (n - j) * p n j k t := by
        rw [driftTruncatedModeCoeff_def]; exact ite_eq_right_iff.mpr (fun h ↦ (hj_ne h).elim)
      have hM : driftTruncatedModeCoeff p₀_0 p₁_0 p₀ p δ M j k t =
          ∑ n ∈ Finset.Icc j M, δ ^ (n - j) * p n j k t := by
        rw [driftTruncatedModeCoeff_def]; exact ite_eq_right_iff.mpr (fun h ↦ (hj_ne h).elim)
      rw [hM1, hM, Finset.sum_Icc_succ_top hj_le]
      have hexp_split : Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) =
          Real.exp (-(j : ℝ) * δ * t) * Real.exp ((k : ℝ) * ε * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpow_split : δ ^ (M + 1) = δ ^ j * δ ^ (M + 1 - j) := by
        rw [← pow_add, Nat.add_sub_of_le hj_le]
      rw [hexp_split, hpow_split]; ring
    rw [hj0_M, hj0_M1, hrest]; ring

/-- If the component mode functions are $T$-periodic, every infinite-series resummed mode
coefficient `driftResummedModeCoeff` is $T$-periodic. -/
theorem periodic_driftResummedModeCoeff {T : ℝ} {p₀_0 p₁_0 : ℝ → ℝ} {p₀ : ℕ → ℝ → ℝ}
    {p : ℕ → ℕ → ℕ → ℝ → ℝ} (hp₀_0 : Function.Periodic p₀_0 T)
    (hp₁_0 : Function.Periodic p₁_0 T) (hp₀ : ∀ n : ℕ, Function.Periodic (p₀ n) T)
    (hp : ∀ n j k : ℕ, Function.Periodic (p n j k) T) (δ : ℝ) (j k : ℕ) :
    Function.Periodic (driftResummedModeCoeff p₀_0 p₁_0 p₀ p δ j k) T := by
  intro t
  simp only [driftResummedModeCoeff_def, hp₀_0 t, hp₁_0 t, hp₀ _ t, hp _ _ _ t]

/-- General Fubini resummation identity for arbitrary mode tables: whenever the homogeneous mode
series, column mode series, and 2D mode grid are summable,
$\sum_{n=0}^\infty z_n(t)\delta^n =
\sum_{j=0}^\infty \delta^j e^{-j\delta t} \sum_{k=0}^{j+1} e^{k\epsilon t} p_{jk}(t)$. -/
theorem drifttheorem_resum (ε δ : ℝ) (z : ℕ → ℝ → ℝ)
    (p₀_0 p₁_0 : ℝ → ℝ) (p₀ : ℕ → ℝ → ℝ) (p : ℕ → ℕ → ℕ → ℝ → ℝ)
    (hz0 : ∀ t : ℝ, z 0 t = p₀_0 t + Real.exp (ε * t) * p₁_0 t)
    (hzn : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, z n t = Real.exp (ε * t) * p₀ n t +
      ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.range (j + 2),
        Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) * p n j k t) (t : ℝ)
    (hsum_p₀ : Summable (fun m : ℕ ↦ δ ^ (m + 1) * p₀ (m + 1) t))
    (hsum_mode : ∀ j : ℕ, ∀ k ∈ Finset.range (j + 3),
      Summable (fun m : ℕ ↦ δ ^ m * p (j + 1 + m) (j + 1) k t))
    (hsum_grid : Summable (fun rj : ℕ × ℕ ↦ if rj.2 ≤ rj.1 then
        (∑ k ∈ Finset.range (rj.2 + 3), Real.exp (((k : ℝ) * ε - ((rj.2 + 1 : ℕ) : ℝ) * δ) * t) *
            p (rj.1 + 1) (rj.2 + 1) k t) * δ ^ (rj.1 + 1)
      else 0)) :
    Summable (fun n : ℕ ↦ z n t * δ ^ n) ∧
      Summable (fun j : ℕ ↦ δ ^ j * Real.exp (-(j : ℝ) * δ * t) *
        ∑ k ∈ Finset.range (j + 2),
          Real.exp ((k : ℝ) * ε * t) * driftResummedModeCoeff p₀_0 p₁_0 p₀ p δ j k t) ∧
      ∑' n : ℕ, z n t * δ ^ n =
        ∑' j : ℕ, (δ ^ j * Real.exp (-(j : ℝ) * δ * t) * ∑ k ∈ Finset.range (j + 2),
          Real.exp ((k : ℝ) * ε * t) * driftResummedModeCoeff p₀_0 p₁_0 p₀ p δ j k t) := by
  let Ψ : ℕ → ℕ → ℝ := fun r j ↦
    if j ≤ r then (∑ k ∈ Finset.range (j + 3),
      Real.exp (((k : ℝ) * ε - ((j + 1 : ℕ) : ℝ) * δ) * t) *
        p (r + 1) (j + 1) k t) * δ ^ (r + 1) else 0
  have hΨ_grid : Summable (Function.uncurry Ψ) := hsum_grid
  have hΨ_row_eq : ∀ r : ℕ, (∑' j : ℕ, Ψ r j) =
      (∑ j ∈ Finset.Icc 1 (r + 1), ∑ k ∈ Finset.range (j + 2),
        Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) * p (r + 1) j k t) * δ ^ (r + 1) := by
    intro r; rw [tsum_eq_sum (s := Finset.range (r + 1))]
    · rw [Finset.sum_mul]
      have hIco : Finset.Icc 1 (r + 1) = Finset.Ico 1 (r + 2) := rfl
      rw [hIco, ← Finset.sum_Ico_add' (fun j ↦ (∑ k ∈ Finset.range (j + 2),
        Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) * p (r + 1) j k t) * δ ^ (r + 1)) 0 (r + 1) 1,
        Nat.Ico_zero_eq_range]
      refine Finset.sum_congr rfl (fun j hj ↦ ?_)
      have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp [Ψ]; rw [ite_eq_left_iff.mpr (fun h ↦ (h hj_le).elim)]
    · intro j hj
      have hj_gt : ¬ j ≤ r := by rw [Finset.mem_range, not_lt] at hj; omega
      dsimp [Ψ]; exact ite_eq_right_iff.mpr (fun h ↦ (hj_gt h).elim)
  have hΨ_col_eq : ∀ j : ℕ, (∑' r : ℕ, Ψ r j) =
      δ ^ (j + 1) * Real.exp (-((j + 1 : ℕ) : ℝ) * δ * t) * ∑ k ∈ Finset.range (j + 1 + 2),
          Real.exp ((k : ℝ) * ε * t) * driftResummedModeCoeff p₀_0 p₁_0 p₀ p δ (j + 1) k t := by
    intro j
    have hΨ_col_sum : Summable (fun r : ℕ ↦ Ψ r j) := hΨ_grid.prod_symm.prod_factor j
    rw [← hΨ_col_sum.sum_add_tsum_nat_add j]
    have hinit_zero : ∑ r ∈ Finset.range j, Ψ r j = 0 := by
      refine Finset.sum_eq_zero (fun r hr ↦ ?_)
      have hr_lt : ¬ j ≤ r := not_le.mpr (Finset.mem_range.mp hr)
      dsimp [Ψ]; exact ite_eq_right_iff.mpr (fun h ↦ (hr_lt h).elim)
    rw [hinit_zero, zero_add]
    have hshift : (fun m : ℕ ↦ Ψ (m + j) j) = fun m : ℕ ↦ ∑ k ∈ Finset.range (j + 3),
        (δ ^ (j + 1) * Real.exp (-((j + 1 : ℕ) : ℝ) * δ * t) * Real.exp ((k : ℝ) * ε * t)) *
          (δ ^ m * p (j + 1 + m) (j + 1) k t) := by
      ext m
      have hle : j ≤ m + j := Nat.le_add_left j m
      have hm_eq : m + j + 1 = j + 1 + m := by omega
      dsimp [Ψ]; rw [ite_eq_left_iff.mpr (fun h ↦ (h hle).elim), Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      rw [hm_eq, pow_add]
      have hexp_split : Real.exp (((k : ℝ) * ε - ((j + 1 : ℕ) : ℝ) * δ) * t) =
          Real.exp (-((j + 1 : ℕ) : ℝ) * δ * t) * Real.exp ((k : ℝ) * ε * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split]; ring
    rw [hshift, Summable.tsum_finsetSum (fun k hk ↦ (hsum_mode j k hk).mul_left _), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    rw [tsum_mul_left, driftResummedModeCoeff_def]; simp [mul_assoc, mul_left_comm, mul_comm]
  have hΨ_prod : Summable (fun r : ℕ ↦ ∑' j : ℕ, Ψ r j) := hΨ_grid.prod
  have hΨ_comm : (∑' r : ℕ, ∑' j : ℕ, Ψ r j) = ∑' j : ℕ, ∑' r : ℕ, Ψ r j :=
    hΨ_grid.tsum_comm.symm
  have htail_eq : (fun r : ℕ ↦ z (r + 1) t * δ ^ (r + 1)) =
      fun r : ℕ ↦ Real.exp (ε * t) * (δ ^ (r + 1) * p₀ (r + 1) t) + ∑' j : ℕ, Ψ r j := by
    ext r; rw [hzn (r + 1) (Nat.le_add_left 1 r) t, add_mul, hΨ_row_eq r]; congr 1; ring
  have htail_sum : Summable (fun r : ℕ ↦ z (r + 1) t * δ ^ (r + 1)) := by
    rw [htail_eq]; exact (hsum_p₀.mul_left (Real.exp (ε * t))).add hΨ_prod
  have hz_sum : Summable (fun n : ℕ ↦ z n t * δ ^ n) := (summable_nat_add_iff 1).mp htail_sum
  have hcol_sum : Summable (fun j : ℕ ↦ δ ^ (j + 1) * Real.exp (-((j + 1 : ℕ) : ℝ) * δ * t) *
      ∑ k ∈ Finset.range (j + 1 + 2),
        Real.exp ((k : ℝ) * ε * t) * driftResummedModeCoeff p₀_0 p₁_0 p₀ p δ (j + 1) k t) := by
    have h : Summable (fun j : ℕ ↦ ∑' r : ℕ, Ψ r j) := hΨ_grid.prod_symm.prod
    simpa only [hΨ_col_eq] using h
  have hrhs_sum : Summable (fun j : ℕ ↦ δ ^ j * Real.exp (-(j : ℝ) * δ * t) *
      ∑ k ∈ Finset.range (j + 2),
        Real.exp ((k : ℝ) * ε * t) * driftResummedModeCoeff p₀_0 p₁_0 p₀ p δ j k t) :=
    (summable_nat_add_iff 1).mp hcol_sum
  refine ⟨hz_sum, hrhs_sum, ?_⟩
  rw [hz_sum.tsum_eq_zero_add, pow_zero, mul_one, hz0 t, htail_eq,
    (hsum_p₀.mul_left (Real.exp (ε * t))).tsum_add hΨ_prod, tsum_mul_left, hΨ_comm,
    hrhs_sum.tsum_eq_zero_add]
  have hj0 : δ ^ 0 * Real.exp (-(0 : ℕ) * δ * t) * ∑ k ∈ Finset.range (0 + 2),
        Real.exp ((k : ℝ) * ε * t) * driftResummedModeCoeff p₀_0 p₁_0 p₀ p δ 0 k t =
      p₀_0 t + Real.exp (ε * t) * p₁_0 t +
        Real.exp (ε * t) * ∑' m : ℕ, δ ^ (m + 1) * p₀ (m + 1) t := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [driftResummedModeCoeff_def, mul_add, add_assoc]
  rw [hj0, tsum_congr hΨ_col_eq]; ring

/-- Unconditional mode-series convergence and resummation under the explicit quantitative bound
$4 K(\epsilon, \omega, \delta) |q_0| M_0(\epsilon, \omega, z_{0,\mathrm{init}}) \delta \le 1$:
for $0 < \epsilon < \delta$ and $\omega > 0$, there exist $\frac{2\pi}{\omega}$-periodic
continuous coefficient functions $P_{jk}$ such that for every $t \ge 0$, the perturbation series
$\sum_{n=0}^\infty z_n(t) \delta^n$ converges absolutely and equals the resummed expansion
$\sum_{j=0}^\infty (\delta e^{-\delta t})^j \sum_{k=0}^{j+1} e^{k\epsilon t} P_{jk}(t)$. -/
theorem drifttheorem_of_bound {ε ω q₀ δ z₀_init : ℝ}
    (hε : 0 < ε) (hεδ : ε < δ) (hω : 0 < ω)
    (hcrit : 4 * driftModeOpConst ε ω δ * |q₀| * driftModeBoundZero ε ω z₀_init * δ ≤ 1) :
    ∃ P : ℕ → ℕ → ℝ → ℝ,
      (∀ j k : ℕ, Function.Periodic (P j k) (2 * Real.pi / ω) ∧ Continuous (P j k)) ∧
      ∀ t : ℝ, 0 ≤ t →
        Summable (fun n : ℕ ↦ ‖driftPerturbSeq ε ω q₀ δ z₀_init n t * δ ^ n‖) ∧
        Summable (fun j : ℕ ↦ (δ * Real.exp (-δ * t)) ^ j *
          ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * t) * P j k t) ∧
        ∑' n : ℕ, driftPerturbSeq ε ω q₀ δ z₀_init n t * δ ^ n =
          ∑' j : ℕ, (δ * Real.exp (-δ * t)) ^ j *
            ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * t) * P j k t := by
  have hδ : 0 < δ := hε.trans hεδ
  let M₀ : ℝ := driftModeBoundZero ε ω z₀_init
  let Kq : ℝ := driftModeOpConst ε ω δ * |q₀|
  have hM₀_nonneg : 0 ≤ M₀ := by dsimp [M₀]; rw [driftModeBoundZero_def]; positivity
  have hKq_nonneg : 0 ≤ Kq := by
    dsimp [Kq]; rw [driftModeOpConst_def]
    exact mul_nonneg (div_nonneg (by positivity) (by linarith)) (abs_nonneg q₀)
  have hβ_sum : Summable (fun n : ℕ ↦ modeMajorant M₀ Kq n * δ ^ n) :=
    (modeMajorant_summable hM₀_nonneg hKq_nonneg hδ.le (by dsimp [Kq, M₀]; linarith)).1
  let rows := canonicalModeRow (q₀ := q₀) (z₀_init := z₀_init) hε hεδ hω
  let coeff : ℕ → ℕ → ℕ → ℝ → ℝ := fun n ↦ (rows n).c
  let bound : ℕ → ℕ → ℕ → ℝ := fun n ↦ (rows n).b
  let p₀_0 : ℝ → ℝ := coeff 0 0 0
  let p₁_0 : ℝ → ℝ := coeff 0 0 1
  let p₀ : ℕ → ℝ → ℝ := fun n ↦ coeff n 0 1
  let P : ℕ → ℕ → ℝ → ℝ := driftResummedModeCoeff p₀_0 p₁_0 p₀ coeff δ
  have hbound_entry : ∀ n j k : ℕ, j ≤ n → k ∈ Finset.range (j + 2) → ∀ t : ℝ,
      |coeff n j k t| ≤ modeMajorant M₀ Kq n := fun n j k hjn hk t ↦
    ((rows n).abs_le j k t).trans
      ((Finset.single_le_sum (fun k' _ ↦ (rows n).b_nonneg j k') hk).trans
        ((Finset.single_le_sum (f := fun j' ↦ ∑ k' ∈ Finset.range (j' + 2), bound n j' k')
          (fun j' _ ↦ Finset.sum_nonneg (fun k' _ ↦ (rows n).b_nonneg j' k'))
          (Finset.mem_Icc.mpr ⟨Nat.zero_le j, hjn⟩)).trans (rows n).tot_le))
  have hbound_p0 : ∀ n : ℕ, ∀ t : ℝ, |p₀ n t| ≤ modeMajorant M₀ Kq n :=
    fun n t ↦ hbound_entry n 0 1 (Nat.zero_le n) (Finset.mem_range.mpr (by omega)) t
  have hshift_sum : ∀ j : ℕ,
      Summable (fun m : ℕ ↦ (δ ^ j)⁻¹ * (modeMajorant M₀ Kq (j + m) * δ ^ (j + m))) := fun j ↦
    (((summable_nat_add_iff j).mpr hβ_sum).congr (fun m ↦ by rw [Nat.add_comm])).mul_left _
  have hshift_bound : ∀ j k : ℕ, k ∈ Finset.range (j + 2) → ∀ m : ℕ, ∀ t : ℝ,
      ‖δ ^ m * coeff (j + m) j k t‖ ≤
        (δ ^ j)⁻¹ * (modeMajorant M₀ Kq (j + m) * δ ^ (j + m)) := fun j k hk m t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hδ _), pow_add]
    have hδj : δ ^ j ≠ 0 := (pow_pos hδ j).ne'
    have hcancel : (δ ^ j)⁻¹ * (modeMajorant M₀ Kq (j + m) * (δ ^ j * δ ^ m)) =
        δ ^ m * modeMajorant M₀ Kq (j + m) := by field_simp [hδj]
    rw [hcancel]
    exact mul_le_mul_of_nonneg_left (hbound_entry (j + m) j k (Nat.le_add_right j m) hk t)
      (pow_nonneg hδ.le _)
  have hsum_p₀ : ∀ t : ℝ, Summable (fun m : ℕ ↦ δ ^ (m + 1) * p₀ (m + 1) t) := fun t ↦
    Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr hβ_sum) (fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hδ _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hbound_p0 (m + 1) t) (pow_nonneg hδ.le _))
  let P' : ℕ → ℕ → ℝ → ℝ := fun j k ↦ if k < j + 2 then P j k else 0
  have hP'_per_cont : ∀ j k : ℕ,
      Function.Periodic (P' j k) (2 * Real.pi / ω) ∧ Continuous (P' j k) := by
    intro j k; dsimp [P']; split_ifs with hk_lt
    · refine ⟨periodic_driftResummedModeCoeff ((rows 0).per_c1 0 0).1 ((rows 0).per_c1 0 1).1
        (fun n ↦ ((rows n).per_c1 0 1).1) (fun n j' k' ↦ ((rows n).per_c1 j' k').1) δ j k, ?_⟩
      have hfun : P j k = fun t ↦ if j = 0 then
          if k = 0 then p₀_0 t else if k = 1 then p₁_0 t + ∑' m : ℕ, δ ^ (m + 1) * p₀ (m + 1) t
          else 0 else ∑' m : ℕ, δ ^ m * coeff (j + m) j k t :=
        funext (driftResummedModeCoeff_def p₀_0 p₁_0 p₀ coeff δ j k)
      rw [hfun]
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte]
        by_cases hk0 : k = 0
        · simp only [hk0, ↓reduceIte]; exact ((rows 0).per_c1 0 0).2.continuous
        · simp only [hk0, ↓reduceIte]
          by_cases hk1 : k = 1
          · simp only [hk1, ↓reduceIte]
            refine ((rows 0).per_c1 0 1).2.continuous.add (continuous_tsum (fun m ↦
              continuous_const.mul ((rows (m + 1)).per_c1 0 1).2.continuous)
              ((summable_nat_add_iff 1).mpr hβ_sum) (fun m t ↦ by
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hδ _), mul_comm]
                exact mul_le_mul_of_nonneg_right (hbound_p0 (m + 1) t) (pow_nonneg hδ.le _)))
          · simp only [hk1, ↓reduceIte]; exact continuous_const
      · simp only [hj, ↓reduceIte]
        exact continuous_tsum
          (fun m ↦ continuous_const.mul ((rows (j + m)).per_c1 j k).2.continuous)
          (hshift_sum j) (hshift_bound j k (Finset.mem_range.mpr hk_lt))
    · exact ⟨fun _ ↦ rfl, continuous_const⟩
  refine ⟨P', hP'_per_cont, fun t ht ↦ ?_⟩
  have hexp_le : ∀ j k : ℕ, k ≤ j + 1 →
      Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) ≤ Real.exp (ε * t) := fun j k hk_le ↦ by
    apply Real.exp_le_exp.mpr
    have hk_cast : (k : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast hk_le
    have hdiff : (k : ℝ) * ε - (j : ℝ) * δ ≤ ε := by
      have : 0 ≤ (j : ℝ) * (δ - ε) := mul_nonneg (Nat.cast_nonneg j) (by linarith)
      nlinarith
    exact mul_le_mul_of_nonneg_right hdiff ht
  have hz0_eq : ∀ s : ℝ,
      driftPerturbSeq ε ω q₀ δ z₀_init 0 s = p₀_0 s + Real.exp (ε * s) * p₁_0 s := fun s ↦ by
    have h := (rows 0).eq_seq s
    rw [Finset.Icc_self, Finset.sum_singleton, Finset.sum_range_succ, Finset.sum_range_one] at h
    simpa [p₀_0, p₁_0, coeff] using h
  have hzn_eq : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ,
      driftPerturbSeq ε ω q₀ δ z₀_init n s = Real.exp (ε * s) * p₀ n s +
        ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.range (j + 2),
          Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * s) * coeff n j k s := fun n hn s ↦ by
    have h := (rows n).eq_seq s
    rw [sum_Icc_zero_eq_add_Icc_one, Finset.sum_range_succ, Finset.sum_range_one] at h
    have h0s : coeff n 0 0 s = 0 := congrFun ((rows n).zero_zero hn).1 s
    simpa [p₀, coeff, h0s] using h
  have hz_abs_bound : ∀ n : ℕ,
      ‖driftPerturbSeq ε ω q₀ δ z₀_init n t * δ ^ n‖ ≤
        Real.exp (ε * t) * (modeMajorant M₀ Kq n * δ ^ n) := fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hδ n), (rows n).eq_seq t]
    have hsum_le : |∑ j ∈ Finset.Icc 0 n, ∑ k ∈ Finset.range (j + 2),
          Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) * coeff n j k t| ≤
        Real.exp (ε * t) * modeMajorant M₀ Kq n := by
      have h1 : (∑ j ∈ Finset.Icc 0 n, |∑ k ∈ Finset.range (j + 2),
            Real.exp (((k : ℝ) * ε - (j : ℝ) * δ) * t) * coeff n j k t|) ≤
          ∑ j ∈ Finset.Icc 0 n, ∑ k ∈ Finset.range (j + 2), Real.exp (ε * t) * bound n j k :=
        Finset.sum_le_sum (fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun k hk ↦ by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul (hexp_le j k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
              ((rows n).abs_le j k t) (abs_nonneg _) (Real.exp_pos _).le)))
      refine (Finset.abs_sum_le_sum_abs _ _).trans (h1.trans ?_)
      simp_rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (rows n).tot_le (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_right hsum_le (pow_nonneg hδ.le n)
    linarith
  have hz_norm_sum : Summable (fun n : ℕ ↦ ‖driftPerturbSeq ε ω q₀ δ z₀_init n t * δ ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hz_abs_bound (hβ_sum.mul_left _)
  let Ψ : ℕ × ℕ → ℝ := fun rj ↦ if rj.2 ≤ rj.1 then
      (∑ k ∈ Finset.range (rj.2 + 3), Real.exp (((k : ℝ) * ε - ((rj.2 + 1 : ℕ) : ℝ) * δ) * t) *
        coeff (rj.1 + 1) (rj.2 + 1) k t) * δ ^ (rj.1 + 1)
    else 0
  have hΨ_grid : Summable Ψ := by
    refine Summable.of_norm ?_
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun r ↦ summable_of_ne_finset_zero (s := Finset.range (r + 1)) (fun j hj ↦ ?_), ?_⟩
    · have hj_gt : ¬ j ≤ r := by rw [Finset.mem_range, not_lt] at hj; omega
      simp [Ψ, hj_gt]
    · have hrow_le : ∀ r : ℕ, (∑' j : ℕ, ‖Ψ (r, j)‖) ≤
          Real.exp (ε * t) * (modeMajorant M₀ Kq (r + 1) * δ ^ (r + 1)) := fun r ↦ by
        rw [tsum_eq_sum (s := Finset.range (r + 1))]
        · have h1 : (∑ j ∈ Finset.range (r + 1), ‖Ψ (r, j)‖) ≤
              ∑ j ∈ Finset.range (r + 1),
                Real.exp (ε * t) * (∑ k ∈ Finset.range (j + 3), bound (r + 1) (j + 1) k) *
                  δ ^ (r + 1) := Finset.sum_le_sum (fun j hj ↦ by
            have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [Real.norm_eq_abs]; dsimp [Ψ]
            rw [ite_eq_left_iff.mpr (fun h ↦ (h hj_le).elim), abs_mul, abs_of_pos (pow_pos hδ _)]
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hδ.le _)
            rw [Finset.mul_sum]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k hk ↦ ?_))
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul (hexp_le (j + 1) k (by have := Finset.mem_range.mp hk; omega))
              ((rows (r + 1)).abs_le (j + 1) k t) (abs_nonneg _) (Real.exp_pos _).le)
          refine h1.trans ?_
          have hpull : (∑ j ∈ Finset.range (r + 1),
                Real.exp (ε * t) * (∑ k ∈ Finset.range (j + 3), bound (r + 1) (j + 1) k) *
                  δ ^ (r + 1)) =
              Real.exp (ε * t) *
                ((∑ j ∈ Finset.Icc 1 (r + 1), ∑ k ∈ Finset.range (j + 2), bound (r + 1) j k) *
                  δ ^ (r + 1)) := by
            have hIco : Finset.Icc 1 (r + 1) = Finset.Ico 1 (r + 2) := rfl
            rw [hIco, ← Finset.sum_Ico_add'
              (fun j ↦ ∑ k ∈ Finset.range (j + 2), bound (r + 1) j k) 0 (r + 1) 1,
              Nat.Ico_zero_eq_range, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ ↦ by ring)
          rw [hpull]
          have hsub : (∑ j ∈ Finset.Icc 1 (r + 1), ∑ k ∈ Finset.range (j + 2), bound (r + 1) j k) ≤
              ∑ j ∈ Finset.Icc 0 (r + 1), ∑ k ∈ Finset.range (j + 2), bound (r + 1) j k := by
            rw [sum_Icc_zero_eq_add_Icc_one]
            linarith [Finset.sum_nonneg (s := Finset.range (0 + 2))
              (fun k _ ↦ (rows (r + 1)).b_nonneg 0 k)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hsub.trans (rows (r + 1)).tot_le) (pow_nonneg hδ.le _))
            (Real.exp_pos _).le
        · intro j hj
          have hj_gt : ¬ j ≤ r := by rw [Finset.mem_range, not_lt] at hj; omega
          simp [Ψ, hj_gt]
      exact Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg (fun _ ↦ norm_nonneg _)) hrow_le
        (((summable_nat_add_iff 1).mpr hβ_sum).mul_left _)
  obtain ⟨_, hrhs_sum, hresum⟩ :=
    drifttheorem_resum ε δ (driftPerturbSeq ε ω q₀ δ z₀_init) p₀_0 p₁_0 p₀ coeff
      hz0_eq hzn_eq t (hsum_p₀ t)
      (fun j k hk ↦ Summable.of_norm_bounded (hshift_sum (j + 1))
        (fun m ↦ hshift_bound (j + 1) k hk m t))
      hΨ_grid
  have hrhs_congr : (fun j : ℕ ↦ δ ^ j * Real.exp (-(j : ℝ) * δ * t) *
        ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * t) * P j k t) =
      fun j : ℕ ↦ (δ * Real.exp (-δ * t)) ^ j *
        ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * t) * P' j k t := by
    ext j
    have hpow : (δ * Real.exp (-δ * t)) ^ j = δ ^ j * Real.exp (-(j : ℝ) * δ * t) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    rw [hpow]; congr 1
    refine Finset.sum_congr rfl (fun k hk ↦ ?_)
    have hk_lt : k < j + 2 := Finset.mem_range.mp hk
    dsimp [P']; rw [ite_eq_left_iff.mpr (fun h ↦ (h hk_lt).elim)]
  rw [hrhs_congr] at hrhs_sum hresum
  exact ⟨hz_norm_sum, hrhs_sum, hresum⟩

/-- Unconditional periodic-exponential drift mode resummation step of Proposition III.2: for any
$0 < \epsilon < \delta$, $\omega > 0$, and initial value
$z_{0,\mathrm{init}} \in \mathbb{R}$, there exists a positive threshold $Q_{\max} > 0$ such that
for every drift amplitude $q_0$ with $|q_0| \le Q_{\max}$, there exist
$\frac{2\pi}{\omega}$-periodic continuous coefficient functions $P_{jk}$ such that for every
$t \ge 0$, the perturbation series $\sum_{n=0}^\infty z_n(t)\delta^n$ converges absolutely and
equals $\sum_{j=0}^\infty (\delta e^{-\delta t})^j \sum_{k=0}^{j+1} e^{k\epsilon t} P_{jk}(t)$.
(Combined with `DriftSeriesSolution.drift_perturbSeries_solves_riccati` and the Grönwall
comparison above in `DriftFullLoop.drifttheorem_full_loop_bound` and
`DriftAsymptotics.drifttheorem_full_loop_isBigO_eps_sq`.) -/
theorem drifttheorem {ε ω δ : ℝ} (hε : 0 < ε) (hεδ : ε < δ) (hω : 0 < ω) (z₀_init : ℝ) :
    ∃ Qmax : ℝ, 0 < Qmax ∧ ∀ q₀ : ℝ, |q₀| ≤ Qmax →
      ∃ P : ℕ → ℕ → ℝ → ℝ,
        (∀ j k : ℕ, Function.Periodic (P j k) (2 * Real.pi / ω) ∧ Continuous (P j k)) ∧
        ∀ t : ℝ, 0 ≤ t →
          Summable (fun n : ℕ ↦ ‖driftPerturbSeq ε ω q₀ δ z₀_init n t * δ ^ n‖) ∧
          Summable (fun j : ℕ ↦ (δ * Real.exp (-δ * t)) ^ j *
            ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * t) * P j k t) ∧
          ∑' n : ℕ, driftPerturbSeq ε ω q₀ δ z₀_init n t * δ ^ n =
            ∑' j : ℕ, (δ * Real.exp (-δ * t)) ^ j *
              ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * t) * P j k t := by
  have hδ : 0 < δ := hε.trans hεδ
  have hK_pos : 0 < driftModeOpConst ε ω δ := by
    rw [driftModeOpConst_def]; exact div_pos (by positivity) (by linarith)
  have hM₀_pos : 0 < driftModeBoundZero ε ω z₀_init := by
    rw [driftModeBoundZero_def]
    have h1 : 0 ≤ |z₀_init| * Real.exp (ε / (2 * ω)) := by positivity
    have h2 : 0 < 2 * Real.exp (ε / ω) / ε := by positivity
    linarith
  let denom : ℝ := 4 * driftModeOpConst ε ω δ * driftModeBoundZero ε ω z₀_init * δ
  have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
  refine ⟨denom⁻¹, inv_pos.mpr hdenom_pos, fun q₀ hq₀ ↦ ?_⟩
  have hcrit : 4 * driftModeOpConst ε ω δ * |q₀| * driftModeBoundZero ε ω z₀_init * δ ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hq₀ hdenom_pos.le
    rw [mul_inv_cancel₀ hdenom_pos.ne'] at hmul
    have hrearr : 4 * driftModeOpConst ε ω δ * |q₀| * driftModeBoundZero ε ω z₀_init * δ =
        denom * |q₀| := by dsimp [denom]; ring
    linarith
  exact drifttheorem_of_bound hε hεδ hω hcrit

/-! ### Part 4: $\mathcal{O}(\epsilon^2)$ Grönwall Comparison Between Full Loop and Riccati ODEs -/

private theorem gronwallBound_zero_le {K B s : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) :
    gronwallBound 0 K B s ≤ B * s * Real.exp (K * s) := by
  by_cases hK0 : K = 0
  · subst hK0; simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK0]; dsimp only; rw [zero_mul, zero_add]
    have hexp_sub : Real.exp (K * s) - 1 ≤ K * s * Real.exp (K * s) := by
      have h1 : 1 - K * s ≤ Real.exp (-(K * s)) := by linarith [Real.add_one_le_exp (-(K * s))]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (K * s)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      linarith
    have hdiv := mul_le_mul_of_nonneg_left hexp_sub (div_nonneg hB hK)
    have hcancel : B / K * (K * s * Real.exp (K * s)) = B * s * Real.exp (K * s) := by
      field_simp [hK0]
    linarith

private theorem mem_nhdsWithin_Ici_of_mem_Ico {a b s : ℝ} (hs : s ∈ Set.Ico a b) :
    Set.Icc a b ∈ nhdsWithin s (Set.Ici s) :=
  Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici s) (Iio_mem_nhds hs.2))
    (fun _ hx ↦ ⟨hs.1.trans hx.1, hx.2.le⟩)

/-- Quantitative Grönwall comparison between the reciprocal error trajectory of the full
drift-modified extremum seeking loop ODE and the first-order Riccati ODE on $[0, T_{\max}]$:
if $x$ solves `IsDriftLoopSolOn L ε ω q₀ δ Tmax x` with
$|y(s)| = |x(s) - L - q(s)| \ge y_{\min} > 0$,
and $z$ solves `IsDriftRiccatiSolOn ε ω q₀ δ Tmax z` with $z(0) = (x(0) - L - q_0)^{-1}$ and
$|z(s)| \le Z_{\max}$ on $[0, T_{\max}]$, then for every $s \in [0, T_{\max}]$,
$|(x(s) - L - q(s))^{-1} - z(s)| \le
T_{\max} y_{\min}^{-2} e^{(2|\epsilon| + \delta|q_0|(y_{\min}^{-1} + Z_{\max})) T_{\max}}
\epsilon^2$. -/
theorem drift_full_loop_sub_riccati_bound (L ε ω q₀ δ Tmax y_min Zmax : ℝ)
    (hδ : 0 ≤ δ) (hTmax : 0 ≤ Tmax) (hy_min : 0 < y_min) (hZmax : 0 ≤ Zmax)
    {x z : ℝ → ℝ}
    (hx : IsDriftLoopSolOn L ε ω q₀ δ Tmax x)
    (hz : IsDriftRiccatiSolOn ε ω q₀ δ Tmax z)
    (hinit : z 0 = (x 0 - L - q₀)⁻¹)
    (hy_lo : ∀ s ∈ Set.Icc 0 Tmax, y_min ≤ |x s - L - driftSignal q₀ δ s|)
    (hz_hi : ∀ s ∈ Set.Icc 0 Tmax, |z s| ≤ Zmax) :
    ∀ s ∈ Set.Icc 0 Tmax,
      |(x s - L - driftSignal q₀ δ s)⁻¹ - z s| ≤
        Tmax * (y_min⁻¹) ^ 2 *
          Real.exp ((2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * Tmax) * ε ^ 2 := by
  let y : ℝ → ℝ := fun s ↦ x s - L - driftSignal q₀ δ s
  let z_full : ℝ → ℝ := fun s ↦ (y s)⁻¹
  let d : ℝ → ℝ := fun s ↦ z_full s - z s
  let d' : ℝ → ℝ := fun s ↦
    (2 * ε * Real.sin (ω * s) ^ 2 - δ * driftSignal q₀ δ s * (z_full s + z s)) * d s +
      ε ^ 2 * Real.sin (ω * s) ^ 3 * z_full s ^ 2
  have hy_ne : ∀ s ∈ Set.Icc 0 Tmax, y s ≠ 0 :=
    fun s hs ↦ abs_pos.mp (lt_of_lt_of_le hy_min (hy_lo s hs))
  have hy_cont : ContinuousOn y (Set.Icc 0 Tmax) :=
    (hx.continuousOn.sub continuousOn_const).sub (continuous_driftSignal q₀ δ).continuousOn
  have hd_cont : ContinuousOn d (Set.Icc 0 Tmax) :=
    (hy_cont.inv₀ hy_ne).sub hz.continuousOn
  have hd_deriv_Icc : ∀ s ∈ Set.Icc 0 Tmax, HasDerivWithinAt d (d' s) (Set.Icc 0 Tmax) s := by
    intro s hs
    have hy_deriv : HasDerivWithinAt y
        (-((y s + ε * Real.sin (ω * s)) ^ 2 * Real.sin (ω * s)) + δ * driftSignal q₀ δ s)
        (Set.Icc 0 Tmax) s := by
      have h1 := ((hx.hasDerivWithinAt s hs).sub_const L).sub
        (hasDerivAt_driftSignal q₀ δ s).hasDerivWithinAt
      convert h1 using 1; dsimp [y]; ring
    have hzf_deriv : HasDerivWithinAt z_full
        (2 * ε * Real.sin (ω * s) ^ 2 * z_full s - δ * driftSignal q₀ δ s * z_full s ^ 2 +
          Real.sin (ω * s) + ε ^ 2 * Real.sin (ω * s) ^ 3 * z_full s ^ 2)
        (Set.Icc 0 Tmax) s := by
      have hinv := hy_deriv.inv (hy_ne s hs)
      have hval : -(-((y s + ε * Real.sin (ω * s)) ^ 2 * Real.sin (ω * s)) +
            δ * driftSignal q₀ δ s) / y s ^ 2 =
          2 * ε * Real.sin (ω * s) ^ 2 * z_full s - δ * driftSignal q₀ δ s * z_full s ^ 2 +
            Real.sin (ω * s) + ε ^ 2 * Real.sin (ω * s) ^ 3 * z_full s ^ 2 := by
        have hys : y s ≠ 0 := hy_ne s hs
        dsimp [z_full]; field_simp [hys]; ring
      rwa [hval] at hinv
    have hsub := hzf_deriv.sub (hz.hasDerivWithinAt s hs)
    convert hsub using 1; dsimp [d, d']; ring
  have hd_deriv_right : ∀ s ∈ Set.Ico 0 Tmax, HasDerivWithinAt d (d' s) (Set.Ici s) s :=
    fun s hs ↦ (hd_deriv_Icc s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_Ici_of_mem_Ico hs)
  have hd0 : ‖d 0‖ ≤ 0 := by
    rw [Real.norm_eq_abs]; dsimp [d, z_full, y]; rw [driftSignal_zero, hinit, sub_self, abs_zero]
  let K : ℝ := 2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)
  let B : ℝ := ε ^ 2 * (y_min⁻¹) ^ 2
  have hK_nonneg : 0 ≤ K := by dsimp [K]; positivity
  have hB_nonneg : 0 ≤ B := by dsimp [B]; positivity
  have hbound : ∀ s ∈ Set.Ico 0 Tmax, ‖d' s‖ ≤ K * ‖d s‖ + B := fun s hs ↦ by
    have hs_cc : s ∈ Set.Icc 0 Tmax := ⟨hs.1, hs.2.le⟩
    have hzf_le : |z_full s| ≤ y_min⁻¹ := by
      dsimp [z_full]; rw [abs_inv]; exact inv_anti₀ hy_min (hy_lo s hs_cc)
    have hsin1 : |Real.sin (ω * s)| ≤ 1 := Real.abs_sin_le_one _
    have hsin2 : Real.sin (ω * s) ^ 2 ≤ 1 := by
      have := mul_le_mul hsin1 hsin1 (abs_nonneg _) zero_le_one
      rwa [← sq, sq_abs, mul_one] at this
    have hsin3 : |Real.sin (ω * s) ^ 3| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hsin1
    have hq_le : |driftSignal q₀ δ s| ≤ |q₀| := by
      rw [driftSignal_def, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-δ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      exact (mul_le_mul_of_nonneg_left hexp (abs_nonneg q₀)).trans (by rw [mul_one])
    have hcoeff_le : |2 * ε * Real.sin (ω * s) ^ 2 -
        δ * driftSignal q₀ δ s * (z_full s + z s)| ≤ K := by
      refine (abs_sub _ _).trans ?_
      have h1 : |2 * ε * Real.sin (ω * s) ^ 2| ≤ 2 * |ε| := by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two,
          abs_of_nonneg (sq_nonneg (Real.sin (ω * s)))]
        nlinarith [abs_nonneg ε]
      have h2 : |δ * driftSignal q₀ δ s * (z_full s + z s)| ≤ δ * |q₀| * (y_min⁻¹ + Zmax) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hδ]
        have hsum : |z_full s + z s| ≤ y_min⁻¹ + Zmax :=
          (abs_add_le _ _).trans (add_le_add hzf_le (hz_hi s hs_cc))
        exact mul_le_mul (mul_le_mul_of_nonneg_left hq_le hδ) hsum (abs_nonneg _) (by positivity)
      dsimp [K]; linarith
    have hrem_le : |ε ^ 2 * Real.sin (ω * s) ^ 3 * z_full s ^ 2| ≤ B := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε), abs_of_nonneg (sq_nonneg (z_full s))]
      have hsq : z_full s ^ 2 ≤ (y_min⁻¹) ^ 2 := by
        rw [← sq_abs (z_full s)]; exact pow_le_pow_left₀ (abs_nonneg _) hzf_le 2
      have h1 : ε ^ 2 * |Real.sin (ω * s) ^ 3| ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
      exact (mul_le_mul h1 hsq (sq_nonneg _) (sq_nonneg ε)).trans (by dsimp [B]; exact le_rfl)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; dsimp [d']
    refine (abs_add_le _ _).trans (add_le_add ?_ hrem_le)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hcoeff_le (abs_nonneg _)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hd_cont hd_deriv_right hd0 hbound
  intro s hs
  have h1 := hgron s hs
  rw [Real.norm_eq_abs, sub_zero] at h1
  have h2 := gronwallBound_zero_le (s := s) hK_nonneg hB_nonneg
  have h3 : B * s * Real.exp (K * s) ≤ B * Tmax * Real.exp (K * Tmax) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hs.2 hB_nonneg)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hK_nonneg))
      (Real.exp_pos _).le (mul_nonneg hB_nonneg hTmax)
  have h4 : B * Tmax * Real.exp (K * Tmax) =
      Tmax * (y_min⁻¹) ^ 2 * Real.exp (K * Tmax) * ε ^ 2 := by dsimp [B]; ring
  exact h1.trans (h2.trans (h3.trans h4.le))

/-- Quantitative $\mathcal{O}(\epsilon^2)$ error bound directly on the drift-compensated tracking
error $y_{\mathrm{full}}(s) = x(s) - L - q(s)$ versus the reciprocal Riccati solution
$(z(s))^{-1}$ on $[0, T_{\max}]$: under the hypotheses of `drift_full_loop_sub_riccati_bound`
together with $|z(s)| \ge z_{\min} > 0$ and the smallness condition
$T_{\max} y_{\min}^{-2} e^{K T_{\max}} \epsilon^2 \le z_{\min}/2$, we have
$|(x(s) - L - q(s)) - (z(s))^{-1}| \le \frac{2}{z_{\min}^2} T_{\max} y_{\min}^{-2}
e^{K T_{\max}} \epsilon^2$ for all $s \in [0, T_{\max}]$. -/
theorem drift_full_loop_y_sub_riccati_inv_bound
    (L ε ω q₀ δ Tmax y_min z_min Zmax : ℝ)
    (hδ : 0 ≤ δ) (hTmax : 0 ≤ Tmax) (hy_min : 0 < y_min) (hz_min : 0 < z_min) (hZmax : 0 ≤ Zmax)
    {x z : ℝ → ℝ}
    (hx : IsDriftLoopSolOn L ε ω q₀ δ Tmax x)
    (hz : IsDriftRiccatiSolOn ε ω q₀ δ Tmax z)
    (hinit : z 0 = (x 0 - L - q₀)⁻¹)
    (hy_lo : ∀ s ∈ Set.Icc 0 Tmax, y_min ≤ |x s - L - driftSignal q₀ δ s|)
    (hz_lo : ∀ s ∈ Set.Icc 0 Tmax, z_min ≤ |z s|)
    (hz_hi : ∀ s ∈ Set.Icc 0 Tmax, |z s| ≤ Zmax)
    (hsmall : Tmax * (y_min⁻¹) ^ 2 *
      Real.exp ((2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * Tmax) * ε ^ 2 ≤ z_min / 2) :
    ∀ s ∈ Set.Icc 0 Tmax,
      |(x s - L - driftSignal q₀ δ s) - (z s)⁻¹| ≤
        (2 / z_min ^ 2) * (Tmax * (y_min⁻¹) ^ 2 *
          Real.exp ((2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * Tmax) * ε ^ 2) := by
  intro s hs
  let Cε : ℝ := Tmax * (y_min⁻¹) ^ 2 *
    Real.exp ((2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * Tmax) * ε ^ 2
  have hdiff : |(x s - L - driftSignal q₀ δ s)⁻¹ - z s| ≤ Cε :=
    drift_full_loop_sub_riccati_bound L ε ω q₀ δ Tmax y_min Zmax hδ hTmax hy_min hZmax
      hx hz hinit hy_lo hz_hi s hs
  let ys : ℝ := x s - L - driftSignal q₀ δ s
  have hys_ne : ys ≠ 0 := abs_pos.mp (lt_of_lt_of_le hy_min (hy_lo s hs))
  have hzs_ne : z s ≠ 0 := abs_pos.mp (lt_of_lt_of_le hz_min (hz_lo s hs))
  have hzfull_lo : z_min / 2 ≤ |ys⁻¹| := by
    have h1 := abs_sub_abs_le_abs_sub (z s) ys⁻¹
    rw [abs_sub_comm] at h1
    linarith [hz_lo s hs, hdiff, (show Cε ≤ z_min / 2 from hsmall)]
  have hys_hi : |ys| ≤ 2 / z_min := by
    rw [abs_inv] at hzfull_lo
    have hinv := inv_anti₀ (half_pos hz_min) hzfull_lo
    rwa [inv_inv, inv_div] at hinv
  have hid : ys - (z s)⁻¹ = -(ys * (z s)⁻¹ * (ys⁻¹ - z s)) := by
    field_simp [hys_ne, hzs_ne]; ring
  rw [show x s - L - driftSignal q₀ δ s - (z s)⁻¹ = ys - (z s)⁻¹ by rfl, hid,
    abs_neg, abs_mul, abs_mul]
  have hprod : |ys| * |(z s)⁻¹| ≤ 2 / z_min ^ 2 := by
    have hinv_z : |(z s)⁻¹| ≤ z_min⁻¹ := by rw [abs_inv]; exact inv_anti₀ hz_min (hz_lo s hs)
    have hmul := mul_le_mul hys_hi hinv_z (abs_nonneg _) (by positivity)
    have heq : 2 / z_min * z_min⁻¹ = 2 / z_min ^ 2 := by field_simp [hz_min.ne']
    exact hmul.trans_eq heq
  exact mul_le_mul hprod hdiff (abs_nonneg _) (by positivity)

/-- Asymptotic $\mathcal{O}(\epsilon^2)$ comparison between solutions of the full drift loop ODE
and the first-order drift Riccati ODE as $\epsilon \to 0$: if $x_{\mathrm{full}}(\epsilon, \cdot)$
solves `IsDriftLoopSolOn` and $z_{\mathrm{ricc}}(\epsilon, \cdot)$ solves `IsDriftRiccatiSolOn`
with matching initial condition $z_{\mathrm{ricc}}(\epsilon, 0) =
(x_{\mathrm{full}}(\epsilon, 0) - L - q_0)^{-1}$ and uniform bounds
$|x_{\mathrm{full}}(\epsilon, s) - L - q(s)| \ge y_{\min} > 0$ and
$0 < z_{\min} \le |z_{\mathrm{ricc}}(\epsilon, s)| \le Z_{\max}$ on $[0, T_{\max}]$ for all
sufficiently small $\epsilon$, then at every $s \in [0, T_{\max}]$ both
$(x_{\mathrm{full}}(\epsilon, s) - L - q(s))^{-1} - z_{\mathrm{ricc}}(\epsilon, s)$ and
$(x_{\mathrm{full}}(\epsilon, s) - L - q(s)) - (z_{\mathrm{ricc}}(\epsilon, s))^{-1}$ are
$\mathcal{O}(\epsilon^2)$ as $\epsilon \to 0$. -/
theorem drift_full_loop_sub_riccati_isBigO_eps_sq (L ω q₀ δ Tmax y_min z_min Zmax : ℝ)
    (hδ : 0 ≤ δ) (hTmax : 0 ≤ Tmax) (hy_min : 0 < y_min) (hz_min : 0 < z_min) (hZmax : 0 ≤ Zmax)
    {x_full z_ricc : ℝ → ℝ → ℝ}
    (hloop : ∀ᶠ ε : ℝ in nhds 0,
      IsDriftLoopSolOn L ε ω q₀ δ Tmax (x_full ε) ∧
      IsDriftRiccatiSolOn ε ω q₀ δ Tmax (z_ricc ε) ∧
      z_ricc ε 0 = (x_full ε 0 - L - q₀)⁻¹ ∧
      (∀ s ∈ Set.Icc 0 Tmax, y_min ≤ |x_full ε s - L - driftSignal q₀ δ s|) ∧
      (∀ s ∈ Set.Icc 0 Tmax, z_min ≤ |z_ricc ε s| ∧ |z_ricc ε s| ≤ Zmax))
    {s : ℝ} (hs : s ∈ Set.Icc 0 Tmax) :
    (fun ε : ℝ ↦ (x_full ε s - L - driftSignal q₀ δ s)⁻¹ - z_ricc ε s) =O[nhds 0]
        (fun ε : ℝ ↦ ε ^ 2) ∧
      (fun ε : ℝ ↦ (x_full ε s - L - driftSignal q₀ δ s) - (z_ricc ε s)⁻¹) =O[nhds 0]
        (fun ε : ℝ ↦ ε ^ 2) := by
  let K₁ : ℝ := 2 + δ * |q₀| * (y_min⁻¹ + Zmax)
  let C₁ : ℝ := Tmax * (y_min⁻¹) ^ 2 * Real.exp (K₁ * Tmax)
  have hC₁_nonneg : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hε_unit : ∀ᶠ ε : ℝ in nhds 0, |ε| ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with ε hε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε; exact hε.le
  have hC_mono : ∀ ε : ℝ, |ε| ≤ 1 →
      Tmax * (y_min⁻¹) ^ 2 *
        Real.exp ((2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * Tmax) * ε ^ 2 ≤ C₁ * ε ^ 2 := by
    intro ε hε1; dsimp [C₁, K₁]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ε)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) hTmax
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound C₁ ?_
    filter_upwards [hloop, hε_unit] with ε hε hε1
    rcases hε with ⟨hx, hz, hinit, hy_lo, hz_bounds⟩
    have hz_hi : ∀ u ∈ Set.Icc 0 Tmax, |z_ricc ε u| ≤ Zmax := fun u hu ↦ (hz_bounds u hu).2
    have hbd := drift_full_loop_sub_riccati_bound L ε ω q₀ δ Tmax y_min Zmax
      hδ hTmax hy_min hZmax hx hz hinit hy_lo hz_hi s hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
    exact hbd.trans (hC_mono ε hε1)
  · refine Asymptotics.IsBigO.of_bound (2 / z_min ^ 2 * C₁) ?_
    have hsmall_ev : ∀ᶠ ε : ℝ in nhds 0, C₁ * ε ^ 2 ≤ z_min / 2 := by
      have hcont : Continuous (fun ε : ℝ ↦ C₁ * ε ^ 2) := by fun_prop
      have hlt : C₁ * (0 : ℝ) ^ 2 < z_min / 2 := by simp [half_pos hz_min]
      filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hlt] with ε hε; exact hε.le
    filter_upwards [hloop, hε_unit, hsmall_ev] with ε hε hε1 hsm
    rcases hε with ⟨hx, hz, hinit, hy_lo, hz_bounds⟩
    have hz_lo : ∀ u ∈ Set.Icc 0 Tmax, z_min ≤ |z_ricc ε u| := fun u hu ↦ (hz_bounds u hu).1
    have hz_hi : ∀ u ∈ Set.Icc 0 Tmax, |z_ricc ε u| ≤ Zmax := fun u hu ↦ (hz_bounds u hu).2
    have hbd := drift_full_loop_y_sub_riccati_inv_bound L ε ω q₀ δ Tmax y_min z_min Zmax
      hδ hTmax hy_min hz_min hZmax hx hz hinit hy_lo hz_lo hz_hi
      ((hC_mono ε hε1).trans hsm) s hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
    exact hbd.trans (by
      have := mul_le_mul_of_nonneg_left (hC_mono ε hε1)
        (by positivity : (0 : ℝ) ≤ 2 / z_min ^ 2)
      linarith)

end Papers.arxiv_2203_11696
