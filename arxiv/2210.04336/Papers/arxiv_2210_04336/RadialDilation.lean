module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostafa Hassanlou, Ebrahim Abbasi, Mehdi
   Kanani Arpatapeh, Sepideh Nasresfahani, "Product-type operators between minimal M\"{o}bius
   invariant spaces and Zygmund type spaces", arXiv:2210.04336,
   https://arxiv.org/abs/2210.04336v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2210_04336.Boundedness

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Section 3 Preliminaries: Compact Radial Dilation Operators $K_r : B_1 \toL[\mathbb{C}] B_1$

This module constructs and analyzes the radial dilation operators $K_r f(z) = f_r(z) = f(r z)$
on `MinimalMoebiusSpace` ($B_1$) used in the proof of Theorem 3.1 (`main.tex:351-380`):

* `MinimalMoebiusSpace.radDil`: contractive continuous linear operator
  $K_r : B_1 \toL[\mathbb{C}] B_1$ for $0 \le r \le 1$, with $\|K_r\| \le 1$.
* `MinimalMoebiusSpace.isCompactOperator_radDil`: for $0 \le r < 1$,
  $K_r : B_1 \toL[\mathbb{C}] B_1$ is a compact operator (`IsCompactOperator`), proved as the
  operator-norm limit of finite-rank Taylor partial-sum operators.
* `MinimalMoebiusSpace.norm_iteratedDeriv_sub_radDil_le`: uniform convergence
  $(f - K_r f)^{(k)} \to 0$ as $r \to 1^-$ on closed subdiscs
  $\overline{B}(0, R) \subset \mathbb{D}$, uniformly over $\|f\|_{B_1} \le 1$.
-/

public section

namespace Papers.arxiv_2210_04336

open Complex Metric Set Filter Topology MeasureTheory

noncomputable section

namespace MinimalMoebiusSpace

/-! ## Point Evaluation and Taylor Coefficient Functionals on $B_1$ -/

/-- Continuous point-evaluation functional `f ↦ f z` on `MinimalMoebiusSpace` ($B_1$). -/
def evalCLM (z : ℂ) : MinimalMoebiusSpace →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f z
      map_add' := fun f g ↦ add_apply f g z
      map_smul' := fun c f ↦ smul_apply c f z }
    2 (fun f ↦ f.norm_apply_le_two_mul_norm z)

@[simp]
theorem evalCLM_apply (z : ℂ) (f : MinimalMoebiusSpace) :
    evalCLM z f = f z := by rfl

/-- Continuous $n$-th Taylor coefficient functional `f ↦ (n!)⁻¹ * f^{(n)}(0)` on
`MinimalMoebiusSpace` ($B_1$). -/
def taylorCoeffCLM (n : ℕ) : MinimalMoebiusSpace →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
      map_add' := fun f g ↦ by
        have hfc : ContDiffAt ℂ n f 0 :=
          (f.analyticOnNhd 0 (mem_ball_self zero_lt_one)).contDiffAt
        have hgc : ContDiffAt ℂ n g 0 :=
          (g.analyticOnNhd 0 (mem_ball_self zero_lt_one)).contDiffAt
        change (n.factorial : ℂ)⁻¹ * iteratedDeriv n ((f : ℂ → ℂ) + (g : ℂ → ℂ)) 0 = _
        rw [iteratedDeriv_add hfc hgc, mul_add]
      map_smul' := fun c f ↦ by
        have hfc : ContDiffAt ℂ n f 0 :=
          (f.analyticOnNhd 0 (mem_ball_self zero_lt_one)).contDiffAt
        change (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun z ↦ c * f z) 0 = _
        rw [iteratedDeriv_const_mul c hfc, RingHom.id_apply, smul_eq_mul]
        ring }
    (2 * (2 : ℝ) ^ n)
    (fun f ↦ by
      have hdiff : DiffContOnCl ℂ (f : ℂ → ℂ) (ball (0 : ℂ) (1 / 2)) :=
        ⟨f.differentiableOn.mono (ball_subset_ball (by norm_num)),
          f.continuousOn.mono (closure_ball_subset_closedBall.trans
            (closedBall_subset_ball (by norm_num)))⟩
      have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
        (R := 1 / 2) (C := 2 * ‖f‖) (by norm_num) hdiff
        fun w _ ↦ f.norm_apply_le_two_mul_norm w
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
      calc
        (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n f 0‖
            ≤ (n.factorial : ℝ)⁻¹ * (n.factorial * (2 * ‖f‖) / (1 / 2 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hfac.le)
        _ = 2 * (2 : ℝ) ^ n * ‖f‖ := by
              rw [one_div, inv_pow, div_inv_eq_mul]
              field_simp [hfac.ne'])

@[simp]
theorem taylorCoeffCLM_apply (n : ℕ) (f : MinimalMoebiusSpace) :
    taylorCoeffCLM n f = (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 := by rfl

/-- Cauchy estimate for the $n$-th Taylor coefficient of $f \in B_1$ on any disc of radius
$\rho \in (0, 1)$: $|\frac{f^{(n)}(0)}{n!}| \le \frac{2 \|f\|_{B_1}}{\rho^n}$. -/
theorem norm_taylorCoeffCLM_apply_le (n : ℕ) (f : MinimalMoebiusSpace)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ‖taylorCoeffCLM n f‖ ≤ 2 * ‖f‖ / ρ ^ n := by
  have hdiff : DiffContOnCl ℂ (f : ℂ → ℂ) (ball (0 : ℂ) ρ) :=
    ⟨f.differentiableOn.mono (ball_subset_ball hρ1.le),
      f.continuousOn.mono (closure_ball_subset_closedBall.trans
        (closedBall_subset_ball hρ1))⟩
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (R := ρ) (C := 2 * ‖f‖) hρ0 hdiff fun w _ ↦ f.norm_apply_le_two_mul_norm w
  rw [taylorCoeffCLM_apply, norm_mul, norm_inv, Complex.norm_natCast]
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  calc
    (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n f 0‖
        ≤ (n.factorial : ℝ)⁻¹ * (n.factorial * (2 * ‖f‖) / ρ ^ n) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hfac.le)
    _ = 2 * ‖f‖ / ρ ^ n := by
          field_simp [hfac.ne']

/-- Operator-norm Cauchy estimate `‖taylorCoeffCLM n‖ ≤ 2 / ρ ^ n` for any $\rho \in (0, 1)$. -/
theorem norm_taylorCoeffCLM_le (n : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ‖taylorCoeffCLM n‖ ≤ 2 / ρ ^ n := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  rw [div_mul_eq_mul_div]
  exact norm_taylorCoeffCLM_apply_le n f hρ0 hρ1

/-- Every $f \in B_1$ is represented on $\mathbb{D}$ by its Taylor series at $0$. -/
theorem hasSum_taylorCoeffCLM_mul_pow (f : MinimalMoebiusSpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffCLM n f * z ^ n) (f z) :=
  (Complex.hasSum_taylorSeries_on_ball f.differentiableOn hz).congr_fun fun n ↦ by
    simp only [taylorCoeffCLM_apply, sub_zero, smul_eq_mul]
    ring

/-- Polynomial bound on the $B_1$-norm of `MinimalMoebiusSpace.monomial n`:
$\|z^n\|_{B_1} \le (n + 1)^2$ for all $n \in \mathbb{N}$. -/
theorem norm_monomial_le (n : ℕ) :
    ‖monomial n‖ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
  have hberg : ∀ k : ℕ, ‖DiskBergmanSpace.monomial 1 k‖ ≤ 1 := by
    intro k
    rw [DiskBergmanSpace.norm_eq_integral_norm, diskArea_eq_diskAreaMeasure]
    have hle : ∀ᵐ z ∂diskAreaMeasure, ‖DiskBergmanSpace.monomial 1 k z‖ ≤ (1 : ℝ) := by
      filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
      rw [DiskBergmanSpace.monomial_apply_of_mem 1 k hz, norm_pow]
      exact pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
    calc
      ∫ z, ‖DiskBergmanSpace.monomial 1 k z‖ ∂diskAreaMeasure
          ≤ ∫ _, (1 : ℝ) ∂diskAreaMeasure :=
            integral_mono_ae (DiskBergmanSpace.integrable_diskArea _).norm
              (integrable_const 1) hle
      _ = 1 := by simp [← diskArea_eq_diskAreaMeasure]
  have hdir : ∀ m : ℕ, ‖DiskDirichletSpace.monomial 1 m‖ ≤ (m + 1 : ℝ) := by
    intro m
    have hnorm : ‖DiskDirichletSpace.monomial 1 m‖ =
        ‖DiskDirichletSpace.monomial 1 m 0‖ +
          ‖(DiskDirichletSpace.monomial 1 m).derivBergman‖ := by
      simpa using DiskDirichletSpace.norm_eq (DiskDirichletSpace.monomial 1 m)
    rw [hnorm]
    cases m with
    | zero =>
      simp [DiskDirichletSpace.monomial_apply_of_mem 1 0 (mem_ball_self zero_lt_one)]
    | succ k =>
      have h0 : DiskDirichletSpace.monomial 1 (k + 1) 0 = 0 := by
        rw [DiskDirichletSpace.monomial_apply_of_mem 1 (k + 1) (mem_ball_self zero_lt_one)]
        simp
      have hd : (DiskDirichletSpace.monomial 1 (k + 1)).derivBergman =
          ((k + 1 : ℂ)) • DiskBergmanSpace.monomial 1 k := rfl
      rw [h0, norm_zero, zero_add, hd, norm_smul]
      have hnorm_cast : ‖((k + 1 : ℂ))‖ = (k + 1 : ℝ) := by
        exact_mod_cast Complex.norm_natCast (k + 1)
      rw [hnorm_cast]
      calc
        (k + 1 : ℝ) * ‖DiskBergmanSpace.monomial 1 k‖
            ≤ (k + 1 : ℝ) * 1 := mul_le_mul_of_nonneg_left (hberg k) (by positivity)
        _ ≤ ((k + 1 : ℕ) + 1 : ℝ) := by push_cast; linarith
  rw [norm_eq_add_derivDirichlet]
  cases n with
  | zero =>
    simp [monomial_apply_of_mem 0 (mem_ball_self zero_lt_one)]
  | succ m =>
    have h0 : monomial (m + 1) 0 = 0 := by
      rw [monomial_apply_of_mem (m + 1) (mem_ball_self zero_lt_one)]
      simp
    rw [h0, norm_zero, zero_add, derivDirichlet_monomial_succ, norm_smul]
    have hnorm_cast : ‖((m + 1 : ℂ))‖ = (m + 1 : ℝ) := by
      exact_mod_cast Complex.norm_natCast (m + 1)
    rw [hnorm_cast]
    calc
      (m + 1 : ℝ) * ‖DiskDirichletSpace.monomial 1 m‖
          ≤ (m + 1 : ℝ) * (m + 1 : ℝ) :=
            mul_le_mul_of_nonneg_left (hdir m) (by positivity)
      _ ≤ ((m + 1 + 1 : ℕ) : ℝ) ^ 2 := by
            push_cast
            nlinarith

/-! ## Contractive Radial Dilation Operators $K_r : B_1 \toL[\mathbb{C}] B_1$ -/

private lemma real_mul_mem_ball_of_mem_Icc {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_mul, Complex.norm_of_nonneg hr0]
  calc
    r * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hr1 (norm_nonneg z)
    _ < 1 := by simpa using hz

private lemma deriv_radDil_aux (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (f : MinimalMoebiusSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv ((ball (0 : ℂ) 1).indicator (fun w ↦ f ((r : ℂ) * w))) z =
      ((r : ℂ) • DiskDirichletSpace.radDil 1 r hr0 hr1 f.derivDirichlet) z := by
  have hev : (ball (0 : ℂ) 1).indicator (fun w ↦ f ((r : ℂ) * w)) =ᶠ[𝓝 z]
      fun w ↦ f ((r : ℂ) * w) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact indicator_of_mem hw _
  rw [hev.deriv_eq]
  have hrz : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := real_mul_mem_ball_of_mem_Icc hr0 hr1 hz
  have hf_at : HasDerivAt f (deriv f ((r : ℂ) * z)) ((r : ℂ) * z) :=
    (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hrz)).hasDerivAt
  have hmul_at : HasDerivAt (fun w : ℂ ↦ (r : ℂ) * w) (r : ℂ) z := by
    simpa using (hasDerivAt_id' z).const_mul (r : ℂ)
  have hcomp : HasDerivAt (fun w : ℂ ↦ f ((r : ℂ) * w))
      (deriv f ((r : ℂ) * z) * (r : ℂ)) z :=
    hf_at.comp z hmul_at
  rw [hcomp.deriv, f.deriv_eq_derivDirichlet hrz,
    DiskDirichletSpace.smul_apply, DiskDirichletSpace.radDil_apply_of_mem r hr0 hr1 _ hz,
    mul_comm]

/-- The radial dilation operator $K_r : B_1 \toL[\mathbb{C}] B_1$ (`main.tex:351`) mapping
$f \mapsto f_r$, where $f_r(z) = f(r z)$ on $\mathbb{D}$, for $0 \le r \le 1$. -/
def radDil (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    MinimalMoebiusSpace →L[ℂ] MinimalMoebiusSpace :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        { toFun := (ball (0 : ℂ) 1).indicator (fun z ↦ f ((r : ℂ) * z))
          differentiableOn' := by
            have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ f ((r : ℂ) * z)) (ball (0 : ℂ) 1) :=
              f.differentiableOn.comp ((differentiableOn_const _).mul differentiableOn_id)
                (fun _ hz ↦ real_mul_mem_ball_of_mem_Icc hr0 hr1 hz)
            exact hdiff.congr fun _ hz ↦ indicator_of_mem hz _
          derivDirichlet := (r : ℂ) • DiskDirichletSpace.radDil 1 r hr0 hr1 f.derivDirichlet
          deriv_eq' := fun _ hz ↦ deriv_radDil_aux r hr0 hr1 f hz
          eq_zero_of_notMem' := fun _ hz ↦ indicator_of_notMem hz _ }
      map_add' := fun f g ↦ by
        ext z hz
        change (ball (0 : ℂ) 1).indicator (fun w ↦ (f + g) ((r : ℂ) * w)) z =
          (ball (0 : ℂ) 1).indicator (fun w ↦ f ((r : ℂ) * w)) z +
            (ball (0 : ℂ) 1).indicator (fun w ↦ g ((r : ℂ) * w)) z
        simp [hz]
      map_smul' := fun c f ↦ by
        ext z hz
        change (ball (0 : ℂ) 1).indicator (fun w ↦ (c • f) ((r : ℂ) * w)) z =
          c * (ball (0 : ℂ) 1).indicator (fun w ↦ f ((r : ℂ) * w)) z
        simp [hz] }
    1
    (fun f ↦ by
      rw [one_mul]
      let F : MinimalMoebiusSpace :=
        { toFun := (ball (0 : ℂ) 1).indicator (fun z ↦ f ((r : ℂ) * z))
          differentiableOn' := by
            have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ f ((r : ℂ) * z)) (ball (0 : ℂ) 1) :=
              f.differentiableOn.comp ((differentiableOn_const _).mul differentiableOn_id)
                (fun _ hz ↦ real_mul_mem_ball_of_mem_Icc hr0 hr1 hz)
            exact hdiff.congr fun _ hz ↦ indicator_of_mem hz _
          derivDirichlet := (r : ℂ) • DiskDirichletSpace.radDil 1 r hr0 hr1 f.derivDirichlet
          deriv_eq' := fun _ hz ↦ deriv_radDil_aux r hr0 hr1 f hz
          eq_zero_of_notMem' := fun _ hz ↦ indicator_of_notMem hz _ }
      change ‖F‖ ≤ ‖f‖
      have h0 : F 0 = f 0 := by
        change (ball (0 : ℂ) 1).indicator (fun z ↦ f ((r : ℂ) * z)) 0 = f 0
        rw [indicator_of_mem (mem_ball_self zero_lt_one), mul_zero]
      have hd : ‖F.derivDirichlet‖ ≤ ‖f.derivDirichlet‖ := by
        change ‖(r : ℂ) • DiskDirichletSpace.radDil 1 r hr0 hr1 f.derivDirichlet‖ ≤
          ‖f.derivDirichlet‖
        rw [norm_smul, Complex.norm_of_nonneg hr0]
        calc
          r * ‖DiskDirichletSpace.radDil 1 r hr0 hr1 f.derivDirichlet‖
              ≤ 1 * ‖f.derivDirichlet‖ :=
                mul_le_mul hr1 (DiskDirichletSpace.norm_radDil_le r hr0 hr1 f.derivDirichlet)
                  (norm_nonneg _) zero_le_one
          _ = ‖f.derivDirichlet‖ := one_mul _
      rw [norm_eq_add_derivDirichlet F, norm_eq_add_derivDirichlet f, h0]
      linarith)

theorem radDil_def (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (f : MinimalMoebiusSpace) (z : ℂ) :
    radDil r hr0 hr1 f z =
      (ball (0 : ℂ) 1).indicator (fun w ↦ f ((r : ℂ) * w)) z := by rfl

@[simp]
theorem radDil_apply_of_mem (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (f : MinimalMoebiusSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    radDil r hr0 hr1 f z = f ((r : ℂ) * z) := by
  rw [radDil_def r hr0 hr1 f z, indicator_of_mem hz]

theorem radDil_apply_of_notMem (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (f : MinimalMoebiusSpace) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    radDil r hr0 hr1 f z = 0 := by
  rw [radDil_def r hr0 hr1 f z, indicator_of_notMem hz]

/-- Operator norm bound `‖radDil r hr0 hr1‖ ≤ 1` (`main.tex:351`). -/
theorem norm_radDil_opNorm_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ‖radDil r hr0 hr1‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Contraction bound `‖radDil r hr0 hr1 f‖ ≤ ‖f‖` on $B_1$ (`main.tex:351`). -/
theorem norm_radDil_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (f : MinimalMoebiusSpace) :
    ‖radDil r hr0 hr1 f‖ ≤ ‖f‖ := by
  calc
    ‖radDil r hr0 hr1 f‖ ≤ ‖radDil r hr0 hr1‖ * ‖f‖ :=
      ContinuousLinearMap.le_opNorm (radDil r hr0 hr1) f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (norm_radDil_opNorm_le r hr0 hr1) (norm_nonneg f)
    _ = ‖f‖ := one_mul _

private lemma differentiableOn_iteratedDeriv_ball (k : ℕ) (f : MinimalMoebiusSpace) :
    DifferentiableOn ℂ (iteratedDeriv k f) (ball (0 : ℂ) 1) := by
  induction k with
  | zero => simpa using f.differentiableOn
  | succ l ihl =>
    rw [iteratedDeriv_succ]
    exact DifferentiableOn.deriv ihl isOpen_ball

/-- $k$-th derivative formula for `radDil r hr0 hr1 f` on $\mathbb{D}$:
$(K_r f)^{(k)}(z) = r^k f^{(k)}(r z)$. -/
theorem iteratedDeriv_radDil_of_mem (k : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (f : MinimalMoebiusSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv k (radDil r hr0 hr1 f) z =
      (r : ℂ) ^ k * iteratedDeriv k f ((r : ℂ) * z) := by
  induction k generalizing z with
  | zero =>
    simp [radDil_apply_of_mem r hr0 hr1 f hz]
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : iteratedDeriv m (radDil r hr0 hr1 f) =ᶠ[𝓝 z]
        fun w ↦ (r : ℂ) ^ m * iteratedDeriv m f ((r : ℂ) * w) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact ih hw
    rw [hev.deriv_eq]
    have hrz : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := real_mul_mem_ball_of_mem_Icc hr0 hr1 hz
    have hdiff_m : DifferentiableOn ℂ (iteratedDeriv m f) (ball (0 : ℂ) 1) :=
      differentiableOn_iteratedDeriv_ball m f
    have hfm_at : HasDerivAt (iteratedDeriv m f) (deriv (iteratedDeriv m f) ((r : ℂ) * z))
        ((r : ℂ) * z) :=
      (hdiff_m.differentiableAt (isOpen_ball.mem_nhds hrz)).hasDerivAt
    have hmul_at : HasDerivAt (fun w : ℂ ↦ (r : ℂ) * w) (r : ℂ) z := by
      simpa using (hasDerivAt_id' z).const_mul (r : ℂ)
    have hcomp : HasDerivAt (fun w : ℂ ↦ (r : ℂ) ^ m * iteratedDeriv m f ((r : ℂ) * w))
        ((r : ℂ) ^ m * (deriv (iteratedDeriv m f) ((r : ℂ) * z) * (r : ℂ))) z :=
      (hfm_at.comp z hmul_at).const_mul ((r : ℂ) ^ m)
    rw [hcomp.deriv, pow_succ]
    ring

/-! ## Compactness of $K_r : B_1 \toL[\mathbb{C}] B_1$ for $0 \le r < 1$ (`main.tex:351`) -/

/-- The $n$-th rank-1 Taylor term of $K_r$:
$T_{n, r}(f) = \left(r^n \frac{f^{(n)}(0)}{n!}\right) z^n \in B_1$. -/
def radDilTaylorTerm (r : ℝ) (n : ℕ) : MinimalMoebiusSpace →L[ℂ] MinimalMoebiusSpace :=
  (((r : ℂ) ^ n) • taylorCoeffCLM n).smulRight (monomial n)

@[simp]
theorem radDilTaylorTerm_apply (r : ℝ) (n : ℕ) (f : MinimalMoebiusSpace) :
    radDilTaylorTerm r n f = ((r : ℂ) ^ n * taylorCoeffCLM n f) • monomial n := by rfl

/-- Every rank-1 Taylor term `radDilTaylorTerm r n` is a compact operator on $B_1$. -/
theorem isCompactOperator_radDilTaylorTerm (r : ℝ) (n : ℕ) :
    IsCompactOperator (radDilTaylorTerm r n) := by
  have h1 : IsCompactOperator (((r : ℂ) ^ n) • taylorCoeffCLM n) :=
    isCompactOperator_of_locallyCompactSpace_dom (((r : ℂ) ^ n) • taylorCoeffCLM n)
  have heq : radDilTaylorTerm r n =
      ((1 : ℂ →L[ℂ] ℂ).smulRight (monomial n)).comp (((r : ℂ) ^ n) • taylorCoeffCLM n) := by
    ext f z _
    rfl
  rw [heq]
  exact h1.clm_comp ((1 : ℂ →L[ℂ] ℂ).smulRight (monomial n))

/-- Operator-norm bound on `radDilTaylorTerm r n` for $r \ge 0$ and $\rho \in (0, 1)$:
$\|T_{n, r}\| \le 2 (n + 1)^2 (r / \rho)^n$. -/
theorem norm_radDilTaylorTerm_le {r ρ : ℝ} (hr0 : 0 ≤ r) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) :
    ‖radDilTaylorTerm r n‖ ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * (r / ρ) ^ n := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  rw [radDilTaylorTerm_apply, norm_smul, norm_mul, norm_pow, Complex.norm_of_nonneg hr0]
  calc
    r ^ n * ‖taylorCoeffCLM n f‖ * ‖monomial n‖
        ≤ r ^ n * (2 * ‖f‖ / ρ ^ n) * ((n + 1 : ℕ) : ℝ) ^ 2 :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (norm_taylorCoeffCLM_apply_le n f hρ0 hρ1) (by positivity))
            (norm_monomial_le n) (norm_nonneg _) (by positivity)
    _ = 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * (r / ρ) ^ n * ‖f‖ := by
          rw [div_pow]
          ring

/-- For $0 \le r < 1$, the series $\sum_{n=0}^\infty \|T_{n, r}\|$ of operator norms is summable. -/
theorem summable_norm_radDilTaylorTerm {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖radDilTaylorTerm r n‖) := by
  let ρ : ℝ := (1 + r) / 2
  have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hq0 : 0 ≤ r / ρ := div_nonneg hr0 hρ0.le
  have hq1 : r / ρ < 1 := by
    rw [div_lt_one hρ0]
    dsimp only [ρ]
    linarith
  have hq_norm : ‖r / ρ‖ < 1 := by
    rw [Real.norm_of_nonneg hq0]
    exact hq1
  have hs0 : Summable (fun n : ℕ ↦ (r / ρ) ^ n) :=
    summable_geometric_of_lt_one hq0 hq1
  have hs1 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 1 * (r / ρ) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm
  have hs2 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * (r / ρ) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hq_norm
  have hdom : Summable (fun n : ℕ ↦ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * (r / ρ) ^ n) := by
    have heq : (fun n : ℕ ↦ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * (r / ρ) ^ n) =
        fun n : ℕ ↦ (2 : ℝ) * ((n : ℝ) ^ 2 * (r / ρ) ^ n) +
          (4 : ℝ) * ((n : ℝ) ^ 1 * (r / ρ) ^ n) + (2 : ℝ) * (r / ρ) ^ n := by
      ext n
      push_cast
      ring
    rw [heq]
    exact ((hs2.mul_left (2 : ℝ)).add (hs1.mul_left (4 : ℝ))).add (hs0.mul_left (2 : ℝ))
  exact Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _)
    (fun n ↦ norm_radDilTaylorTerm_le hr0 hρ0 hρ1 n) hdom

/-- For $0 \le r < 1$, the radial dilation operator $K_r : B_1 \toL[\mathbb{C}] B_1$ equals the
operator-norm convergent series $\sum_{n=0}^\infty T_{n, r}$ of rank-1 Taylor terms. -/
theorem hasSum_radDilTaylorTerm {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (radDilTaylorTerm r) (radDil r hr0 hr1.le) := by
  have hsum : Summable (radDilTaylorTerm r) :=
    (summable_norm_radDilTaylorTerm hr0 hr1).of_norm
  have htsum_eq : (∑' n : ℕ, radDilTaylorTerm r n) = radDil r hr0 hr1.le := by
    ext f z hz
    have happ : HasSum (fun n : ℕ ↦ radDilTaylorTerm r n f)
        ((∑' n : ℕ, radDilTaylorTerm r n) f) :=
      hsum.hasSum.map (ContinuousLinearMap.apply ℂ MinimalMoebiusSpace f)
        (ContinuousLinearMap.apply ℂ MinimalMoebiusSpace f).continuous
    have heval : HasSum (fun n : ℕ ↦ radDilTaylorTerm r n f z)
        ((∑' n : ℕ, radDilTaylorTerm r n) f z) :=
      happ.map (evalCLM z) (evalCLM z).continuous
    have hrz : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := real_mul_mem_ball_of_mem_Icc hr0 hr1.le hz
    have htaylor : HasSum (fun n : ℕ ↦ radDilTaylorTerm r n f z)
        (radDil r hr0 hr1.le f z) := by
      rw [radDil_apply_of_mem r hr0 hr1.le f hz]
      refine (f.hasSum_taylorCoeffCLM_mul_pow hrz).congr_fun fun n ↦ ?_
      rw [radDilTaylorTerm_apply, smul_apply, monomial_apply_of_mem n hz, mul_pow]
      ring
    exact heval.unique htaylor
  rw [← htsum_eq]
  exact hsum.hasSum

/-- For $0 \le r < 1$, the radial dilation operator $K_r : B_1 \toL[\mathbb{C}] B_1$ is a
compact operator (`main.tex:351`). -/
theorem isCompactOperator_radDil {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsCompactOperator (radDil r hr0 hr1.le) := by
  have hlim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, radDilTaylorTerm r n)
      atTop (𝓝 (radDil r hr0 hr1.le)) :=
    (hasSum_radDilTaylorTerm hr0 hr1).tendsto_sum_nat
  refine isCompactOperator_of_tendsto hlim ?_
  refine Eventually.of_forall fun N ↦ ?_
  induction N with
  | zero =>
    simpa using isCompactOperator_zero
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact ih.add (isCompactOperator_radDilTaylorTerm r m)

/-! ## Quantitative Uniform Derivative Approximation on Compact Subsets of $\mathbb{D}$ -/

/-- Explicit Lipschitz constant for $(f - K_r f)^{(k)}$ on
$\overline{B}(0, R) \subset \mathbb{D}$. -/
def radDilApproxConst (k : ℕ) (R : ℝ) : ℝ :=
  lemma21Const (k + 1) / (1 - R ^ 2) ^ (k + 1) +
    ((k + 1 : ℕ) : ℝ) * lemma21Const k / (1 - R ^ 2) ^ k

theorem radDilApproxConst_pos (k : ℕ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    0 < radDilApproxConst k R := by
  have h1R_pos : 0 < 1 - R ^ 2 := by nlinarith
  dsimp only [radDilApproxConst]
  have h1 : 0 < lemma21Const (k + 1) / (1 - R ^ 2) ^ (k + 1) :=
    div_pos (lemma21Const_pos (k + 1)) (pow_pos h1R_pos (k + 1))
  have h2 : 0 ≤ ((k + 1 : ℕ) : ℝ) * lemma21Const k / (1 - R ^ 2) ^ k :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (lemma21Const_pos k).le)
      (pow_nonneg h1R_pos.le k)
  linarith

private lemma one_sub_pow_le_succ_mul_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ) :
    1 - r ^ k ≤ ((k + 1 : ℕ) : ℝ) * (1 - r) := by
  induction k with
  | zero =>
    simp
    linarith
  | succ m ih =>
    have h1 : 1 - r ^ (m + 1) = (1 - r) + r * (1 - r ^ m) := by
      rw [pow_succ']
      ring
    have h2 : r * (1 - r ^ m) ≤ 1 * (((m + 1 : ℕ) : ℝ) * (1 - r)) :=
      mul_le_mul hr1 ih (sub_nonneg.mpr (pow_le_one₀ hr0 hr1)) zero_le_one
    push_cast at ih h2 ⊢
    linarith

/-- Uniform convergence $(f - K_r f)^{(k)} \to 0$ on $\overline{B}(0, R) \subset \mathbb{D}$ as
$r \to 1^-$, uniformly in $\|f\|_{B_1}$ (`main.tex:377`):
$\|(f - K_r f)^{(k)}(w)\| \le \mathrm{radDilApproxConst}(k, R) (1 - r) \|f\|_{B_1}$ for all
$w \in \overline{B}(0, R)$ and $0 \le r \le 1$. -/
theorem norm_iteratedDeriv_sub_radDil_le (k : ℕ) {R r : ℝ}
    (hR0 : 0 ≤ R) (hR1 : R < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (f : MinimalMoebiusSpace) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) R) :
    ‖iteratedDeriv k (f - radDil r hr0 hr1 f : MinimalMoebiusSpace) w‖ ≤
      radDilApproxConst k R * (1 - r) * ‖f‖ := by
  have h1R_pos : 0 < 1 - R ^ 2 := by nlinarith
  have hw_ball : w ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hR1 hw
  have hw_norm : ‖w‖ ≤ R := mem_closedBall_zero_iff.mp hw
  have hrw : (r : ℂ) * w ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hr0]
    calc
      r * ‖w‖ ≤ 1 * R := mul_le_mul hr1 hw_norm (norm_nonneg w) zero_le_one
      _ = R := one_mul R
  have hsub_deriv : iteratedDeriv k (f - radDil r hr0 hr1 f : MinimalMoebiusSpace) w =
      (iteratedDeriv k f w - iteratedDeriv k f ((r : ℂ) * w)) +
        (1 - (r : ℂ) ^ k) * iteratedDeriv k f ((r : ℂ) * w) := by
    have hfc : ContDiffAt ℂ k (f : ℂ → ℂ) w := (f.analyticOnNhd w hw_ball).contDiffAt
    have hrc : ContDiffAt ℂ k (radDil r hr0 hr1 f : ℂ → ℂ) w :=
      ((radDil r hr0 hr1 f).analyticOnNhd w hw_ball).contDiffAt
    change iteratedDeriv k ((f : ℂ → ℂ) - (radDil r hr0 hr1 f : ℂ → ℂ)) w = _
    rw [iteratedDeriv_sub hfc hrc, iteratedDeriv_radDil_of_mem k r hr0 hr1 f hw_ball]
    ring
  have hbound_on_R : ∀ (n : ℕ) {u : ℂ}, u ∈ closedBall (0 : ℂ) R →
      ‖iteratedDeriv n f u‖ ≤ lemma21Const n * ‖f‖ / (1 - R ^ 2) ^ n := by
    intro n u hu
    have hu_ball : u ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hR1 hu
    have hu_norm : ‖u‖ ≤ R := mem_closedBall_zero_iff.mp hu
    have h1u : 1 - R ^ 2 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
    have hpow : (1 - R ^ 2) ^ n ≤ (1 - ‖u‖ ^ 2) ^ n :=
      pow_le_pow_left₀ h1R_pos.le h1u n
    refine (norm_iteratedDeriv_le_div_one_sub_norm_sq_pow n f hu_ball).trans ?_
    exact div_le_div_of_nonneg_left (mul_nonneg (lemma21Const_pos n).le (norm_nonneg f))
      (pow_pos h1R_pos n) hpow
  have hball : DifferentiableOn ℂ (iteratedDeriv k f) (ball (0 : ℂ) 1) :=
    differentiableOn_iteratedDeriv_ball k f
  have hmvt : ‖iteratedDeriv k f w - iteratedDeriv k f ((r : ℂ) * w)‖ ≤
      (lemma21Const (k + 1) * ‖f‖ / (1 - R ^ 2) ^ (k + 1)) * ‖w - (r : ℂ) * w‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le
      (fun u hu ↦ hball.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball hR1 hu)))
      (fun u hu ↦ ?_) (convex_closedBall (0 : ℂ) R) hrw hw
    rw [← iteratedDeriv_succ]
    exact hbound_on_R (k + 1) hu
  have hdist_le : ‖w - (r : ℂ) * w‖ ≤ 1 - r := by
    have h1 : w - (r : ℂ) * w = ((1 - r : ℝ) : ℂ) * w := by push_cast; ring
    rw [h1, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hr1)]
    calc
      (1 - r) * ‖w‖ ≤ (1 - r) * 1 :=
        mul_le_mul_of_nonneg_left (hw_norm.trans hR1.le) (sub_nonneg.mpr hr1)
      _ = 1 - r := mul_one _
  have hcoeff_nonneg : 0 ≤ lemma21Const (k + 1) * ‖f‖ / (1 - R ^ 2) ^ (k + 1) :=
    div_nonneg (mul_nonneg (lemma21Const_pos (k + 1)).le (norm_nonneg f))
      (pow_nonneg h1R_pos.le (k + 1))
  have hterm1 : ‖iteratedDeriv k f w - iteratedDeriv k f ((r : ℂ) * w)‖ ≤
      (lemma21Const (k + 1) / (1 - R ^ 2) ^ (k + 1)) * (1 - r) * ‖f‖ := by
    calc
      ‖iteratedDeriv k f w - iteratedDeriv k f ((r : ℂ) * w)‖
          ≤ (lemma21Const (k + 1) * ‖f‖ / (1 - R ^ 2) ^ (k + 1)) * ‖w - (r : ℂ) * w‖ := hmvt
      _ ≤ (lemma21Const (k + 1) * ‖f‖ / (1 - R ^ 2) ^ (k + 1)) * (1 - r) :=
            mul_le_mul_of_nonneg_left hdist_le hcoeff_nonneg
      _ = (lemma21Const (k + 1) / (1 - R ^ 2) ^ (k + 1)) * (1 - r) * ‖f‖ := by ring
  have hterm2 : ‖(1 - (r : ℂ) ^ k) * iteratedDeriv k f ((r : ℂ) * w)‖ ≤
      (((k + 1 : ℕ) : ℝ) * lemma21Const k / (1 - R ^ 2) ^ k) * (1 - r) * ‖f‖ := by
    have h1rk : ‖(1 : ℂ) - (r : ℂ) ^ k‖ = 1 - r ^ k := by
      have hcast : (1 : ℂ) - (r : ℂ) ^ k = ((1 - r ^ k : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hr0 hr1))]
    rw [norm_mul, h1rk]
    calc
      (1 - r ^ k) * ‖iteratedDeriv k f ((r : ℂ) * w)‖
          ≤ (((k + 1 : ℕ) : ℝ) * (1 - r)) *
              (lemma21Const k * ‖f‖ / (1 - R ^ 2) ^ k) :=
            mul_le_mul (one_sub_pow_le_succ_mul_one_sub hr0 hr1 k)
              (hbound_on_R k hrw) (norm_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hr1))
      _ = (((k + 1 : ℕ) : ℝ) * lemma21Const k / (1 - R ^ 2) ^ k) * (1 - r) * ‖f‖ := by ring
  rw [hsub_deriv]
  calc
    ‖(iteratedDeriv k f w - iteratedDeriv k f ((r : ℂ) * w)) +
        (1 - (r : ℂ) ^ k) * iteratedDeriv k f ((r : ℂ) * w)‖
        ≤ ‖iteratedDeriv k f w - iteratedDeriv k f ((r : ℂ) * w)‖ +
            ‖(1 - (r : ℂ) ^ k) * iteratedDeriv k f ((r : ℂ) * w)‖ := norm_add_le _ _
    _ ≤ (lemma21Const (k + 1) / (1 - R ^ 2) ^ (k + 1)) * (1 - r) * ‖f‖ +
          (((k + 1 : ℕ) : ℝ) * lemma21Const k / (1 - R ^ 2) ^ k) * (1 - r) * ‖f‖ :=
        add_le_add hterm1 hterm2
    _ = radDilApproxConst k R * (1 - r) * ‖f‖ := by
        dsimp only [radDilApproxConst]
        ring

end MinimalMoebiusSpace

end

end Papers.arxiv_2210_04336
