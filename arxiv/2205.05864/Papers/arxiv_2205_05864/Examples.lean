module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Zhang, Jiyuan Zhang, Zhi-zhong Sun,
   "Optimal convergence rate of the explicit Euler method for convection-diffusion equations II:
   high dimensional cases", arXiv:2205.05864v1, https://arxiv.org/abs/2205.05864. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2205_05864.Convergence2D
public import Papers.arxiv_2205_05864.Neumann2D
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Section 6: Analytical PDE/Flux Witnesses and Joint Non-Vacuity (Examples 1--6)

This module formalizes exact analytical solutions, smooth source/convection/flux functions,
admissible optimal `r_x = r_y = 1/6` grids, and joint non-vacuity theorems for Examples 1--6 of
Section 6 of `arXiv:2205.05864v1` under standard Lean axioms:

* **Example 1**: 2D pure diffusion exact solution
  `u(x, y, t) = exp((x + y) / 2 - t)` and Table 1 optimal grids (`a = 4, b = 1` and
  `a = 1, b = 1/10000`), witnessing `convergence_2D_pureDiff`.
* **Example 2**: 2D constant-convection exact solution
  `u(x, y, t) = exp(x + y - t)` and Table 2 optimal grids (`c₀ = -10, d₀ = 20` and
  `c₀ = -1, d₀ = 2`), witnessing `thm1_apriori_estimate_2D_constConv` and
  `thm2_convergence_2D_constConv`.
* **Example 3**: Homogeneous 2D variable-coefficient convection (`f = 0`,
  `α = 0`, `c(x, y) = sin(x + y)`, `d(x, y) = cos(x + y)`, `φ(x, y) = exp(-x^2 - y^2)` on
  `(-5, 5)^2 × (0, 1]`), discrete `\eqref{2Deqn1}` solvability, optimal `r = 1/6` Table 3a/3b
  refinement families across Cases I--IV, and uniform `localTruncErr2D_order4` consistency for any
  `C^{6,6,4}` PDE solution.
* **Example 4**: Semilinear Fisher and Chafee-Infante exact traveling-wave
  solutions, witnessing `nonlinearLocalTruncErr2D_order4` and
  `neumann_{left,right,bottom,top}_order4_bound`.
* **Example 5**: 2D viscous Burgers' Cole-Hopf exact solution (`μ > 0`, Cases I
  and II) with open-domain regularity `MemC664` and `SatisfiesNonlinearPDE2D`.
* **Example 6**: Nonlinear polynomial and S-shape two-phase porous-media fluxes
  (`example6FluxF1`, `example6FluxG1`, `example6FluxF2`, `example6FluxG2`).

## Source correspondence

* `Optimal_convergence_rate_high_dimension.tex`, Section 6 (lines 722--1329), `arXiv:2205.05864v1`.
-/

public section

namespace Papers.arxiv_2205_05864

open Set Filter
open scoped Topology ContDiff

/-! ### Private Smoothness, Derivative, and Grid Trajectory Helpers -/

private lemma dw_Icc {a b x v : ℝ} {g : ℝ → ℝ} (hab : a < b) (hx : x ∈ Icc a b)
    (hg : HasDerivAt g v x) : derivWithin g (Icc a b) x = v :=
  hg.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)

private lemma mem_unit_Icc_of_rect {x y t : ℝ} (hxy : (x, y) ∈ rectDomain2D 0 1 0 1)
    (ht : t ∈ Ioc 0 1) : x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) 1 := by
  rcases mem_rectDomain2D_iff.mp hxy with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  exact ⟨⟨hx1.le, hx2.le⟩, ⟨hy1.le, hy2.le⟩, ⟨ht.1.le, ht.2⟩⟩

private lemma memSmooth2D_of_contDiffOn_open {L₁ R₁ L₂ R₂ T : ℝ} (px py pt : ℕ)
    {u : (ℝ × ℝ) → ℝ → ℝ} {S : Set ((ℝ × ℝ) × ℝ)}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hS : IsOpen S) (hsub : closedCylinder2D L₁ R₁ L₂ R₂ T ⊆ S)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) S) : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u := by
  have hstep : ∀ (F : ((ℝ × ℝ) × ℝ) → ℝ) (a b s₀ : ℝ) (g : ℝ → (ℝ × ℝ) × ℝ)
      (v : (ℝ × ℝ) × ℝ) (w : ℝ → ℝ), a < b → s₀ ∈ Icc a b → ContDiffOn ℝ ∞ F S →
      g s₀ ∈ S → EqOn w (F ∘ g) (Icc a b) → HasDerivAt g v s₀ →
      derivWithin w (Icc a b) s₀ = fderivWithin ℝ F S (g s₀) v :=
    fun F a b s₀ g v w hab hs₀ hF hgS hEq hg ↦ by
      rw [derivWithin_congr hEq (hEq hs₀), fderivWithin_of_isOpen hS hgS]
      have hFd : DifferentiableAt ℝ F (g s₀) :=
        (hF.differentiableOn (by simp)).differentiableAt (hS.mem_nhds hgS)
      exact (hFd.hasFDerivAt.comp_hasDerivAt s₀ hg |>.hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Icc hab s₀ hs₀)
  have hex : ∀ ds : List Coord2D, ∃ F : ((ℝ × ℝ) × ℝ) → ℝ, ContDiffOn ℝ ∞ F S ∧
      EqOn (Function.uncurry (wordDeriv2D L₁ R₁ L₂ R₂ T ds u)) F
        (closedCylinder2D L₁ R₁ L₂ R₂ T) := by
    intro ds; induction ds with
    | nil => exact ⟨Function.uncurry u, hu, fun _ _ ↦ by simp [wordDeriv2D_nil]⟩
    | cons d ds ih =>
      obtain ⟨F, hF, hEq⟩ := ih
      have hFc : ∀ v, ContDiffOn ℝ ∞ (fun q ↦ fderivWithin ℝ F S q v) S := fun v ↦
        (hF.fderivWithin hS.uniqueDiffOn (m := ∞) (by simp)).clm_apply contDiffOn_const
      cases d with
      | x =>
        refine ⟨_, hFc ((1, 0), 0), fun ⟨⟨x, y⟩, t⟩ hq ↦ ?_⟩
        have hqS : ((x, y), t) ∈ S := hsub hq
        rcases mem_closedCylinder2D_iff.mp hq with ⟨⟨hx, hy⟩, ht⟩
        simpa only [Function.uncurry, wordDeriv2D_cons_x, pderivX_apply] using
          hstep F L₁ R₁ x (fun s ↦ ((s, y), t)) ((1, 0), 0) _ h₁ hx hF hqS
            (fun s hs ↦ hEq (mem_closedCylinder2D_iff.mpr ⟨⟨hs, hy⟩, ht⟩))
            (((hasDerivAt_id x).prodMk (hasDerivAt_const x y)).prodMk (hasDerivAt_const x t))
      | y =>
        refine ⟨_, hFc ((0, 1), 0), fun ⟨⟨x, y⟩, t⟩ hq ↦ ?_⟩
        have hqS : ((x, y), t) ∈ S := hsub hq
        rcases mem_closedCylinder2D_iff.mp hq with ⟨⟨hx, hy⟩, ht⟩
        simpa only [Function.uncurry, wordDeriv2D_cons_y, pderivY_apply] using
          hstep F L₂ R₂ y (fun s ↦ ((x, s), t)) ((0, 1), 0) _ h₂ hy hF hqS
            (fun s hs ↦ hEq (mem_closedCylinder2D_iff.mpr ⟨⟨hx, hs⟩, ht⟩))
            (((hasDerivAt_const y x).prodMk (hasDerivAt_id y)).prodMk (hasDerivAt_const y t))
      | t =>
        refine ⟨_, hFc ((0, 0), 1), fun ⟨⟨x, y⟩, t⟩ hq ↦ ?_⟩
        have hqS : ((x, y), t) ∈ S := hsub hq
        rcases mem_closedCylinder2D_iff.mp hq with ⟨⟨hx, hy⟩, ht⟩
        simpa only [Function.uncurry, wordDeriv2D_cons_t, pderivT_apply] using
          hstep F 0 T t (fun s ↦ ((x, y), s)) ((0, 0), 1) _ hT ht hF hqS
            (fun s hs ↦ hEq (mem_closedCylinder2D_iff.mpr ⟨⟨hx, hy⟩, hs⟩))
            ((hasDerivAt_const t (x, y)).prodMk (hasDerivAt_id t))
  rw [memSmooth2D_def]; intro ds _ _ _; obtain ⟨F, hF, hEq⟩ := hex ds
  have hFd : DifferentiableOn ℝ F S := hF.differentiableOn (by simp)
  refine ⟨(hF.continuousOn.mono hsub).congr hEq, ?_, ?_, ?_⟩
  · intro _ y hy t ht
    have hcomp : DifferentiableOn ℝ (fun x ↦ F ((x, y), t)) (Icc L₁ R₁) :=
      hFd.comp ((differentiable_id.prodMk (differentiable_const y)).prodMk
        (differentiable_const t)).differentiableOn
        fun x hx ↦ hsub (mem_closedCylinder2D_iff.mpr ⟨⟨hx, hy⟩, ht⟩)
    exact hcomp.congr fun x hx ↦ @hEq ((x, y), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hx, hy⟩, ht⟩)
  · intro _ x hx t ht
    have hcomp : DifferentiableOn ℝ (fun y ↦ F ((x, y), t)) (Icc L₂ R₂) :=
      hFd.comp (((differentiable_const x).prodMk differentiable_id).prodMk
        (differentiable_const t)).differentiableOn
        fun y hy ↦ hsub (mem_closedCylinder2D_iff.mpr ⟨⟨hx, hy⟩, ht⟩)
    exact hcomp.congr fun y hy ↦ @hEq ((x, y), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hx, hy⟩, ht⟩)
  · intro _ x hx y hy
    have hcomp : DifferentiableOn ℝ (fun t ↦ F ((x, y), t)) (Icc 0 T) :=
      hFd.comp ((differentiable_const (x, y)).prodMk differentiable_id).differentiableOn
        fun t ht ↦ hsub (mem_closedCylinder2D_iff.mpr ⟨⟨hx, hy⟩, ht⟩)
    exact hcomp.congr fun t ht ↦ @hEq ((x, y), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hx, hy⟩, ht⟩)

private lemma hasDerivAt_exp_linear (cx cy ct x y t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (cx * s + cy * y + ct * t))
      (cx * Real.exp (cx * x + cy * y + ct * t)) x := by
  have h1 : HasDerivAt (fun s ↦ cx * s + cy * y + ct * t) cx x := by
    simpa using ((hasDerivAt_id x).const_mul cx |>.add_const (cy * y)).add_const (ct * t)
  simpa [mul_comm] using h1.exp

private lemma wordDeriv2D_exp_linear {L₁ R₁ L₂ R₂ T : ℝ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T) (cx cy ct : ℝ) (ds : List Coord2D) :
    ∀ q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T,
      wordDeriv2D L₁ R₁ L₂ R₂ T ds (fun xy t ↦ Real.exp (cx * xy.1 + cy * xy.2 + ct * t)) q.1 q.2 =
        cx ^ ds.count .x * cy ^ ds.count .y * ct ^ ds.count .t *
          Real.exp (cx * q.1.1 + cy * q.1.2 + ct * q.2) := by
  induction ds with
  | nil => intro q _; simp
  | cons d ds ih =>
    rintro ⟨⟨x, y⟩, t⟩ hq
    rcases mem_closedCylinder2D_iff.mp hq with ⟨⟨hx, hy⟩, ht⟩
    set K := cx ^ ds.count .x * cy ^ ds.count .y * ct ^ ds.count .t
    cases d with
    | x =>
      simp only [wordDeriv2D_cons_x, pderivX_apply]
      have hcongr : EqOn (fun s ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds
          (fun xy t ↦ Real.exp (cx * xy.1 + cy * xy.2 + ct * t)) (s, y) t)
          (fun s ↦ K * Real.exp (cx * s + cy * y + ct * t)) (Icc L₁ R₁) :=
        fun s hs ↦ ih ((s, y), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hs, hy⟩, ht⟩)
      rw [derivWithin_congr hcongr (hcongr hx),
        dw_Icc h₁ hx ((hasDerivAt_exp_linear cx cy ct x y t).const_mul K)]
      simp only [K, List.count_cons, beq_iff_eq, ↓reduceIte, reduceCtorEq, pow_succ]; ring
    | y =>
      simp only [wordDeriv2D_cons_y, pderivY_apply]
      have hcongr : EqOn (fun s ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds
          (fun xy t ↦ Real.exp (cx * xy.1 + cy * xy.2 + ct * t)) (x, s) t)
          (fun s ↦ K * Real.exp (cx * x + cy * s + ct * t)) (Icc L₂ R₂) :=
        fun s hs ↦ ih ((x, s), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hx, hs⟩, ht⟩)
      rw [derivWithin_congr hcongr (hcongr hy)]
      have h1 : HasDerivAt (fun s ↦ cx * x + cy * s + ct * t) cy y := by
        simpa using (((hasDerivAt_id y).const_mul cy).const_add (cx * x)).add_const (ct * t)
      rw [dw_Icc h₂ hy (h1.exp.const_mul K)]
      simp only [K, List.count_cons, beq_iff_eq, ↓reduceIte, reduceCtorEq, pow_succ]; ring
    | t =>
      simp only [wordDeriv2D_cons_t, pderivT_apply]
      have hcongr : EqOn (fun s ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds
          (fun xy t ↦ Real.exp (cx * xy.1 + cy * xy.2 + ct * t)) (x, y) s)
          (fun s ↦ K * Real.exp (cx * x + cy * y + ct * s)) (Icc 0 T) :=
        fun s hs ↦ ih ((x, y), s) (mem_closedCylinder2D_iff.mpr ⟨⟨hx, hy⟩, hs⟩)
      rw [derivWithin_congr hcongr (hcongr ht)]
      have h1 : HasDerivAt (fun s ↦ cx * x + cy * y + ct * s) ct t := by
        simpa using ((hasDerivAt_id t).const_mul ct).const_add (cx * x + cy * y)
      rw [dw_Icc hT ht (h1.exp.const_mul K)]
      simp only [K, List.count_cons, beq_iff_eq, ↓reduceIte, reduceCtorEq, pow_succ]; ring

/-- Explicit forward time-marching discrete grid trajectory for 2D IBVP schemes. -/
noncomputable def explicitGridTraj2D (L₁ R₁ L₂ R₂ T : ℝ)
    (φ : (ℝ × ℝ) → ℝ) (α : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n : ℕ)
    (rhs : ℕ → (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ) : ℕ → ℤ × ℤ → ℝ
  | 0 => fun ij ↦ φ (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij)
  | k + 1 => fun ij ↦
      if ij ∈ omega2D m₁ m₂ then
        explicitGridTraj2D L₁ R₁ L₂ R₂ T φ α m₁ m₂ n rhs k ij +
          tauStep T n * rhs k (explicitGridTraj2D L₁ R₁ L₂ R₂ T φ α m₁ m₂ n rhs k) ij
      else
        α (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij) (gridTime T n (k + 1))

@[simp]
theorem explicitGridTraj2D_zero (L₁ R₁ L₂ R₂ T : ℝ)
    (φ : (ℝ × ℝ) → ℝ) (α : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n : ℕ)
    (rhs : ℕ → (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    explicitGridTraj2D L₁ R₁ L₂ R₂ T φ α m₁ m₂ n rhs 0 ij =
      φ (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij) := by rfl

@[simp]
theorem explicitGridTraj2D_succ (L₁ R₁ L₂ R₂ T : ℝ)
    (φ : (ℝ × ℝ) → ℝ) (α : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n : ℕ)
    (rhs : ℕ → (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ) (k : ℕ) (ij : ℤ × ℤ) :
    explicitGridTraj2D L₁ R₁ L₂ R₂ T φ α m₁ m₂ n rhs (k + 1) ij =
      if ij ∈ omega2D m₁ m₂ then
        explicitGridTraj2D L₁ R₁ L₂ R₂ T φ α m₁ m₂ n rhs k ij +
          tauStep T n * rhs k (explicitGridTraj2D L₁ R₁ L₂ R₂ T φ α m₁ m₂ n rhs k) ij
      else
        α (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij) (gridTime T n (k + 1)) := by rfl

private lemma explicitGridTraj2D_isGridIBVP2DSol {L₁ R₁ L₂ R₂ T : ℝ} (hT : 0 < T)
    (φ : (ℝ × ℝ) → ℝ) (α : (ℝ × ℝ) → ℝ → ℝ) {m₁ m₂ n : ℕ} (hn : 0 < n)
    (rhs : ℕ → (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ) :
    IsGridIBVP2DSol L₁ R₁ L₂ R₂ T φ α m₁ m₂ n rhs
      (explicitGridTraj2D L₁ R₁ L₂ R₂ T φ α m₁ m₂ n rhs) := by
  have hτ : tauStep T n ≠ 0 := (tauStep_pos hT hn).ne'
  rw [isGridIBVP2DSol_def]
  refine ⟨fun k _ ij hij ↦ ?_, fun ij _ ↦ rfl, fun k hk1 _ ij hij ↦ ?_⟩
  · rw [δtFwd_apply, explicitGridTraj2D_succ]
    simp only [hij, ↓reduceIte, add_sub_cancel_left]; rw [mul_div_cancel_left₀ _ hτ]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hnot : ij ∉ omega2D m₁ m₂ := (mem_gamma2D_iff.mp hij).2
    rw [explicitGridTraj2D_succ]; simp only [hnot, ↓reduceIte]

private lemma nat_mul_sq_pos (a : ℕ) {K : ℕ} (ha : 0 < a) (hK : 0 < K) : 0 < a * K ^ 2 := by
  rw [sq]; exact Nat.mul_pos ha (Nat.mul_pos hK hK)

private lemma stepRatio_scale {κ T L R : ℝ} {n₀ m₀ K : ℕ} (hK : 0 < K)
    (h0 : stepRatio κ (tauStep T n₀) (gridStep L R m₀) = 1 / 6) :
    stepRatio κ (tauStep T (n₀ * K ^ 2)) (gridStep L R (m₀ * K)) = 1 / 6 := by
  have hK2 : (K : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hK.ne')
  rw [← h0]; simp only [stepRatio_def, tauStep_def, gridStep_def]; push_cast
  rw [div_mul_eq_div_div, mul_div_assoc', div_mul_eq_div_div, div_pow,
    div_div_div_cancel_right₀ hK2]

private lemma gridStep_mul_le {L R : ℝ} (hLR : L ≤ R) (m₀ : ℕ) {K : ℕ} (hm₀ : 0 < m₀)
    (hK : 0 < K) : gridStep L R (m₀ * K) ≤ gridStep L R m₀ := by
  have hm₀' : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm₀
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hm_le : (m₀ : ℝ) ≤ ↑(m₀ * K) := by push_cast; exact le_mul_of_one_le_right hm₀'.le hK1
  rw [gridStep_def, gridStep_def]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hLR) hm₀' hm_le

/-! ### Example 1: 2D Pure Diffusion (, lines 724--738) -/

/-- Exact solution $u(x, y, t) = \exp((x + y)/2 - t)$ for Example 1. -/
noncomputable def example1ExactSol (xy : ℝ × ℝ) (t : ℝ) : ℝ :=
  Real.exp ((xy.1 + xy.2) / 2 - t)

theorem example1ExactSol_def :
    example1ExactSol = fun xy t ↦ Real.exp ((xy.1 + xy.2) / 2 - t) := by rfl

@[simp]
theorem example1ExactSol_apply (xy : ℝ × ℝ) (t : ℝ) :
    example1ExactSol xy t = Real.exp ((xy.1 + xy.2) / 2 - t) := by rfl

/-- Matching source term $f(x, y, t) = (-1 - (a + b)/4) \exp((x + y)/2 - t)$ for Example 1. -/
noncomputable def example1Source (a b : ℝ) (xy : ℝ × ℝ) (t : ℝ) : ℝ :=
  (-1 - (a + b) / 4) * example1ExactSol xy t

theorem example1Source_def (a b : ℝ) :
    example1Source a b = fun xy t ↦ (-1 - (a + b) / 4) * example1ExactSol xy t := by rfl

@[simp]
theorem example1Source_apply (a b : ℝ) (xy : ℝ × ℝ) (t : ℝ) :
    example1Source a b xy t = (-1 - (a + b) / 4) * example1ExactSol xy t := by rfl

private lemma example1ExactSol_contDiff :
    ContDiff ℝ ∞ (Function.uncurry example1ExactSol) := by
  refine Real.contDiff_exp.comp ?_
  exact (((contDiff_fst.comp contDiff_fst).add (contDiff_snd.comp contDiff_fst)).div_const 2).sub
    contDiff_snd

private lemma example1ExactSol_eq_linear :
    example1ExactSol = fun xy t ↦ Real.exp ((1 / 2) * xy.1 + (1 / 2) * xy.2 + (-1) * t) := by
  ext ⟨x, y⟩ t; simp only [example1ExactSol_apply]; ring_nf

/-- Joint analytical witness for Example 1: $\mathcal{C}^{6,6,4}$ exact
solution, $\mathcal{C}^{2,2,1}$ source term, and satisfaction of the 2D pure-diffusion IBVP. -/
theorem example1_joint_witness {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MemC664 0 1 0 1 1 example1ExactSol ∧
      MemSmooth2D 0 1 0 1 1 2 2 1 (example1Source a b) ∧
      SatisfiesConstLinearIBVP2D 0 1 0 1 1 a b 0 0 (example1Source a b)
        (fun xy ↦ example1ExactSol xy 0) example1ExactSol example1ExactSol ∧
      (∃ c₁ ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n → ∀ u_num,
        IsPureDiffCorrectedSol 0 1 0 1 1 a b (example1Source a b)
          (fun xy ↦ example1ExactSol xy 0) example1ExactSol m₁ m₂ n u_num →
        CFL2DPureDiff (stepRatio a (tauStep 1 n) (gridStep 0 1 m₁))
          (stepRatio b (tauStep 1 n) (gridStep 0 1 m₂)) →
        ∀ k ≤ n,
          gridSupNorm2D m₁ m₂
            (fun ij ↦ sampleGrid2D 0 1 0 1 1 m₁ m₂ n example1ExactSol k ij - u_num k ij) ≤
            if stepRatio a (tauStep 1 n) (gridStep 0 1 m₁) = 1 / 6 ∧
                stepRatio b (tauStep 1 n) (gridStep 0 1 m₂) = 1 / 6
            then c₁ * (tauStep 1 n ^ 2 + gridStep 0 1 m₁ ^ 4 + gridStep 0 1 m₂ ^ 4)
            else c₁ * (tauStep 1 n ^ 2 + gridStep 0 1 m₁ ^ 2 + gridStep 0 1 m₂ ^ 2)) := by
  have hu : MemC664 0 1 0 1 1 example1ExactSol := memC664_iff.mpr
    (memSmooth2D_of_contDiff 6 6 4 zero_lt_one zero_lt_one zero_lt_one example1ExactSol_contDiff)
  have hf : MemSmooth2D 0 1 0 1 1 2 2 1 (example1Source a b) :=
    memSmooth2D_of_contDiff 2 2 1 zero_lt_one zero_lt_one zero_lt_one
      (contDiff_const.mul example1ExactSol_contDiff)
  have hibvp : SatisfiesConstLinearIBVP2D 0 1 0 1 1 a b 0 0 (example1Source a b)
      (fun xy ↦ example1ExactSol xy 0) example1ExactSol example1ExactSol := by
    rw [satisfiesConstLinearIBVP2D_iff, satisfiesLinearIBVP2D_def, satisfiesLinearPDE2D_def]
    refine ⟨fun xy hxy t ht ↦ ?_, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
    rcases mem_rectDomain2D_iff.mp hxy with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    have hq : (xy, t) ∈ closedCylinder2D 0 1 0 1 1 :=
      mem_closedCylinder2D_iff.mpr ⟨⟨⟨hx1.le, hx2.le⟩, ⟨hy1.le, hy2.le⟩⟩, ⟨ht.1.le, ht.2⟩⟩
    have hw := fun ds ↦
      wordDeriv2D_exp_linear zero_lt_one zero_lt_one zero_lt_one (1 / 2) (1 / 2) (-1) ds _ hq
    rw [example1ExactSol_eq_linear]
    simp only [hw [.t], hw [.x, .x], hw [.y, .y], hw [.x], hw [.y]]
    simp only [example1Source_apply, example1ExactSol_apply, zero_mul, add_zero,
      List.count_cons, List.count_nil, beq_iff_eq, reduceCtorEq, ↓reduceIte]
    norm_num; ring_nf
  exact ⟨hu, hf, hibvp,
    convergence_2D_pureDiff zero_lt_one zero_lt_one zero_lt_one ha hb hu hf hibvp⟩

/-- Table 1 optimal `r_x = r_y = 1/6` grids for Example 1, Cases I and II,
satisfying `CFL2DPureDiff` and jointly witnessing `convergence_2D_pureDiff`. -/
theorem example1_admissible_grids :
    let rx1 := stepRatio 4 (tauStep 1 600) (gridStep 0 1 5)
    let ry1 := stepRatio 1 (tauStep 1 600) (gridStep 0 1 10)
    let rx2 := stepRatio 1 (tauStep 1 150) (gridStep 0 1 5)
    let ry2 := stepRatio (1 / 10000) (tauStep 1 150) (gridStep 0 1 500)
    (rx1 = 1 / 6 ∧ ry1 = 1 / 6 ∧ CFL2DPureDiff rx1 ry1) ∧
    (rx2 = 1 / 6 ∧ ry2 = 1 / 6 ∧ CFL2DPureDiff rx2 ry2) := by
  dsimp only; simp only [stepRatio_def, tauStep_def, gridStep_def, cfl2DPureDiff_iff]; norm_num

/-- Uniform convergence witness for Example 1, Cases I and II: `c₁, c₂ ≥ 0`
witness both the full `convergence_2D_pureDiff` estimate over all admissible grids and the
4th-order `r_x = r_y = 1/6` Table 1 refinement families `(5 * K, 10 * K, 600 * K ^ 2)` and
`(5 * K, 500 * K, 150 * K ^ 2)` for every `K ≥ 1`. -/
theorem example1_convergence_witness :
    (∃ c₁ ≥ 0,
      (∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n → ∀ u_num,
        IsPureDiffCorrectedSol 0 1 0 1 1 4 1 (example1Source 4 1)
          (fun xy ↦ example1ExactSol xy 0) example1ExactSol m₁ m₂ n u_num →
        CFL2DPureDiff (stepRatio 4 (tauStep 1 n) (gridStep 0 1 m₁))
          (stepRatio 1 (tauStep 1 n) (gridStep 0 1 m₂)) →
        ∀ k ≤ n,
          gridSupNorm2D m₁ m₂
            (fun ij ↦ sampleGrid2D 0 1 0 1 1 m₁ m₂ n example1ExactSol k ij - u_num k ij) ≤
            if stepRatio 4 (tauStep 1 n) (gridStep 0 1 m₁) = 1 / 6 ∧
                stepRatio 1 (tauStep 1 n) (gridStep 0 1 m₂) = 1 / 6
            then c₁ * (tauStep 1 n ^ 2 + gridStep 0 1 m₁ ^ 4 + gridStep 0 1 m₂ ^ 4)
            else c₁ * (tauStep 1 n ^ 2 + gridStep 0 1 m₁ ^ 2 + gridStep 0 1 m₂ ^ 2)) ∧
      (∀ K : ℕ, 0 < K →
        let u_num := explicitGridTraj2D 0 1 0 1 1 (fun xy ↦ example1ExactSol xy 0)
          example1ExactSol (5 * K) (10 * K) (600 * K ^ 2)
          (pureDiffCorrectedScheme2D 0 1 0 1 1 4 1 (example1Source 4 1)
            (5 * K) (10 * K) (600 * K ^ 2))
        IsPureDiffCorrectedSol 0 1 0 1 1 4 1 (example1Source 4 1)
          (fun xy ↦ example1ExactSol xy 0) example1ExactSol
          (5 * K) (10 * K) (600 * K ^ 2) u_num ∧
        stepRatio 4 (tauStep 1 (600 * K ^ 2)) (gridStep 0 1 (5 * K)) = 1 / 6 ∧
        stepRatio 1 (tauStep 1 (600 * K ^ 2)) (gridStep 0 1 (10 * K)) = 1 / 6 ∧
        CFL2DPureDiff (stepRatio 4 (tauStep 1 (600 * K ^ 2)) (gridStep 0 1 (5 * K)))
          (stepRatio 1 (tauStep 1 (600 * K ^ 2)) (gridStep 0 1 (10 * K))) ∧
        ∀ k ≤ 600 * K ^ 2,
          gridSupNorm2D (5 * K) (10 * K)
            (fun ij ↦ sampleGrid2D 0 1 0 1 1 (5 * K) (10 * K) (600 * K ^ 2)
              example1ExactSol k ij - u_num k ij) ≤
            c₁ * (tauStep 1 (600 * K ^ 2) ^ 2 + gridStep 0 1 (5 * K) ^ 4 +
              gridStep 0 1 (10 * K) ^ 4))) ∧
    (∃ c₂ ≥ 0,
      (∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n → ∀ u_num,
        IsPureDiffCorrectedSol 0 1 0 1 1 1 (1 / 10000) (example1Source 1 (1 / 10000))
          (fun xy ↦ example1ExactSol xy 0) example1ExactSol m₁ m₂ n u_num →
        CFL2DPureDiff (stepRatio 1 (tauStep 1 n) (gridStep 0 1 m₁))
          (stepRatio (1 / 10000) (tauStep 1 n) (gridStep 0 1 m₂)) →
        ∀ k ≤ n,
          gridSupNorm2D m₁ m₂
            (fun ij ↦ sampleGrid2D 0 1 0 1 1 m₁ m₂ n example1ExactSol k ij - u_num k ij) ≤
            if stepRatio 1 (tauStep 1 n) (gridStep 0 1 m₁) = 1 / 6 ∧
                stepRatio (1 / 10000) (tauStep 1 n) (gridStep 0 1 m₂) = 1 / 6
            then c₂ * (tauStep 1 n ^ 2 + gridStep 0 1 m₁ ^ 4 + gridStep 0 1 m₂ ^ 4)
            else c₂ * (tauStep 1 n ^ 2 + gridStep 0 1 m₁ ^ 2 + gridStep 0 1 m₂ ^ 2)) ∧
      (∀ K : ℕ, 0 < K →
        let u_num := explicitGridTraj2D 0 1 0 1 1 (fun xy ↦ example1ExactSol xy 0)
          example1ExactSol (5 * K) (500 * K) (150 * K ^ 2)
          (pureDiffCorrectedScheme2D 0 1 0 1 1 1 (1 / 10000)
            (example1Source 1 (1 / 10000)) (5 * K) (500 * K) (150 * K ^ 2))
        IsPureDiffCorrectedSol 0 1 0 1 1 1 (1 / 10000) (example1Source 1 (1 / 10000))
          (fun xy ↦ example1ExactSol xy 0) example1ExactSol
          (5 * K) (500 * K) (150 * K ^ 2) u_num ∧
        stepRatio 1 (tauStep 1 (150 * K ^ 2)) (gridStep 0 1 (5 * K)) = 1 / 6 ∧
        stepRatio (1 / 10000) (tauStep 1 (150 * K ^ 2)) (gridStep 0 1 (500 * K)) = 1 / 6 ∧
        CFL2DPureDiff (stepRatio 1 (tauStep 1 (150 * K ^ 2)) (gridStep 0 1 (5 * K)))
          (stepRatio (1 / 10000) (tauStep 1 (150 * K ^ 2)) (gridStep 0 1 (500 * K))) ∧
        ∀ k ≤ 150 * K ^ 2,
          gridSupNorm2D (5 * K) (500 * K)
            (fun ij ↦ sampleGrid2D 0 1 0 1 1 (5 * K) (500 * K) (150 * K ^ 2)
              example1ExactSol k ij - u_num k ij) ≤
            c₂ * (tauStep 1 (150 * K ^ 2) ^ 2 + gridStep 0 1 (5 * K) ^ 4 +
              gridStep 0 1 (500 * K) ^ 4))) := by
  have hg := example1_admissible_grids; dsimp only at hg
  constructor
  · obtain ⟨hu, hf, hibvp, _⟩ := example1_joint_witness (by norm_num : (0 : ℝ) < 4) zero_lt_one
    obtain ⟨c₁, hc₁, h⟩ := convergence_2D_pureDiff zero_lt_one zero_lt_one zero_lt_one
      (by norm_num) zero_lt_one hu hf hibvp
    refine ⟨c₁, hc₁, h, fun K hK ↦ ?_⟩
    dsimp only
    have hrx := stepRatio_scale hK hg.1.1; have hry := stepRatio_scale hK hg.1.2.1
    have hcfl : CFL2DPureDiff (stepRatio 4 (tauStep 1 (600 * K ^ 2)) (gridStep 0 1 (5 * K)))
        (stepRatio 1 (tauStep 1 (600 * K ^ 2)) (gridStep 0 1 (10 * K))) := by
      rw [cfl2DPureDiff_iff, hrx, hry]; norm_num
    have hsol : IsPureDiffCorrectedSol 0 1 0 1 1 4 1 (example1Source 4 1)
        (fun xy ↦ example1ExactSol xy 0) example1ExactSol (5 * K) (10 * K) (600 * K ^ 2) _ :=
      isPureDiffCorrectedSol_iff.mpr
        (explicitGridTraj2D_isGridIBVP2DSol zero_lt_one _ _ (nat_mul_sq_pos 600 (by omega) hK) _)
    refine ⟨hsol, hrx, hry, hcfl, fun k hk ↦ ?_⟩
    simpa only [hrx, hry, and_self, ↓reduceIte] using h (5 * K) (10 * K) (600 * K ^ 2)
      (Nat.mul_pos (by omega : 0 < 5) hK) (Nat.mul_pos (by omega : 0 < 10) hK)
      (nat_mul_sq_pos 600 (by omega) hK) _ hsol hcfl k hk
  · obtain ⟨hu, hf, hibvp, _⟩ :=
      example1_joint_witness zero_lt_one (by norm_num : (0 : ℝ) < 1 / 10000)
    obtain ⟨c₂, hc₂, h⟩ := convergence_2D_pureDiff zero_lt_one zero_lt_one zero_lt_one
      zero_lt_one (by norm_num) hu hf hibvp
    refine ⟨c₂, hc₂, h, fun K hK ↦ ?_⟩
    dsimp only
    have hrx := stepRatio_scale hK hg.2.1; have hry := stepRatio_scale hK hg.2.2.1
    have hcfl : CFL2DPureDiff (stepRatio 1 (tauStep 1 (150 * K ^ 2)) (gridStep 0 1 (5 * K)))
        (stepRatio (1 / 10000) (tauStep 1 (150 * K ^ 2)) (gridStep 0 1 (500 * K))) := by
      rw [cfl2DPureDiff_iff, hrx, hry]; norm_num
    have hsol : IsPureDiffCorrectedSol 0 1 0 1 1 1 (1 / 10000) (example1Source 1 (1 / 10000))
        (fun xy ↦ example1ExactSol xy 0) example1ExactSol (5 * K) (500 * K) (150 * K ^ 2) _ :=
      isPureDiffCorrectedSol_iff.mpr
        (explicitGridTraj2D_isGridIBVP2DSol zero_lt_one _ _ (nat_mul_sq_pos 150 (by omega) hK) _)
    refine ⟨hsol, hrx, hry, hcfl, fun k hk ↦ ?_⟩
    simpa only [hrx, hry, and_self, ↓reduceIte] using h (5 * K) (500 * K) (150 * K ^ 2)
      (Nat.mul_pos (by omega : 0 < 5) hK) (Nat.mul_pos (by omega : 0 < 500) hK)
      (nat_mul_sq_pos 150 (by omega) hK) _ hsol hcfl k hk

/-! ### Example 2: 2D Constant-Convection (, lines 832--842) -/

/-- Exact solution $u(x, y, t) = \exp(x + y - t)$ for Example 2. -/
noncomputable def example2ExactSol (xy : ℝ × ℝ) (t : ℝ) : ℝ :=
  Real.exp (xy.1 + xy.2 - t)

theorem example2ExactSol_def :
    example2ExactSol = fun xy t ↦ Real.exp (xy.1 + xy.2 - t) := by rfl

@[simp]
theorem example2ExactSol_apply (xy : ℝ × ℝ) (t : ℝ) :
    example2ExactSol xy t = Real.exp (xy.1 + xy.2 - t) := by rfl

/-- Matching source term $f(x, y, t) = (-1 - a - b - c_0 - d_0) \exp(x + y - t)$ for
Example 2. -/
noncomputable def example2Source (a b c₀ d₀ : ℝ) (xy : ℝ × ℝ) (t : ℝ) : ℝ :=
  (-1 - a - b - c₀ - d₀) * example2ExactSol xy t

theorem example2Source_def (a b c₀ d₀ : ℝ) :
    example2Source a b c₀ d₀ = fun xy t ↦ (-1 - a - b - c₀ - d₀) * example2ExactSol xy t := by rfl

@[simp]
theorem example2Source_apply (a b c₀ d₀ : ℝ) (xy : ℝ × ℝ) (t : ℝ) :
    example2Source a b c₀ d₀ xy t = (-1 - a - b - c₀ - d₀) * example2ExactSol xy t := by rfl

private lemma example2ExactSol_contDiff :
    ContDiff ℝ ∞ (Function.uncurry example2ExactSol) := by
  refine Real.contDiff_exp.comp ?_
  exact ((contDiff_fst.comp contDiff_fst).add (contDiff_snd.comp contDiff_fst)).sub contDiff_snd

private lemma example2ExactSol_eq_linear :
    example2ExactSol = fun xy t ↦ Real.exp (1 * xy.1 + 1 * xy.2 + (-1) * t) := by
  ext ⟨x, y⟩ t; simp only [example2ExactSol_apply, one_mul, neg_one_mul, sub_eq_add_neg]

/-- Joint analytical witness for Example 2: $\mathcal{C}^{6,6,4}$ exact
solution, $\mathcal{C}^{2,2,1}$ source term, and satisfaction of the 2D constant-convection
IBVP on $(0, 1)^2 \times (0, 1]$ for arbitrary $(a, b, c_0, d_0)$. -/
theorem example2_joint_witness (a b c₀ d₀ : ℝ) :
    MemC664 0 1 0 1 1 example2ExactSol ∧
      MemSmooth2D 0 1 0 1 1 2 2 1 (example2Source a b c₀ d₀) ∧
      SatisfiesConstLinearIBVP2D 0 1 0 1 1 a b c₀ d₀ (example2Source a b c₀ d₀)
        (fun xy ↦ example2ExactSol xy 0) example2ExactSol example2ExactSol := by
  have hu : MemC664 0 1 0 1 1 example2ExactSol := memC664_iff.mpr
    (memSmooth2D_of_contDiff 6 6 4 zero_lt_one zero_lt_one zero_lt_one example2ExactSol_contDiff)
  have hf : MemSmooth2D 0 1 0 1 1 2 2 1 (example2Source a b c₀ d₀) :=
    memSmooth2D_of_contDiff 2 2 1 zero_lt_one zero_lt_one zero_lt_one
      (contDiff_const.mul example2ExactSol_contDiff)
  refine ⟨hu, hf, ?_⟩
  rw [satisfiesConstLinearIBVP2D_iff, satisfiesLinearIBVP2D_def, satisfiesLinearPDE2D_def]
  refine ⟨fun xy hxy t ht ↦ ?_, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  rcases mem_rectDomain2D_iff.mp hxy with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  have hq : (xy, t) ∈ closedCylinder2D 0 1 0 1 1 :=
    mem_closedCylinder2D_iff.mpr ⟨⟨⟨hx1.le, hx2.le⟩, ⟨hy1.le, hy2.le⟩⟩, ⟨ht.1.le, ht.2⟩⟩
  have hw := fun ds ↦
    wordDeriv2D_exp_linear zero_lt_one zero_lt_one zero_lt_one 1 1 (-1) ds _ hq
  rw [example2ExactSol_eq_linear]
  simp only [hw [.t], hw [.x, .x], hw [.y, .y], hw [.x], hw [.y]]
  simp only [example2Source_apply, example2ExactSol_apply, one_pow, one_mul, mul_one,
    List.count_cons, List.count_nil, beq_iff_eq, reduceCtorEq, ↓reduceIte, neg_one_mul]
  norm_num; ring_nf

private lemma cfl2DConstConv_at_sixth {hx hy τ a b c₀ d₀ : ℝ}
    (hrx : stepRatio a τ hx = 1 / 6) (hry : stepRatio b τ hy = 1 / 6)
    (hcx : |c₀| * hx ≤ 2 * a) (hcy : |d₀| * hy ≤ 2 * b) :
    CFL2DConstConv hx hy τ a b c₀ d₀ := by
  rw [cfl2DConstConv_def]; dsimp only; rw [hrx, hry]
  have hS : Real.sqrt ((1 - 2 * (1 / 6 : ℝ)) * (1 - 2 * (1 / 6 : ℝ)) / 2) / (1 / 6 : ℝ) =
      2 * Real.sqrt 2 := by
    have h29 : ((1 - 2 * (1 / 6 : ℝ)) * (1 - 2 * (1 / 6 : ℝ)) / 2) = (1 / 3) ^ 2 * 2 := by norm_num
    rw [h29, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]; ring
  have h1le : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hmin : min 2 (2 * Real.sqrt 2) = 2 := min_eq_left (by linarith)
  rw [hS, hmin]
  refine ⟨by norm_num, ?_, ?_⟩ <;> linarith

/-- Table 2 optimal `r_x = r_y = 1/6` grids for Example 2, Cases I and II,
satisfying `CFL2DConstConv` with nonzero convection coefficients. -/
theorem example2_admissible_grids :
    let rx1 := stepRatio 4 (tauStep 1 2400) (gridStep 0 1 10)
    let ry1 := stepRatio 1 (tauStep 1 2400) (gridStep 0 1 20)
    let rx2 := stepRatio 1 (tauStep 1 600) (gridStep 0 1 10)
    let ry2 := stepRatio (1 / 100) (tauStep 1 600) (gridStep 0 1 100)
    (rx1 = 1 / 6 ∧ ry1 = 1 / 6 ∧
      CFL2DConstConv (gridStep 0 1 10) (gridStep 0 1 20) (tauStep 1 2400) 4 1 (-10) 20) ∧
    (rx2 = 1 / 6 ∧ ry2 = 1 / 6 ∧
      CFL2DConstConv (gridStep 0 1 10) (gridStep 0 1 100) (tauStep 1 600) 1 (1 / 100) (-1) 2) := by
  dsimp only
  have hrx1 : stepRatio 4 (tauStep 1 2400) (gridStep 0 1 10) = 1 / 6 := by
    simp [stepRatio_def, tauStep_def, gridStep_def]; norm_num
  have hry1 : stepRatio 1 (tauStep 1 2400) (gridStep 0 1 20) = 1 / 6 := by
    simp [stepRatio_def, tauStep_def, gridStep_def]; norm_num
  have hrx2 : stepRatio 1 (tauStep 1 600) (gridStep 0 1 10) = 1 / 6 := by
    simp [stepRatio_def, tauStep_def, gridStep_def]; norm_num
  have hry2 : stepRatio (1 / 100) (tauStep 1 600) (gridStep 0 1 100) = 1 / 6 := by
    simp [stepRatio_def, tauStep_def, gridStep_def]; norm_num
  have hcx1 : |(-10 : ℝ)| * gridStep 0 1 10 ≤ 2 * 4 := by rw [gridStep_def]; norm_num
  have hcy1 : |(20 : ℝ)| * gridStep 0 1 20 ≤ 2 * 1 := by rw [gridStep_def]; norm_num
  have hcx2 : |(-1 : ℝ)| * gridStep 0 1 10 ≤ 2 * 1 := by rw [gridStep_def]; norm_num
  have hcy2 : |(2 : ℝ)| * gridStep 0 1 100 ≤ 2 * (1 / 100) := by rw [gridStep_def]; norm_num
  exact ⟨⟨hrx1, hry1, cfl2DConstConv_at_sixth hrx1 hry1 hcx1 hcy1⟩,
    ⟨hrx2, hry2, cfl2DConstConv_at_sixth hrx2 hry2 hcx2 hcy2⟩⟩

/-- Discrete solvability and `thm1_apriori_estimate_2D_constConv` witness on `(10, 20, 2400)`,
paired with uniform `thm2_convergence_2D_constConv` bounds and `K`-indexed Table 2 optimal
`r_x = r_y = 1/6` refinement families `(5 * K, 10 * K, 600 * K ^ 2)` (Case I) and
`(10 * K, 100 * K, 600 * K ^ 2)` (Case II) for Example 2. -/
theorem example2_thm1_thm2_witness :
    (let u_hom := explicitGridTraj2D 0 1 0 1 1 (fun xy ↦ example2ExactSol xy 0) (fun _ _ ↦ 0)
       10 20 2400
       (constConvCorrectedScheme2D 0 1 0 1 1 4 1 (-10) 20
         (example2Source 4 1 (-10) 20) 10 20 2400)
     IsConstConvCorrectedSol 0 1 0 1 1 4 1 (-10) 20 (example2Source 4 1 (-10) 20)
       (fun xy ↦ example2ExactSol xy 0) (fun _ _ ↦ 0) 10 20 2400 u_hom ∧
     ∀ k ≤ 2400,
       gridSupNorm2D 10 20 (u_hom k) ≤
         gridSupNorm2D 10 20 (fun ij ↦ example2ExactSol (gridPoint2D 0 1 0 1 10 20 ij) 0) +
           tauStep 1 2400 * ∑ l ∈ Finset.range k,
             gridSupNorm2D 10 20
               (constConvSource2D 0 1 0 1 1 4 1 (-10) 20 (example2Source 4 1 (-10) 20)
                 10 20 2400 l)) ∧
    (∃ c₁ ≥ 0,
      (∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n → ∀ u_num,
        IsConstConvCorrectedSol 0 1 0 1 1 4 1 (-10) 20 (example2Source 4 1 (-10) 20)
          (fun xy ↦ example2ExactSol xy 0) example2ExactSol m₁ m₂ n u_num →
        CFL2DConstConv (gridStep 0 1 m₁) (gridStep 0 1 m₂) (tauStep 1 n) 4 1 (-10) 20 →
        ∀ k ≤ n,
          gridSupNorm2D m₁ m₂
            (fun ij ↦ sampleGrid2D 0 1 0 1 1 m₁ m₂ n example2ExactSol k ij - u_num k ij) ≤
            if stepRatio 4 (tauStep 1 n) (gridStep 0 1 m₁) = 1 / 6 ∧
                stepRatio 1 (tauStep 1 n) (gridStep 0 1 m₂) = 1 / 6
            then c₁ * (tauStep 1 n ^ 2 + gridStep 0 1 m₁ ^ 4 + gridStep 0 1 m₂ ^ 4)
            else c₁ * (tauStep 1 n ^ 2 + gridStep 0 1 m₁ ^ 2 + gridStep 0 1 m₂ ^ 2)) ∧
      (∀ K : ℕ, 0 < K →
        let u_num := explicitGridTraj2D 0 1 0 1 1 (fun xy ↦ example2ExactSol xy 0)
          example2ExactSol (5 * K) (10 * K) (600 * K ^ 2)
          (constConvCorrectedScheme2D 0 1 0 1 1 4 1 (-10) 20
            (example2Source 4 1 (-10) 20) (5 * K) (10 * K) (600 * K ^ 2))
        IsConstConvCorrectedSol 0 1 0 1 1 4 1 (-10) 20 (example2Source 4 1 (-10) 20)
          (fun xy ↦ example2ExactSol xy 0) example2ExactSol
          (5 * K) (10 * K) (600 * K ^ 2) u_num ∧
        stepRatio 4 (tauStep 1 (600 * K ^ 2)) (gridStep 0 1 (5 * K)) = 1 / 6 ∧
        stepRatio 1 (tauStep 1 (600 * K ^ 2)) (gridStep 0 1 (10 * K)) = 1 / 6 ∧
        CFL2DConstConv (gridStep 0 1 (5 * K)) (gridStep 0 1 (10 * K))
          (tauStep 1 (600 * K ^ 2)) 4 1 (-10) 20 ∧
        ∀ k ≤ 600 * K ^ 2,
          gridSupNorm2D (5 * K) (10 * K)
            (fun ij ↦ sampleGrid2D 0 1 0 1 1 (5 * K) (10 * K) (600 * K ^ 2)
              example2ExactSol k ij - u_num k ij) ≤
            c₁ * (tauStep 1 (600 * K ^ 2) ^ 2 + gridStep 0 1 (5 * K) ^ 4 +
              gridStep 0 1 (10 * K) ^ 4))) ∧
    (∃ c₂ ≥ 0,
      (∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n → ∀ u_num,
        IsConstConvCorrectedSol 0 1 0 1 1 1 (1 / 100) (-1) 2
          (example2Source 1 (1 / 100) (-1) 2)
          (fun xy ↦ example2ExactSol xy 0) example2ExactSol m₁ m₂ n u_num →
        CFL2DConstConv (gridStep 0 1 m₁) (gridStep 0 1 m₂) (tauStep 1 n) 1 (1 / 100) (-1) 2 →
        ∀ k ≤ n,
          gridSupNorm2D m₁ m₂
            (fun ij ↦ sampleGrid2D 0 1 0 1 1 m₁ m₂ n example2ExactSol k ij - u_num k ij) ≤
            if stepRatio 1 (tauStep 1 n) (gridStep 0 1 m₁) = 1 / 6 ∧
                stepRatio (1 / 100) (tauStep 1 n) (gridStep 0 1 m₂) = 1 / 6
            then c₂ * (tauStep 1 n ^ 2 + gridStep 0 1 m₁ ^ 4 + gridStep 0 1 m₂ ^ 4)
            else c₂ * (tauStep 1 n ^ 2 + gridStep 0 1 m₁ ^ 2 + gridStep 0 1 m₂ ^ 2)) ∧
      (∀ K : ℕ, 0 < K →
        let u_num := explicitGridTraj2D 0 1 0 1 1 (fun xy ↦ example2ExactSol xy 0)
          example2ExactSol (10 * K) (100 * K) (600 * K ^ 2)
          (constConvCorrectedScheme2D 0 1 0 1 1 1 (1 / 100) (-1) 2
            (example2Source 1 (1 / 100) (-1) 2) (10 * K) (100 * K) (600 * K ^ 2))
        IsConstConvCorrectedSol 0 1 0 1 1 1 (1 / 100) (-1) 2
          (example2Source 1 (1 / 100) (-1) 2)
          (fun xy ↦ example2ExactSol xy 0) example2ExactSol
          (10 * K) (100 * K) (600 * K ^ 2) u_num ∧
        stepRatio 1 (tauStep 1 (600 * K ^ 2)) (gridStep 0 1 (10 * K)) = 1 / 6 ∧
        stepRatio (1 / 100) (tauStep 1 (600 * K ^ 2)) (gridStep 0 1 (100 * K)) = 1 / 6 ∧
        CFL2DConstConv (gridStep 0 1 (10 * K)) (gridStep 0 1 (100 * K))
          (tauStep 1 (600 * K ^ 2)) 1 (1 / 100) (-1) 2 ∧
        ∀ k ≤ 600 * K ^ 2,
          gridSupNorm2D (10 * K) (100 * K)
            (fun ij ↦ sampleGrid2D 0 1 0 1 1 (10 * K) (100 * K) (600 * K ^ 2)
              example2ExactSol k ij - u_num k ij) ≤
            c₂ * (tauStep 1 (600 * K ^ 2) ^ 2 + gridStep 0 1 (10 * K) ^ 4 +
              gridStep 0 1 (100 * K) ^ 4))) := by
  have hg := example2_admissible_grids; dsimp only at hg
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    have hsol : IsConstConvCorrectedSol 0 1 0 1 1 4 1 (-10) 20 (example2Source 4 1 (-10) 20)
        (fun xy ↦ example2ExactSol xy 0) (fun _ _ ↦ 0) 10 20 2400 _ :=
      isConstConvCorrectedSol_iff.mpr
        (explicitGridTraj2D_isGridIBVP2DSol zero_lt_one _ _ (by omega) _)
    exact ⟨hsol, thm1_apriori_estimate_2D_constConv zero_lt_one zero_lt_one zero_lt_one
      (by norm_num) zero_lt_one (by omega) (by omega) (by omega) hsol hg.1.2.2⟩
  · obtain ⟨hu, hf, hibvp⟩ := example2_joint_witness 4 1 (-10) 20
    obtain ⟨c₁, hc₁, h⟩ := thm2_convergence_2D_constConv zero_lt_one zero_lt_one zero_lt_one
      (by norm_num) zero_lt_one hu hf hibvp
    have hrx0 : stepRatio 4 (tauStep 1 600) (gridStep 0 1 5) = 1 / 6 := by
      simp [stepRatio_def, tauStep_def, gridStep_def]; norm_num
    have hry0 : stepRatio 1 (tauStep 1 600) (gridStep 0 1 10) = 1 / 6 := by
      simp [stepRatio_def, tauStep_def, gridStep_def]; norm_num
    have hcx0 : |(-10 : ℝ)| * gridStep 0 1 5 ≤ 2 * 4 := by rw [gridStep_def]; norm_num
    have hcy0 : |(20 : ℝ)| * gridStep 0 1 10 ≤ 2 * 1 := by rw [gridStep_def]; norm_num
    refine ⟨c₁, hc₁, h, fun K hK ↦ ?_⟩
    dsimp only
    have hrx := stepRatio_scale hK hrx0; have hry := stepRatio_scale hK hry0
    have hcx := (mul_le_mul_of_nonneg_left (gridStep_mul_le zero_le_one 5 (by omega) hK)
      (abs_nonneg (-10 : ℝ))).trans hcx0
    have hcy := (mul_le_mul_of_nonneg_left (gridStep_mul_le zero_le_one 10 (by omega) hK)
      (abs_nonneg (20 : ℝ))).trans hcy0
    have hcfl := cfl2DConstConv_at_sixth hrx hry hcx hcy
    have hsol : IsConstConvCorrectedSol 0 1 0 1 1 4 1 (-10) 20 (example2Source 4 1 (-10) 20)
        (fun xy ↦ example2ExactSol xy 0) example2ExactSol (5 * K) (10 * K) (600 * K ^ 2) _ :=
      isConstConvCorrectedSol_iff.mpr
        (explicitGridTraj2D_isGridIBVP2DSol zero_lt_one _ _ (nat_mul_sq_pos 600 (by omega) hK) _)
    refine ⟨hsol, hrx, hry, hcfl, fun k hk ↦ ?_⟩
    simpa only [hrx, hry, and_self, ↓reduceIte] using h (5 * K) (10 * K) (600 * K ^ 2)
      (Nat.mul_pos (by omega : 0 < 5) hK) (Nat.mul_pos (by omega : 0 < 10) hK)
      (nat_mul_sq_pos 600 (by omega) hK) _ hsol hcfl k hk
  · obtain ⟨hu, hf, hibvp⟩ := example2_joint_witness 1 (1 / 100) (-1) 2
    obtain ⟨c₂, hc₂, h⟩ := thm2_convergence_2D_constConv zero_lt_one zero_lt_one zero_lt_one
      zero_lt_one (by norm_num) hu hf hibvp
    have hcx0 : |(-1 : ℝ)| * gridStep 0 1 10 ≤ 2 * 1 := by rw [gridStep_def]; norm_num
    have hcy0 : |(2 : ℝ)| * gridStep 0 1 100 ≤ 2 * (1 / 100) := by rw [gridStep_def]; norm_num
    refine ⟨c₂, hc₂, h, fun K hK ↦ ?_⟩
    dsimp only
    have hrx := stepRatio_scale hK hg.2.1; have hry := stepRatio_scale hK hg.2.2.1
    have hcx := (mul_le_mul_of_nonneg_left (gridStep_mul_le zero_le_one 10 (by omega) hK)
      (abs_nonneg (-1 : ℝ))).trans hcx0
    have hcy := (mul_le_mul_of_nonneg_left (gridStep_mul_le zero_le_one 100 (by omega) hK)
      (abs_nonneg (2 : ℝ))).trans hcy0
    have hcfl := cfl2DConstConv_at_sixth hrx hry hcx hcy
    have hsol : IsConstConvCorrectedSol 0 1 0 1 1 1 (1 / 100) (-1) 2
        (example2Source 1 (1 / 100) (-1) 2)
        (fun xy ↦ example2ExactSol xy 0) example2ExactSol (10 * K) (100 * K) (600 * K ^ 2) _ :=
      isConstConvCorrectedSol_iff.mpr
        (explicitGridTraj2D_isGridIBVP2DSol zero_lt_one _ _ (nat_mul_sq_pos 600 (by omega) hK) _)
    refine ⟨hsol, hrx, hry, hcfl, fun k hk ↦ ?_⟩
    simpa only [hrx, hry, and_self, ↓reduceIte] using h (10 * K) (100 * K) (600 * K ^ 2)
      (Nat.mul_pos (by omega : 0 < 10) hK) (Nat.mul_pos (by omega : 0 < 100) hK)
      (nat_mul_sq_pos 600 (by omega) hK) _ hsol hcfl k hk

/-! ### Example 3: 2D Variable-Coefficient Convection (, lines 912--924) -/

/-- Variable convection coefficient $c(x, y) = \sin(x + y)$ in Example 3. -/
noncomputable def example3CoeffC (xy : ℝ × ℝ) : ℝ :=
  Real.sin (xy.1 + xy.2)

theorem example3CoeffC_def : example3CoeffC = fun xy ↦ Real.sin (xy.1 + xy.2) := by rfl

@[simp]
theorem example3CoeffC_apply (xy : ℝ × ℝ) : example3CoeffC xy = Real.sin (xy.1 + xy.2) := by rfl

/-- Variable convection coefficient $d(x, y) = \cos(x + y)$ in Example 3. -/
noncomputable def example3CoeffD (xy : ℝ × ℝ) : ℝ :=
  Real.cos (xy.1 + xy.2)

theorem example3CoeffD_def : example3CoeffD = fun xy ↦ Real.cos (xy.1 + xy.2) := by rfl

@[simp]
theorem example3CoeffD_apply (xy : ℝ × ℝ) : example3CoeffD xy = Real.cos (xy.1 + xy.2) := by rfl

/-- Initial datum $\varphi(x, y) = \exp(-x^2 - y^2)$ in Example 3. -/
noncomputable def example3InitData (xy : ℝ × ℝ) : ℝ :=
  Real.exp (-(xy.1 ^ 2) - xy.2 ^ 2)

theorem example3InitData_def :
    example3InitData = fun xy ↦ Real.exp (-(xy.1 ^ 2) - xy.2 ^ 2) := by rfl

@[simp]
theorem example3InitData_apply (xy : ℝ × ℝ) :
    example3InitData xy = Real.exp (-(xy.1 ^ 2) - xy.2 ^ 2) := by rfl

/-- Variable convection coefficients `example3CoeffC` and `example3CoeffD` (as well as
`example3InitData`) belong to `MemSpatialSmooth2D (-5) 5 (-5) 5`. -/
theorem example3_coeffs_smooth :
    MemSpatialSmooth2D (-5) 5 (-5) 5 2 2 example3CoeffC ∧
      MemSpatialSmooth2D (-5) 5 (-5) 5 2 2 example3CoeffD := by
  have hx : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1) := contDiff_fst.comp contDiff_fst
  have hy : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2) := contDiff_snd.comp contDiff_fst
  rw [memSpatialSmooth2D_def, memSpatialSmooth2D_def]
  exact ⟨memSmooth2D_of_contDiff 2 2 0 (by norm_num) (by norm_num) zero_lt_one
      (Real.contDiff_sin.comp (hx.add hy)),
    memSmooth2D_of_contDiff 2 2 0 (by norm_num) (by norm_num) zero_lt_one
      (Real.contDiff_cos.comp (hx.add hy))⟩

/-- Joint witness for homogeneous Example 3 on `(-5, 5)^2 × (0, 1]` (`f = 0`,
`α = 0`, `φ(x, y) = exp(-x^2 - y^2)`, `c(x, y) = sin(x + y)`, `d(x, y) = cos(x + y)`):
smoothness of all data, discrete `\eqref{2Deqn1}` solvability, exact `r_x = r_y = 1/6` Table 3a/3b
refinement families across Cases I--IV, and uniform `localTruncErr2D_order4` consistency for any
`C^{6,6,4}` PDE solution. -/
theorem example3_variable_coeff_witness :
    (MemSpatialSmooth2D (-5) 5 (-5) 5 2 2 example3CoeffC ∧
      MemSpatialSmooth2D (-5) 5 (-5) 5 2 2 example3CoeffD ∧
      MemSpatialSmooth2D (-5) 5 (-5) 5 6 6 example3InitData ∧
      MemSmooth2D (-5) 5 (-5) 5 1 2 2 1 (fun _ _ ↦ 0)) ∧
    (∀ (a b : ℝ) (m₁ m₂ n : ℕ), 0 < n →
      IsCorrectedScheme2DSol (-5) 5 (-5) 5 1 a b example3CoeffC example3CoeffD (fun _ _ ↦ 0)
        example3InitData (fun _ _ ↦ 0) m₁ m₂ n
        (explicitGridTraj2D (-5) 5 (-5) 5 1 example3InitData (fun _ _ ↦ 0) m₁ m₂ n
          (correctedScheme2D (-5) 5 (-5) 5 1 a b example3CoeffC example3CoeffD
            (fun _ _ ↦ 0) m₁ m₂ n))) ∧
    (∀ K : ℕ, 0 < K →
      (stepRatio 4 (tauStep 1 (24 * K ^ 2)) (gridStep (-5) 5 (10 * K)) = 1 / 6 ∧
        stepRatio 1 (tauStep 1 (24 * K ^ 2)) (gridStep (-5) 5 (20 * K)) = 1 / 6) ∧
      (stepRatio 1 (tauStep 1 (6 * K ^ 2)) (gridStep (-5) 5 (10 * K)) = 1 / 6 ∧
        stepRatio (1 / 100) (tauStep 1 (6 * K ^ 2)) (gridStep (-5) 5 (100 * K)) = 1 / 6) ∧
      (stepRatio 100 (tauStep 1 (600 * K ^ 2)) (gridStep (-5) 5 (10 * K)) = 1 / 6 ∧
        stepRatio 100 (tauStep 1 (600 * K ^ 2)) (gridStep (-5) 5 (10 * K)) = 1 / 6) ∧
      (stepRatio (1 / 100) (tauStep 1 (6 * K ^ 2)) (gridStep (-5) 5 (100 * K)) = 1 / 6 ∧
        stepRatio (1 / 100) (tauStep 1 (6 * K ^ 2)) (gridStep (-5) 5 (100 * K)) = 1 / 6)) ∧
    (∀ (a b : ℝ) (u : (ℝ × ℝ) → ℝ → ℝ),
      MemC664 (-5) 5 (-5) 5 1 u →
      SatisfiesLinearPDE2D (-5) 5 (-5) 5 1 a b example3CoeffC example3CoeffD (fun _ _ ↦ 0) u →
      ∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n →
        stepRatio a (tauStep 1 n) (gridStep (-5) 5 m₁) = 1 / 6 →
        stepRatio b (tauStep 1 n) (gridStep (-5) 5 m₂) = 1 / 6 →
        ∀ k < n, ∀ ij ∈ omega2D m₁ m₂,
          |localTruncErr2D (-5) 5 (-5) 5 1 a b example3CoeffC example3CoeffD (fun _ _ ↦ 0) u
            m₁ m₂ n k ij| ≤
            C * (tauStep 1 n ^ 2 + gridStep (-5) 5 m₁ ^ 4 + gridStep (-5) 5 m₂ ^ 4)) := by
  obtain ⟨hc, hd⟩ := example3_coeffs_smooth
  have hφ : MemSpatialSmooth2D (-5) 5 (-5) 5 6 6 example3InitData := by
    have hx : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1) := contDiff_fst.comp contDiff_fst
    have hy : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2) := contDiff_snd.comp contDiff_fst
    rw [memSpatialSmooth2D_def]
    exact memSmooth2D_of_contDiff 6 6 0 (by norm_num) (by norm_num) zero_lt_one
      (Real.contDiff_exp.comp ((hx.pow 2).neg.sub (hy.pow 2)))
  have hf0 : MemSmooth2D (-5) 5 (-5) 5 1 2 2 1 (fun _ _ ↦ 0) :=
    memSmooth2D_of_contDiff 2 2 1 (by norm_num) (by norm_num) zero_lt_one contDiff_const
  refine ⟨⟨hc, hd, hφ, hf0⟩, ?_, ?_, ?_⟩
  · exact fun a b m₁ m₂ n hn ↦ isCorrectedScheme2DSol_iff.mpr
      (explicitGridTraj2D_isGridIBVP2DSol zero_lt_one _ _ hn _)
  · have h1x : stepRatio 4 (tauStep 1 24) (gridStep (-5) 5 10) = 1 / 6 := by
      simp [stepRatio_def, tauStep_def, gridStep_def]; norm_num
    have h1y : stepRatio 1 (tauStep 1 24) (gridStep (-5) 5 20) = 1 / 6 := by
      simp [stepRatio_def, tauStep_def, gridStep_def]; norm_num
    have h2x : stepRatio 1 (tauStep 1 6) (gridStep (-5) 5 10) = 1 / 6 := by
      simp [stepRatio_def, tauStep_def, gridStep_def]; norm_num
    have h2y : stepRatio (1 / 100) (tauStep 1 6) (gridStep (-5) 5 100) = 1 / 6 := by
      simp [stepRatio_def, tauStep_def, gridStep_def]; norm_num
    have h3 : stepRatio 100 (tauStep 1 600) (gridStep (-5) 5 10) = 1 / 6 := by
      simp [stepRatio_def, tauStep_def, gridStep_def]; norm_num
    intro K hK
    exact ⟨⟨stepRatio_scale hK h1x, stepRatio_scale hK h1y⟩,
      ⟨stepRatio_scale hK h2x, stepRatio_scale hK h2y⟩,
      ⟨stepRatio_scale hK h3, stepRatio_scale hK h3⟩,
      ⟨stepRatio_scale hK h2y, stepRatio_scale hK h2y⟩⟩
  · exact fun a b u hu hpde ↦ localTruncErr2D_order4 (by norm_num : (-5 : ℝ) < 5) (by norm_num)
      zero_lt_one hu hc hd hf0 hpde

/-! ### Example 4: Fisher & Chafee-Infante (, lines 1014--1030) -/

/-- Fisher reaction term $r(v) = v(1 - v)$ in Example 4, Case I. -/
def fisherReaction (v : ℝ) : ℝ :=
  v * (1 - v)

theorem fisherReaction_def : fisherReaction = fun v ↦ v * (1 - v) := by rfl

@[simp]
theorem fisherReaction_apply (v : ℝ) : fisherReaction v = v * (1 - v) := by rfl

/-- Exact traveling-wave solution for Fisher's equation in Example 4, Case I. -/
noncomputable def fisherExactSol (xy : ℝ × ℝ) (t : ℝ) : ℝ :=
  (1 + Real.exp (-(5 / 6) * t + (Real.sqrt 3 / 6) * xy.1 + (Real.sqrt 3 / 6) * xy.2))⁻¹ ^ 2

theorem fisherExactSol_def : fisherExactSol = fun xy t ↦
    (1 + Real.exp (-(5 / 6) * t + (Real.sqrt 3 / 6) * xy.1 + (Real.sqrt 3 / 6) * xy.2))⁻¹ ^ 2 := by
      rfl

@[simp]
theorem fisherExactSol_apply (xy : ℝ × ℝ) (t : ℝ) : fisherExactSol xy t =
    (1 + Real.exp (-(5 / 6) * t + (Real.sqrt 3 / 6) * xy.1 + (Real.sqrt 3 / 6) * xy.2))⁻¹ ^ 2 := by
      rfl

/-- Exact spatial first derivative $u_x = u_y$ of `fisherExactSol` on $(0, 1)^2 \times (0, 1]$. -/
noncomputable def fisherDerivXY (x y t : ℝ) : ℝ :=
  -(Real.sqrt 3 / 3) *
    Real.exp (-(5 / 6) * t + (Real.sqrt 3 / 6) * x + (Real.sqrt 3 / 6) * y) /
    (1 + Real.exp (-(5 / 6) * t + (Real.sqrt 3 / 6) * x + (Real.sqrt 3 / 6) * y)) ^ 3

theorem fisherDerivXY_def : fisherDerivXY = fun x y t ↦
    -(Real.sqrt 3 / 3) *
      Real.exp (-(5 / 6) * t + (Real.sqrt 3 / 6) * x + (Real.sqrt 3 / 6) * y) /
      (1 + Real.exp (-(5 / 6) * t + (Real.sqrt 3 / 6) * x + (Real.sqrt 3 / 6) * y)) ^ 3 := by rfl

@[simp]
theorem fisherDerivXY_apply (x y t : ℝ) : fisherDerivXY x y t =
    -(Real.sqrt 3 / 3) *
      Real.exp (-(5 / 6) * t + (Real.sqrt 3 / 6) * x + (Real.sqrt 3 / 6) * y) /
      (1 + Real.exp (-(5 / 6) * t + (Real.sqrt 3 / 6) * x + (Real.sqrt 3 / 6) * y)) ^ 3 := by rfl

private lemma hasDerivAt_one_add_exp_inv_sq {g : ℝ → ℝ} {k s₀ : ℝ}
    (hg : HasDerivAt g k s₀) :
    HasDerivAt (fun s ↦ (1 + Real.exp (g s))⁻¹ ^ 2)
      (-2 * k * Real.exp (g s₀) / (1 + Real.exp (g s₀)) ^ 3) s₀ := by
  have hden0 : 1 + Real.exp (g s₀) ≠ 0 := ne_of_gt (add_pos zero_lt_one (Real.exp_pos _))
  have hexp : HasDerivAt (fun s ↦ Real.exp (g s)) (k * Real.exp (g s₀)) s₀ := by
    simpa [mul_comm] using hg.exp
  have hden : HasDerivAt (fun s ↦ 1 + Real.exp (g s)) (k * Real.exp (g s₀)) s₀ :=
    hexp.const_add (1 : ℝ)
  have hinv := hden.inv hden0
  have hsq : HasDerivAt (fun s ↦ (1 + Real.exp (g s))⁻¹ ^ 2)
      (2 * (1 + Real.exp (g s₀))⁻¹ ^ 1 * (-(k * Real.exp (g s₀)) / (1 + Real.exp (g s₀)) ^ 2))
      s₀ := hinv.pow 2
  refine hsq.congr_deriv ?_; field_simp

private lemma hasDerivAt_fisher_deriv {g : ℝ → ℝ} {k s₀ : ℝ} (hg : HasDerivAt g k s₀) :
    HasDerivAt
      (fun s ↦ -(Real.sqrt 3 / 3) * Real.exp (g s) / (1 + Real.exp (g s)) ^ 3)
      (-(Real.sqrt 3 / 3) * k * Real.exp (g s₀) * (1 - 2 * Real.exp (g s₀)) /
        (1 + Real.exp (g s₀)) ^ 4) s₀ := by
  have hden0 : 1 + Real.exp (g s₀) ≠ 0 := ne_of_gt (add_pos zero_lt_one (Real.exp_pos _))
  have hexp : HasDerivAt (fun s ↦ Real.exp (g s)) (k * Real.exp (g s₀)) s₀ := by
    simpa [mul_comm] using hg.exp
  have hnum : HasDerivAt (fun s ↦ -(Real.sqrt 3 / 3) * Real.exp (g s))
      (-(Real.sqrt 3 / 3) * (k * Real.exp (g s₀))) s₀ := hexp.const_mul _
  have hd1 : HasDerivAt (fun s ↦ 1 + Real.exp (g s)) (k * Real.exp (g s₀)) s₀ :=
    hexp.const_add (1 : ℝ)
  have hden : HasDerivAt (fun s ↦ (1 + Real.exp (g s)) ^ 3)
      (3 * (1 + Real.exp (g s₀)) ^ 2 * (k * Real.exp (g s₀))) s₀ :=
    hd1.pow 3
  refine (hnum.div hden (pow_ne_zero 3 hden0)).congr_deriv ?_; field_simp; ring

private lemma fisher_wordDeriv_x {x y t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    wordDeriv2D 0 1 0 1 1 [.x] fisherExactSol (x, y) t = fisherDerivXY x y t := by
  rw [wordDeriv2D_cons_x, wordDeriv2D_nil, pderivX_apply]; simp only [fisherExactSol_apply]
  have hg : HasDerivAt
      (fun s ↦ -(5 / 6) * t + (Real.sqrt 3 / 6) * s + (Real.sqrt 3 / 6) * y)
      (Real.sqrt 3 / 6) x := by
    simpa using (((hasDerivAt_id x).const_mul (Real.sqrt 3 / 6)).const_add
      (-(5 / 6) * t)).add_const ((Real.sqrt 3 / 6) * y)
  have hd := hasDerivAt_one_add_exp_inv_sq hg
  rw [dw_Icc zero_lt_one hx hd, fisherDerivXY_apply]; ring

private lemma fisher_wordDeriv_y {x y t : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    wordDeriv2D 0 1 0 1 1 [.y] fisherExactSol (x, y) t = fisherDerivXY x y t := by
  rw [wordDeriv2D_cons_y, wordDeriv2D_nil, pderivY_apply]; simp only [fisherExactSol_apply]
  have hg : HasDerivAt
      (fun s ↦ -(5 / 6) * t + (Real.sqrt 3 / 6) * x + (Real.sqrt 3 / 6) * s)
      (Real.sqrt 3 / 6) y := by
    simpa using ((hasDerivAt_id y).const_mul (Real.sqrt 3 / 6)).const_add
      (-(5 / 6) * t + (Real.sqrt 3 / 6) * x)
  have hd := hasDerivAt_one_add_exp_inv_sq hg
  rw [dw_Icc zero_lt_one hy hd, fisherDerivXY_apply]; ring

/-- Exact analytical PDE and Neumann boundary witness for Fisher's equation in Example 4
(, Case I). -/
theorem fisher_exact_witness :
    MemC664 0 1 0 1 1 fisherExactSol ∧
      ContDiff ℝ 2 fisherReaction ∧
      SatisfiesNonlinearPDE2D 0 1 0 1 1 1 1 (fun _ ↦ 0) (fun _ ↦ 0) fisherReaction
        fisherExactSol ∧
      SatisfiesNonlinearNeumannBC2D 0 1 0 1 1
        (fun y t ↦ fisherDerivXY 0 y t) (fun y t ↦ fisherDerivXY 1 y t)
        (fun x t ↦ fisherDerivXY x 0 t) (fun x t ↦ fisherDerivXY x 1 t) fisherExactSol := by
  have hu_cd : ContDiff ℝ ∞ (Function.uncurry fisherExactSol) := by
    have hg : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦
        1 + Real.exp (-(5 / 6) * q.2 + (Real.sqrt 3 / 6) * q.1.1 + (Real.sqrt 3 / 6) * q.1.2)) :=
      contDiff_const.add (Real.contDiff_exp.comp
        (((contDiff_const.mul contDiff_snd).add
          (contDiff_const.mul (contDiff_fst.comp contDiff_fst))).add
          (contDiff_const.mul (contDiff_snd.comp contDiff_fst))))
    exact (hg.inv (fun q ↦ ne_of_gt (add_pos zero_lt_one (Real.exp_pos _)))).pow 2
  have hu : MemC664 0 1 0 1 1 fisherExactSol := memC664_iff.mpr
    (memSmooth2D_of_contDiffOn_open 6 6 4 zero_lt_one zero_lt_one zero_lt_one
      isOpen_univ (subset_univ _) hu_cd.contDiffOn)
  have hr : ContDiff ℝ 2 fisherReaction := contDiff_id.mul (contDiff_const.sub contDiff_id)
  refine ⟨hu, hr, ?_, ?_⟩
  · rw [satisfiesNonlinearPDE2D_def]
    intro ⟨x, y⟩ hxy t ht
    obtain ⟨hxI, hyI, htI⟩ := mem_unit_Icc_of_rect hxy ht
    set z := -(5 / 6) * t + (Real.sqrt 3 / 6) * x + (Real.sqrt 3 / 6) * y
    set E := Real.exp z
    have hE_pos : 0 < E := Real.exp_pos z
    have hD0 : 1 + E ≠ 0 := by linarith
    have hut : wordDeriv2D 0 1 0 1 1 [.t] fisherExactSol (x, y) t =
        (5 / 3) * E / (1 + E) ^ 3 := by
      rw [wordDeriv2D_cons_t, wordDeriv2D_nil, pderivT_apply]; simp only [fisherExactSol_apply]
      have hg : HasDerivAt
          (fun s ↦ -(5 / 6) * s + (Real.sqrt 3 / 6) * x + (Real.sqrt 3 / 6) * y)
          (-(5 / 6)) t := by
        simpa using (((hasDerivAt_id t).const_mul (-(5 / 6 : ℝ))).add_const
          ((Real.sqrt 3 / 6) * x)).add_const ((Real.sqrt 3 / 6) * y)
      rw [dw_Icc zero_lt_one htI (hasDerivAt_one_add_exp_inv_sq hg)]; ring
    have huxx : wordDeriv2D 0 1 0 1 1 [.x, .x] fisherExactSol (x, y) t =
        (2 * E ^ 2 - E) / (6 * (1 + E) ^ 4) := by
      rw [wordDeriv2D_cons_x, pderivX_apply,
        derivWithin_congr (fun s hs ↦ fisher_wordDeriv_x hs) (fisher_wordDeriv_x hxI)]
      simp only [fisherDerivXY_apply]
      have hg : HasDerivAt
          (fun s ↦ -(5 / 6) * t + (Real.sqrt 3 / 6) * s + (Real.sqrt 3 / 6) * y)
          (Real.sqrt 3 / 6) x := by
        simpa using (((hasDerivAt_id x).const_mul (Real.sqrt 3 / 6)).const_add
          (-(5 / 6) * t)).add_const ((Real.sqrt 3 / 6) * y)
      rw [dw_Icc zero_lt_one hxI (hasDerivAt_fisher_deriv hg)]
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      rw [div_eq_div_iff (pow_ne_zero 4 hD0) (mul_ne_zero (by norm_num) (pow_ne_zero 4 hD0))]
      rw [show -(Real.sqrt 3 / 3) * (Real.sqrt 3 / 6) * E * (1 - 2 * E) * (6 * (1 + E) ^ 4) =
        -(Real.sqrt 3 ^ 2) / 3 * E * (1 - 2 * E) * (1 + E) ^ 4 by ring, hsq3]; ring
    have huyy : wordDeriv2D 0 1 0 1 1 [.y, .y] fisherExactSol (x, y) t =
        (2 * E ^ 2 - E) / (6 * (1 + E) ^ 4) := by
      rw [wordDeriv2D_cons_y, pderivY_apply,
        derivWithin_congr (fun s hs ↦ fisher_wordDeriv_y hs) (fisher_wordDeriv_y hyI)]
      simp only [fisherDerivXY_apply]
      have hg : HasDerivAt
          (fun s ↦ -(5 / 6) * t + (Real.sqrt 3 / 6) * x + (Real.sqrt 3 / 6) * s)
          (Real.sqrt 3 / 6) y := by
        simpa using ((hasDerivAt_id y).const_mul (Real.sqrt 3 / 6)).const_add
          (-(5 / 6) * t + (Real.sqrt 3 / 6) * x)
      rw [dw_Icc zero_lt_one hyI (hasDerivAt_fisher_deriv hg)]
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      rw [div_eq_div_iff (pow_ne_zero 4 hD0) (mul_ne_zero (by norm_num) (pow_ne_zero 4 hD0))]
      rw [show -(Real.sqrt 3 / 3) * (Real.sqrt 3 / 6) * E * (1 - 2 * E) * (6 * (1 + E) ^ 4) =
        -(Real.sqrt 3 ^ 2) / 3 * E * (1 - 2 * E) * (1 + E) ^ 4 by ring, hsq3]; ring
    simp only [hut, huxx, huyy, deriv_const', zero_mul, add_zero, one_mul, fisherReaction_apply,
      fisherExactSol_apply]
    change (5 / 3) * E / (1 + E) ^ 3 =
      (2 * E ^ 2 - E) / (6 * (1 + E) ^ 4) + (2 * E ^ 2 - E) / (6 * (1 + E) ^ 4) +
        (1 + E)⁻¹ ^ 2 * (1 - (1 + E)⁻¹ ^ 2)
    field_simp; ring
  · rw [satisfiesNonlinearNeumannBC2D_def]
    refine ⟨fun y _ t _ ↦ ⟨fisher_wordDeriv_x (left_mem_Icc.mpr zero_le_one),
        fisher_wordDeriv_x (right_mem_Icc.mpr zero_le_one)⟩,
      fun x _ t _ ↦ ⟨fisher_wordDeriv_y (left_mem_Icc.mpr zero_le_one),
        fisher_wordDeriv_y (right_mem_Icc.mpr zero_le_one)⟩⟩

/-- Fourth-order interior truncation and Neumann boundary consistency bounds for Example 4, Case I
(Fisher's equation), directly witnessing `nonlinearLocalTruncErr2D_order4` and
`neumann_{left,right,bottom,top}_order4_bound`. -/
theorem fisher_order4_witness :
    let α₁ : ℝ → ℝ → ℝ := fun y t ↦ fisherDerivXY 0 y t
    let α₂ : ℝ → ℝ → ℝ := fun y t ↦ fisherDerivXY 1 y t
    let β₁ : ℝ → ℝ → ℝ := fun x t ↦ fisherDerivXY x 0 t
    let β₂ : ℝ → ℝ → ℝ := fun x t ↦ fisherDerivXY x 1 t
    (∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n →
      stepRatio 1 (tauStep 1 n) (gridStep 0 1 m₁) = 1 / 6 →
      stepRatio 1 (tauStep 1 n) (gridStep 0 1 m₂) = 1 / 6 →
      ∀ k < n, ∀ ij ∈ omega2D m₁ m₂,
        |nonlinearLocalTruncErr2D 0 1 0 1 1 1 1 (fun _ ↦ 0) (fun _ ↦ 0) fisherReaction
          fisherExactSol m₁ m₂ n k ij| ≤
          C * (tauStep 1 n ^ 2 + gridStep 0 1 m₁ ^ 4 + gridStep 0 1 m₂ ^ 4)) ∧
    (∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 4 ≤ m₁ → 0 < m₂ → 0 < n →
      ∀ k, 1 ≤ k → k ≤ n → ∀ j : ℤ, 0 ≤ j → j ≤ m₂ →
        |leftNeumannOp5 (gridStep 0 1 m₁) (sampleGrid2D 0 1 0 1 1 m₁ m₂ n fisherExactSol k) j -
          α₁ (gridCoord 0 1 m₂ j) (gridTime 1 n k)| ≤ C * gridStep 0 1 m₁ ^ 4) ∧
    (∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 4 ≤ m₁ → 0 < m₂ → 0 < n →
      ∀ k, 1 ≤ k → k ≤ n → ∀ j : ℤ, 0 ≤ j → j ≤ m₂ →
        |rightNeumannOp5 (gridStep 0 1 m₁) m₁
          (sampleGrid2D 0 1 0 1 1 m₁ m₂ n fisherExactSol k) j -
          α₂ (gridCoord 0 1 m₂ j) (gridTime 1 n k)| ≤ C * gridStep 0 1 m₁ ^ 4) ∧
    (∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 4 ≤ m₂ → 0 < n →
      ∀ k, 1 ≤ k → k ≤ n → ∀ i : ℤ, 1 ≤ i → i ≤ (m₁ : ℤ) - 1 →
        |bottomNeumannOp5 (gridStep 0 1 m₂)
          (sampleGrid2D 0 1 0 1 1 m₁ m₂ n fisherExactSol k) i -
          β₁ (gridCoord 0 1 m₁ i) (gridTime 1 n k)| ≤ C * gridStep 0 1 m₂ ^ 4) ∧
    (∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 4 ≤ m₂ → 0 < n →
      ∀ k, 1 ≤ k → k ≤ n → ∀ i : ℤ, 1 ≤ i → i ≤ (m₁ : ℤ) - 1 →
        |topNeumannOp5 (gridStep 0 1 m₂) m₂
          (sampleGrid2D 0 1 0 1 1 m₁ m₂ n fisherExactSol k) i -
          β₂ (gridCoord 0 1 m₁ i) (gridTime 1 n k)| ≤ C * gridStep 0 1 m₂ ^ 4) := by
  obtain ⟨hu, hr, hpde, hbc⟩ := fisher_exact_witness
  have hu5 : MemSmooth2D 0 1 0 1 1 5 5 0 fisherExactSol := memSmooth2D_550_of_memC664 hu
  exact ⟨nonlinearLocalTruncErr2D_order4 zero_lt_one zero_lt_one zero_lt_one hu
      contDiff_const contDiff_const hr hpde,
    neumann_left_order4_bound zero_lt_one zero_lt_one zero_lt_one hu5 hbc,
    neumann_right_order4_bound zero_lt_one zero_lt_one zero_lt_one hu5 hbc,
    neumann_bottom_order4_bound zero_lt_one zero_lt_one zero_lt_one hu5 hbc,
    neumann_top_order4_bound zero_lt_one zero_lt_one zero_lt_one hu5 hbc⟩

/-- Chafee-Infante reaction term $r(v) = v(1 - v^2)$ in Example 4, Case II. -/
def chafeeInfanteReaction (v : ℝ) : ℝ :=
  v * (1 - v ^ 2)

theorem chafeeInfanteReaction_def : chafeeInfanteReaction = fun v ↦ v * (1 - v ^ 2) := by rfl

@[simp]
theorem chafeeInfanteReaction_apply (v : ℝ) : chafeeInfanteReaction v = v * (1 - v ^ 2) := by rfl

/-- Exact traveling-wave solution for the Chafee-Infante equation in Example 4, Case II. -/
noncomputable def chafeeInfanteExactSol (xy : ℝ × ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * Real.tanh (xy.1 / 4 + xy.2 / 4 + (3 / 4) * t) + 1 / 2

theorem chafeeInfanteExactSol_def : chafeeInfanteExactSol = fun xy t ↦
    (1 / 2) * Real.tanh (xy.1 / 4 + xy.2 / 4 + (3 / 4) * t) + 1 / 2 := by rfl

@[simp]
theorem chafeeInfanteExactSol_apply (xy : ℝ × ℝ) (t : ℝ) : chafeeInfanteExactSol xy t =
    (1 / 2) * Real.tanh (xy.1 / 4 + xy.2 / 4 + (3 / 4) * t) + 1 / 2 := by rfl

private lemma hasDerivAt_tanh (z : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh z ^ 2) z := by
  have h : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [h]; have hc0 : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
  refine ((Real.hasDerivAt_sinh z).div (Real.hasDerivAt_cosh z) hc0).congr_deriv ?_; dsimp only
  have hid : Real.cosh z ^ 2 - Real.sinh z ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq z; field_simp

private lemma contDiff_tanh : ContDiff ℝ ∞ Real.tanh := by
  rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

/-- Exact analytical PDE witness for the Chafee-Infante equation in Example 4 (,
Case II). -/
theorem chafeeInfante_exact_witness :
    MemC664 0 1 0 1 1 chafeeInfanteExactSol ∧
      ContDiff ℝ 2 chafeeInfanteReaction ∧
      SatisfiesNonlinearPDE2D 0 1 0 1 1 1 1 (fun _ ↦ 0) (fun _ ↦ 0) chafeeInfanteReaction
        chafeeInfanteExactSol := by
  have hu_cd : ContDiff ℝ ∞ (Function.uncurry chafeeInfanteExactSol) := by
    have harg : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 / 4 + q.1.2 / 4 + (3 / 4) * q.2) :=
      (((contDiff_fst.comp contDiff_fst).div_const 4).add
        ((contDiff_snd.comp contDiff_fst).div_const 4)).add (contDiff_const.mul contDiff_snd)
    exact (contDiff_const.mul (contDiff_tanh.comp harg)).add contDiff_const
  have hu : MemC664 0 1 0 1 1 chafeeInfanteExactSol := memC664_iff.mpr
    (memSmooth2D_of_contDiffOn_open 6 6 4 zero_lt_one zero_lt_one zero_lt_one
      isOpen_univ (subset_univ _) hu_cd.contDiffOn)
  have hr : ContDiff ℝ 2 chafeeInfanteReaction :=
    contDiff_id.mul (contDiff_const.sub (contDiff_id.pow 2))
  refine ⟨hu, hr, ?_⟩
  rw [satisfiesNonlinearPDE2D_def]
  intro ⟨x, y⟩ hxy t ht
  obtain ⟨hxI, hyI, htI⟩ := mem_unit_Icc_of_rect hxy ht
  have hux : ∀ s ∈ Icc (0 : ℝ) 1,
      wordDeriv2D 0 1 0 1 1 [.x] chafeeInfanteExactSol (s, y) t =
        (1 / 8) * (1 - Real.tanh (s / 4 + y / 4 + (3 / 4) * t) ^ 2) := fun s hs ↦ by
    rw [wordDeriv2D_cons_x, wordDeriv2D_nil, pderivX_apply]; simp only [chafeeInfanteExactSol_apply]
    have hg : HasDerivAt (fun r ↦ r / 4 + y / 4 + (3 / 4) * t) (1 / 4) s := by
      simpa using (((hasDerivAt_id s).div_const 4).add_const (y / 4)).add_const ((3 / 4) * t)
    have hcomp := (((hasDerivAt_tanh _).comp s hg).const_mul (1 / 2)).add_const (1 / 2)
    change derivWithin (fun r ↦ (1 / 2) * (Real.tanh ∘ (fun r ↦ r / 4 + y / 4 + (3 / 4) * t)) r +
      1 / 2) (Icc 0 1) s = _
    rw [dw_Icc zero_lt_one hs hcomp]; ring
  have huy : ∀ s ∈ Icc (0 : ℝ) 1,
      wordDeriv2D 0 1 0 1 1 [.y] chafeeInfanteExactSol (x, s) t =
        (1 / 8) * (1 - Real.tanh (x / 4 + s / 4 + (3 / 4) * t) ^ 2) := fun s hs ↦ by
    rw [wordDeriv2D_cons_y, wordDeriv2D_nil, pderivY_apply]; simp only [chafeeInfanteExactSol_apply]
    have hg : HasDerivAt (fun r ↦ x / 4 + r / 4 + (3 / 4) * t) (1 / 4) s := by
      simpa using (((hasDerivAt_id s).div_const 4).const_add (x / 4)).add_const ((3 / 4) * t)
    have hcomp := (((hasDerivAt_tanh _).comp s hg).const_mul (1 / 2)).add_const (1 / 2)
    change derivWithin (fun r ↦ (1 / 2) * (Real.tanh ∘ (fun r ↦ x / 4 + r / 4 + (3 / 4) * t)) r +
      1 / 2) (Icc 0 1) s = _
    rw [dw_Icc zero_lt_one hs hcomp]; ring
  have hut : wordDeriv2D 0 1 0 1 1 [.t] chafeeInfanteExactSol (x, y) t =
      (3 / 8) * (1 - Real.tanh (x / 4 + y / 4 + (3 / 4) * t) ^ 2) := by
    rw [wordDeriv2D_cons_t, wordDeriv2D_nil, pderivT_apply]; simp only [chafeeInfanteExactSol_apply]
    have hg : HasDerivAt (fun s ↦ x / 4 + y / 4 + (3 / 4) * s) (3 / 4) t := by
      simpa using ((hasDerivAt_id t).const_mul (3 / 4)).const_add (x / 4 + y / 4)
    have hcomp := (((hasDerivAt_tanh _).comp t hg).const_mul (1 / 2)).add_const (1 / 2)
    change derivWithin (fun s ↦ (1 / 2) * (Real.tanh ∘ (fun s ↦ x / 4 + y / 4 + (3 / 4) * s)) s +
      1 / 2) (Icc 0 1) t = _
    rw [dw_Icc zero_lt_one htI hcomp]; ring
  have huxx : wordDeriv2D 0 1 0 1 1 [.x, .x] chafeeInfanteExactSol (x, y) t =
      -(1 / 16) * Real.tanh (x / 4 + y / 4 + (3 / 4) * t) *
        (1 - Real.tanh (x / 4 + y / 4 + (3 / 4) * t) ^ 2) := by
    rw [wordDeriv2D_cons_x, pderivX_apply, derivWithin_congr hux (hux x hxI)]
    have hg : HasDerivAt (fun r ↦ r / 4 + y / 4 + (3 / 4) * t) (1 / 4) x := by
      simpa using (((hasDerivAt_id x).div_const 4).add_const (y / 4)).add_const ((3 / 4) * t)
    have htanh := (hasDerivAt_tanh (x / 4 + y / 4 + (3 / 4) * t)).comp x hg
    have hsq := ((htanh.mul htanh).const_sub (1 : ℝ)).const_mul (1 / 8)
    have heq : (fun r ↦ (1 / 8) * (1 - Real.tanh (r / 4 + y / 4 + (3 / 4) * t) ^ 2)) =
        fun r ↦ (1 / 8) * (1 - ((Real.tanh ∘ (fun r ↦ r / 4 + y / 4 + (3 / 4) * t)) *
          (Real.tanh ∘ (fun r ↦ r / 4 + y / 4 + (3 / 4) * t))) r) := by ext r; simp [sq]
    rw [heq, dw_Icc zero_lt_one hxI hsq]; dsimp only [Function.comp_apply]; ring
  have huyy : wordDeriv2D 0 1 0 1 1 [.y, .y] chafeeInfanteExactSol (x, y) t =
      -(1 / 16) * Real.tanh (x / 4 + y / 4 + (3 / 4) * t) *
        (1 - Real.tanh (x / 4 + y / 4 + (3 / 4) * t) ^ 2) := by
    rw [wordDeriv2D_cons_y, pderivY_apply, derivWithin_congr huy (huy y hyI)]
    have hg : HasDerivAt (fun r ↦ x / 4 + r / 4 + (3 / 4) * t) (1 / 4) y := by
      simpa using (((hasDerivAt_id y).div_const 4).const_add (x / 4)).add_const ((3 / 4) * t)
    have htanh := (hasDerivAt_tanh (x / 4 + y / 4 + (3 / 4) * t)).comp y hg
    have hsq := ((htanh.mul htanh).const_sub (1 : ℝ)).const_mul (1 / 8)
    have heq : (fun r ↦ (1 / 8) * (1 - Real.tanh (x / 4 + r / 4 + (3 / 4) * t) ^ 2)) =
        fun r ↦ (1 / 8) * (1 - ((Real.tanh ∘ (fun r ↦ x / 4 + r / 4 + (3 / 4) * t)) *
          (Real.tanh ∘ (fun r ↦ x / 4 + r / 4 + (3 / 4) * t))) r) := by ext r; simp [sq]
    rw [heq, dw_Icc zero_lt_one hyI hsq]; dsimp only [Function.comp_apply]; ring
  simp only [hut, huxx, huyy, deriv_const', zero_mul, add_zero, one_mul,
    chafeeInfanteReaction_apply, chafeeInfanteExactSol_apply]; ring

/-! ### Example 5: 2D Viscous Burgers' Equation (, lines 1124--1139) -/

/-- Quadratic Burgers flux $f(v) = g(v) = v^2 / 2$ in Example 5. -/
noncomputable def burgersFlux (v : ℝ) : ℝ :=
  v ^ 2 / 2

theorem burgersFlux_def : burgersFlux = fun v ↦ v ^ 2 / 2 := by rfl

@[simp]
theorem burgersFlux_apply (v : ℝ) : burgersFlux v = v ^ 2 / 2 := by rfl

/-- Exact Cole-Hopf solution for the 2D viscous Burgers' equation in Example 5. -/
noncomputable def burgersExactSol (μ : ℝ) (xy : ℝ × ℝ) (t : ℝ) : ℝ :=
  (2 * μ * Real.pi * Real.sin (Real.pi * (xy.1 + xy.2)) *
    Real.exp (-2 * μ * Real.pi ^ 2 * t)) /
    (2 + Real.cos (Real.pi * (xy.1 + xy.2)) * Real.exp (-2 * μ * Real.pi ^ 2 * t))

theorem burgersExactSol_def (μ : ℝ) : burgersExactSol μ = fun xy t ↦
    (2 * μ * Real.pi * Real.sin (Real.pi * (xy.1 + xy.2)) *
      Real.exp (-2 * μ * Real.pi ^ 2 * t)) /
      (2 + Real.cos (Real.pi * (xy.1 + xy.2)) * Real.exp (-2 * μ * Real.pi ^ 2 * t)) := by rfl

@[simp]
theorem burgersExactSol_apply (μ : ℝ) (xy : ℝ × ℝ) (t : ℝ) : burgersExactSol μ xy t =
    (2 * μ * Real.pi * Real.sin (Real.pi * (xy.1 + xy.2)) *
      Real.exp (-2 * μ * Real.pi ^ 2 * t)) /
      (2 + Real.cos (Real.pi * (xy.1 + xy.2)) * Real.exp (-2 * μ * Real.pi ^ 2 * t)) := by rfl

private lemma burgers_den_ge_one {μ : ℝ} (hμ : 0 < μ) (α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ 2 + Real.cos α * Real.exp (-2 * μ * Real.pi ^ 2 * t) := by
  have hle : Real.exp (-2 * μ * Real.pi ^ 2 * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hnonneg : 0 ≤ μ * Real.pi ^ 2 * t := mul_nonneg (mul_nonneg hμ.le (sq_nonneg Real.pi)) ht
    linarith
  have hpos : 0 < Real.exp (-2 * μ * Real.pi ^ 2 * t) := Real.exp_pos _
  have hmul : -Real.exp (-2 * μ * Real.pi ^ 2 * t) ≤
      Real.cos α * Real.exp (-2 * μ * Real.pi ^ 2 * t) := by
    simpa using mul_le_mul_of_nonneg_right (Real.neg_one_le_cos α) hpos.le
  linarith

private lemma burgers_spatial_deriv {μ w s₀ t : ℝ}
    (hden : 2 + Real.cos (Real.pi * (s₀ + w)) * Real.exp (-2 * μ * Real.pi ^ 2 * t) ≠ 0) :
    HasDerivAt
      (fun s ↦ (2 * μ * Real.pi * Real.sin (Real.pi * (s + w)) *
        Real.exp (-2 * μ * Real.pi ^ 2 * t)) /
        (2 + Real.cos (Real.pi * (s + w)) * Real.exp (-2 * μ * Real.pi ^ 2 * t)))
      (2 * μ * Real.pi ^ 2 * Real.exp (-2 * μ * Real.pi ^ 2 * t) *
        (2 * Real.cos (Real.pi * (s₀ + w)) + Real.exp (-2 * μ * Real.pi ^ 2 * t)) /
        (2 + Real.cos (Real.pi * (s₀ + w)) * Real.exp (-2 * μ * Real.pi ^ 2 * t)) ^ 2) s₀ := by
  set E := Real.exp (-2 * μ * Real.pi ^ 2 * t)
  have hα : HasDerivAt (fun s ↦ Real.pi * (s + w)) Real.pi s₀ := by
    simpa using (((hasDerivAt_id s₀).add_const w).const_mul Real.pi)
  have hS : HasDerivAt (fun s ↦ Real.sin (Real.pi * (s + w)))
      (Real.cos (Real.pi * (s₀ + w)) * Real.pi) s₀ := (Real.hasDerivAt_sin _).comp s₀ hα
  have hC : HasDerivAt (fun s ↦ Real.cos (Real.pi * (s + w)))
      (-Real.sin (Real.pi * (s₀ + w)) * Real.pi) s₀ := (Real.hasDerivAt_cos _).comp s₀ hα
  have hnum : HasDerivAt (fun s ↦ 2 * μ * Real.pi * Real.sin (Real.pi * (s + w)) * E)
      (2 * μ * Real.pi * (Real.cos (Real.pi * (s₀ + w)) * Real.pi) * E) s₀ :=
    (hS.const_mul (2 * μ * Real.pi)).mul_const E
  have hd : HasDerivAt (fun s ↦ 2 + Real.cos (Real.pi * (s + w)) * E)
      (-Real.sin (Real.pi * (s₀ + w)) * Real.pi * E) s₀ :=
    (hC.mul_const E).const_add (2 : ℝ)
  refine (hnum.div hd hden).congr_deriv ?_
  have htrig : Real.cos (Real.pi * (s₀ + w)) ^ 2 + Real.sin (Real.pi * (s₀ + w)) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  rw [div_eq_div_iff (pow_ne_zero 2 hden) (pow_ne_zero 2 hden)]
  have hnum_eq :
      2 * μ * Real.pi * (Real.cos (Real.pi * (s₀ + w)) * Real.pi) * E *
          (2 + Real.cos (Real.pi * (s₀ + w)) * E) -
        2 * μ * Real.pi * Real.sin (Real.pi * (s₀ + w)) * E *
          (-Real.sin (Real.pi * (s₀ + w)) * Real.pi * E) =
        2 * μ * Real.pi ^ 2 * E * (2 * Real.cos (Real.pi * (s₀ + w)) + E) := by
    calc 2 * μ * Real.pi * (Real.cos (Real.pi * (s₀ + w)) * Real.pi) * E *
            (2 + Real.cos (Real.pi * (s₀ + w)) * E) -
          2 * μ * Real.pi * Real.sin (Real.pi * (s₀ + w)) * E *
            (-Real.sin (Real.pi * (s₀ + w)) * Real.pi * E)
        = 2 * μ * Real.pi ^ 2 * E * (2 * Real.cos (Real.pi * (s₀ + w)) +
            (Real.cos (Real.pi * (s₀ + w)) ^ 2 + Real.sin (Real.pi * (s₀ + w)) ^ 2) * E) := by ring
      _ = 2 * μ * Real.pi ^ 2 * E * (2 * Real.cos (Real.pi * (s₀ + w)) + E) := by
        rw [htrig, one_mul]
  rw [hnum_eq]

private lemma burgers_spatial_second_deriv {μ w s₀ t : ℝ}
    (hden : 2 + Real.cos (Real.pi * (s₀ + w)) * Real.exp (-2 * μ * Real.pi ^ 2 * t) ≠ 0) :
    HasDerivAt
      (fun s ↦ 2 * μ * Real.pi ^ 2 * Real.exp (-2 * μ * Real.pi ^ 2 * t) *
        (2 * Real.cos (Real.pi * (s + w)) + Real.exp (-2 * μ * Real.pi ^ 2 * t)) /
        (2 + Real.cos (Real.pi * (s + w)) * Real.exp (-2 * μ * Real.pi ^ 2 * t)) ^ 2)
      (4 * μ * Real.pi ^ 3 * Real.sin (Real.pi * (s₀ + w)) *
        Real.exp (-2 * μ * Real.pi ^ 2 * t) *
        (Real.exp (-2 * μ * Real.pi ^ 2 * t) ^ 2 +
          Real.cos (Real.pi * (s₀ + w)) * Real.exp (-2 * μ * Real.pi ^ 2 * t) - 2) /
        (2 + Real.cos (Real.pi * (s₀ + w)) * Real.exp (-2 * μ * Real.pi ^ 2 * t)) ^ 3) s₀ := by
  set E := Real.exp (-2 * μ * Real.pi ^ 2 * t)
  have hα : HasDerivAt (fun s ↦ Real.pi * (s + w)) Real.pi s₀ := by
    simpa using (((hasDerivAt_id s₀).add_const w).const_mul Real.pi)
  have hC : HasDerivAt (fun s ↦ Real.cos (Real.pi * (s + w)))
      (-Real.sin (Real.pi * (s₀ + w)) * Real.pi) s₀ := (Real.hasDerivAt_cos _).comp s₀ hα
  have hnum : HasDerivAt
      (fun s ↦ 2 * μ * Real.pi ^ 2 * E * (2 * Real.cos (Real.pi * (s + w)) + E))
      (2 * μ * Real.pi ^ 2 * E * (2 * (-Real.sin (Real.pi * (s₀ + w)) * Real.pi))) s₀ :=
    ((hC.const_mul 2).add_const E).const_mul _
  have hd1 : HasDerivAt (fun s ↦ 2 + Real.cos (Real.pi * (s + w)) * E)
      (-Real.sin (Real.pi * (s₀ + w)) * Real.pi * E) s₀ := (hC.mul_const E).const_add (2 : ℝ)
  have hd : HasDerivAt (fun s ↦ (2 + Real.cos (Real.pi * (s + w)) * E) ^ 2)
      (2 * (2 + Real.cos (Real.pi * (s₀ + w)) * E) *
        (-Real.sin (Real.pi * (s₀ + w)) * Real.pi * E)) s₀ := by convert hd1.pow 2 using 1; ring
  refine (hnum.div hd (pow_ne_zero 2 hden)).congr_deriv ?_; field_simp; ring

/-- Exact analytical witness for the 2D viscous Burgers' equation in Example 5:
uniform denominator positivity, $\mathcal{C}^{6,6,4}$ smoothness on $[0, 1]^2 \times [0, 1]$,
$\mathcal{C}^3$ flux smoothness, and exact PDE satisfaction for all $\mu > 0$. -/
theorem burgers_exact_witness {μ : ℝ} (hμ : 0 < μ) :
    (∀ (xy : ℝ × ℝ) (t : ℝ), 0 ≤ t →
      1 ≤ 2 + Real.cos (Real.pi * (xy.1 + xy.2)) * Real.exp (-2 * μ * Real.pi ^ 2 * t)) ∧
    MemC664 0 1 0 1 1 (burgersExactSol μ) ∧
    ContDiff ℝ 3 burgersFlux ∧
    SatisfiesNonlinearPDE2D 0 1 0 1 1 μ μ burgersFlux burgersFlux (fun _ ↦ 0)
      (burgersExactSol μ) := by
  have hden_ge := fun (xy : ℝ × ℝ) (t : ℝ) (ht : 0 ≤ t) ↦
    burgers_den_ge_one hμ (Real.pi * (xy.1 + xy.2)) ht
  let S : Set ((ℝ × ℝ) × ℝ) := {q | Real.exp (-2 * μ * Real.pi ^ 2 * q.2) < 2}
  have hS_open : IsOpen S := isOpen_Iio.preimage
    (Real.continuous_exp.comp (continuous_const.mul continuous_snd))
  have hS_sub : closedCylinder2D 0 1 0 1 1 ⊆ S := by
    intro q hq; have hq_t : 0 ≤ q.2 := (mem_closedCylinder2D_iff.mp hq).2.1
    have hle : Real.exp (-2 * μ * Real.pi ^ 2 * q.2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hnonneg : 0 ≤ μ * Real.pi ^ 2 * q.2 :=
        mul_nonneg (mul_nonneg hμ.le (sq_nonneg Real.pi)) hq_t
      linarith
    change Real.exp (-2 * μ * Real.pi ^ 2 * q.2) < 2; linarith
  have hS_den : ∀ q ∈ S,
      2 + Real.cos (Real.pi * (q.1.1 + q.1.2)) * Real.exp (-2 * μ * Real.pi ^ 2 * q.2) ≠ 0 := by
    intro q hq
    have hE_lt : Real.exp (-2 * μ * Real.pi ^ 2 * q.2) < 2 := hq
    have hE_pos : 0 < Real.exp (-2 * μ * Real.pi ^ 2 * q.2) := Real.exp_pos _
    have hmul : -Real.exp (-2 * μ * Real.pi ^ 2 * q.2) ≤
        Real.cos (Real.pi * (q.1.1 + q.1.2)) * Real.exp (-2 * μ * Real.pi ^ 2 * q.2) := by
      simpa using mul_le_mul_of_nonneg_right (Real.neg_one_le_cos _) hE_pos.le
    linarith
  have hu_cd : ContDiffOn ℝ ∞ (Function.uncurry (burgersExactSol μ)) S := by
    have hx : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1) := contDiff_fst.comp contDiff_fst
    have hy : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2) := contDiff_snd.comp contDiff_fst
    have hα : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ Real.pi * (q.1.1 + q.1.2)) :=
      contDiff_const.mul (hx.add hy)
    have hE : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ Real.exp (-2 * μ * Real.pi ^ 2 * q.2)) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)
    have hnum : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦
        2 * μ * Real.pi * Real.sin (Real.pi * (q.1.1 + q.1.2)) *
          Real.exp (-2 * μ * Real.pi ^ 2 * q.2)) :=
      ((contDiff_const.mul (Real.contDiff_sin.comp hα)).mul hE)
    have hden : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦
        2 + Real.cos (Real.pi * (q.1.1 + q.1.2)) * Real.exp (-2 * μ * Real.pi ^ 2 * q.2)) :=
      contDiff_const.add ((Real.contDiff_cos.comp hα).mul hE)
    exact hnum.contDiffOn.div hden.contDiffOn hS_den
  have hu : MemC664 0 1 0 1 1 (burgersExactSol μ) := memC664_iff.mpr
    (memSmooth2D_of_contDiffOn_open 6 6 4 zero_lt_one zero_lt_one zero_lt_one hS_open hS_sub hu_cd)
  have hf : ContDiff ℝ 3 burgersFlux := (contDiff_id.pow 2).div_const 2
  have hdf : ∀ v : ℝ, deriv burgersFlux v = v := fun v ↦ by
    have h : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) v v := by
      simpa using (hasDerivAt_pow 2 v).div_const 2
    simp [burgersFlux_def, h.deriv]
  refine ⟨hden_ge, hu, hf, ?_⟩
  rw [satisfiesNonlinearPDE2D_def]
  intro ⟨x, y⟩ hxy t ht
  obtain ⟨hxI, hyI, htI⟩ := mem_unit_Icc_of_rect hxy ht
  have hden0 : ∀ w s, 2 + Real.cos (Real.pi * (s + w)) *
      Real.exp (-2 * μ * Real.pi ^ 2 * t) ≠ 0 :=
    fun w s ↦ by linarith [burgers_den_ge_one hμ (Real.pi * (s + w)) htI.1]
  have hux : ∀ s ∈ Icc (0 : ℝ) 1,
      wordDeriv2D 0 1 0 1 1 [.x] (burgersExactSol μ) (s, y) t =
        2 * μ * Real.pi ^ 2 * Real.exp (-2 * μ * Real.pi ^ 2 * t) *
          (2 * Real.cos (Real.pi * (s + y)) + Real.exp (-2 * μ * Real.pi ^ 2 * t)) /
          (2 + Real.cos (Real.pi * (s + y)) * Real.exp (-2 * μ * Real.pi ^ 2 * t)) ^ 2 :=
    fun s hs ↦ by
      rw [wordDeriv2D_cons_x, wordDeriv2D_nil, pderivX_apply]
      exact dw_Icc zero_lt_one hs (burgers_spatial_deriv (hden0 y s))
  have huy : ∀ s ∈ Icc (0 : ℝ) 1,
      wordDeriv2D 0 1 0 1 1 [.y] (burgersExactSol μ) (x, s) t =
        2 * μ * Real.pi ^ 2 * Real.exp (-2 * μ * Real.pi ^ 2 * t) *
          (2 * Real.cos (Real.pi * (x + s)) + Real.exp (-2 * μ * Real.pi ^ 2 * t)) /
          (2 + Real.cos (Real.pi * (x + s)) * Real.exp (-2 * μ * Real.pi ^ 2 * t)) ^ 2 :=
    fun s hs ↦ by
      rw [wordDeriv2D_cons_y, wordDeriv2D_nil, pderivY_apply]
      have heq : (fun r ↦ burgersExactSol μ (x, r) t) = fun r ↦
          (2 * μ * Real.pi * Real.sin (Real.pi * (r + x)) *
            Real.exp (-2 * μ * Real.pi ^ 2 * t)) /
            (2 + Real.cos (Real.pi * (r + x)) * Real.exp (-2 * μ * Real.pi ^ 2 * t)) := by
        ext r; simp only [burgersExactSol_apply, add_comm x r]
      rw [heq]
      have hd := burgers_spatial_deriv (by simpa [add_comm y x] using hden0 x s)
      simpa only [add_comm s x] using dw_Icc zero_lt_one hs hd
  have huxx : wordDeriv2D 0 1 0 1 1 [.x, .x] (burgersExactSol μ) (x, y) t =
      4 * μ * Real.pi ^ 3 * Real.sin (Real.pi * (x + y)) * Real.exp (-2 * μ * Real.pi ^ 2 * t) *
        (Real.exp (-2 * μ * Real.pi ^ 2 * t) ^ 2 +
          Real.cos (Real.pi * (x + y)) * Real.exp (-2 * μ * Real.pi ^ 2 * t) - 2) /
        (2 + Real.cos (Real.pi * (x + y)) * Real.exp (-2 * μ * Real.pi ^ 2 * t)) ^ 3 := by
    rw [wordDeriv2D_cons_x, pderivX_apply, derivWithin_congr hux (hux x hxI)]
    exact dw_Icc zero_lt_one hxI (burgers_spatial_second_deriv (hden0 y x))
  have huyy : wordDeriv2D 0 1 0 1 1 [.y, .y] (burgersExactSol μ) (x, y) t =
      4 * μ * Real.pi ^ 3 * Real.sin (Real.pi * (x + y)) * Real.exp (-2 * μ * Real.pi ^ 2 * t) *
        (Real.exp (-2 * μ * Real.pi ^ 2 * t) ^ 2 +
          Real.cos (Real.pi * (x + y)) * Real.exp (-2 * μ * Real.pi ^ 2 * t) - 2) /
        (2 + Real.cos (Real.pi * (x + y)) * Real.exp (-2 * μ * Real.pi ^ 2 * t)) ^ 3 := by
    rw [wordDeriv2D_cons_y, pderivY_apply, derivWithin_congr huy (huy y hyI)]
    have heq : (fun s ↦ 2 * μ * Real.pi ^ 2 * Real.exp (-2 * μ * Real.pi ^ 2 * t) *
          (2 * Real.cos (Real.pi * (x + s)) + Real.exp (-2 * μ * Real.pi ^ 2 * t)) /
          (2 + Real.cos (Real.pi * (x + s)) * Real.exp (-2 * μ * Real.pi ^ 2 * t)) ^ 2) =
        fun s ↦ 2 * μ * Real.pi ^ 2 * Real.exp (-2 * μ * Real.pi ^ 2 * t) *
          (2 * Real.cos (Real.pi * (s + x)) + Real.exp (-2 * μ * Real.pi ^ 2 * t)) /
          (2 + Real.cos (Real.pi * (s + x)) * Real.exp (-2 * μ * Real.pi ^ 2 * t)) ^ 2 := by
      ext s; simp only [add_comm x s]
    rw [heq]
    have hd := burgers_spatial_second_deriv (w := x) (s₀ := y)
      (by simpa [add_comm y x] using hden0 x y)
    simpa only [add_comm y x] using dw_Icc zero_lt_one hyI hd
  have hne : 2 + Real.cos (Real.pi * (x + y)) * Real.exp (-2 * μ * Real.pi ^ 2 * t) ≠ 0 :=
    hden0 y x
  have hut : wordDeriv2D 0 1 0 1 1 [.t] (burgersExactSol μ) (x, y) t =
      -8 * μ ^ 2 * Real.pi ^ 3 * Real.sin (Real.pi * (x + y)) *
        Real.exp (-2 * μ * Real.pi ^ 2 * t) /
        (2 + Real.cos (Real.pi * (x + y)) * Real.exp (-2 * μ * Real.pi ^ 2 * t)) ^ 2 := by
    rw [wordDeriv2D_cons_t, wordDeriv2D_nil, pderivT_apply]; simp only [burgersExactSol_apply]
    have hlin : HasDerivAt (fun s ↦ -2 * μ * Real.pi ^ 2 * s) (-2 * μ * Real.pi ^ 2) t :=
      ((hasDerivAt_id t).const_mul (-2 * μ * Real.pi ^ 2)).congr_deriv (mul_one _)
    have hE : HasDerivAt (fun s ↦ Real.exp (-2 * μ * Real.pi ^ 2 * s))
        (-2 * μ * Real.pi ^ 2 * Real.exp (-2 * μ * Real.pi ^ 2 * t)) t := by
      simpa [mul_comm] using hlin.exp
    have hnum : HasDerivAt
        (fun s ↦ 2 * μ * Real.pi * Real.sin (Real.pi * (x + y)) *
          Real.exp (-2 * μ * Real.pi ^ 2 * s))
        (2 * μ * Real.pi * Real.sin (Real.pi * (x + y)) *
          (-2 * μ * Real.pi ^ 2 * Real.exp (-2 * μ * Real.pi ^ 2 * t))) t := hE.const_mul _
    have hden : HasDerivAt
        (fun s ↦ 2 + Real.cos (Real.pi * (x + y)) * Real.exp (-2 * μ * Real.pi ^ 2 * s))
        (Real.cos (Real.pi * (x + y)) *
          (-2 * μ * Real.pi ^ 2 * Real.exp (-2 * μ * Real.pi ^ 2 * t))) t :=
      (hE.const_mul (Real.cos (Real.pi * (x + y)))).const_add (2 : ℝ)
    have hquot : HasDerivAt
        (fun s ↦ (2 * μ * Real.pi * Real.sin (Real.pi * (x + y)) *
          Real.exp (-2 * μ * Real.pi ^ 2 * s)) /
          (2 + Real.cos (Real.pi * (x + y)) * Real.exp (-2 * μ * Real.pi ^ 2 * s)))
        _ t := hnum.div hden hne
    rw [dw_Icc zero_lt_one htI hquot]; field_simp; ring
  rw [hut, hux x hxI, huy y hyI, huxx, huyy, hdf, burgersExactSol_apply]; field_simp; ring

/-- Uniform fourth-order consistency witness for Example 5, Cases I (`μ = 1`)
and II (`μ = 1 / 100`): `C₁, C₂ ≥ 0` witness both the full `nonlinearLocalTruncErr2D_order4`
bound over all `r_x = r_y = 1/6` grids and the Table 7a refinement families
`(10 * K, 10 * K, 600 * K ^ 2)` and `(10 * K, 10 * K, 6 * K ^ 2)` for every `K ≥ 1`. -/
theorem burgers_case1_and_case2_witness :
    (∃ C₁ ≥ 0,
      (∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n →
        stepRatio 1 (tauStep 1 n) (gridStep 0 1 m₁) = 1 / 6 →
        stepRatio 1 (tauStep 1 n) (gridStep 0 1 m₂) = 1 / 6 →
        ∀ k < n, ∀ ij ∈ omega2D m₁ m₂,
          |nonlinearLocalTruncErr2D 0 1 0 1 1 1 1 burgersFlux burgersFlux (fun _ ↦ 0)
            (burgersExactSol 1) m₁ m₂ n k ij| ≤
            C₁ * (tauStep 1 n ^ 2 + gridStep 0 1 m₁ ^ 4 + gridStep 0 1 m₂ ^ 4)) ∧
      (∀ K : ℕ, 0 < K →
        stepRatio 1 (tauStep 1 (600 * K ^ 2)) (gridStep 0 1 (10 * K)) = 1 / 6 ∧
        stepRatio 1 (tauStep 1 (600 * K ^ 2)) (gridStep 0 1 (10 * K)) = 1 / 6 ∧
        ∀ k < 600 * K ^ 2, ∀ ij ∈ omega2D (10 * K) (10 * K),
          |nonlinearLocalTruncErr2D 0 1 0 1 1 1 1 burgersFlux burgersFlux (fun _ ↦ 0)
            (burgersExactSol 1) (10 * K) (10 * K) (600 * K ^ 2) k ij| ≤
            C₁ * (tauStep 1 (600 * K ^ 2) ^ 2 + gridStep 0 1 (10 * K) ^ 4 +
              gridStep 0 1 (10 * K) ^ 4))) ∧
    (∃ C₂ ≥ 0,
      (∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n →
        stepRatio (1 / 100) (tauStep 1 n) (gridStep 0 1 m₁) = 1 / 6 →
        stepRatio (1 / 100) (tauStep 1 n) (gridStep 0 1 m₂) = 1 / 6 →
        ∀ k < n, ∀ ij ∈ omega2D m₁ m₂,
          |nonlinearLocalTruncErr2D 0 1 0 1 1 (1 / 100) (1 / 100) burgersFlux burgersFlux
            (fun _ ↦ 0) (burgersExactSol (1 / 100)) m₁ m₂ n k ij| ≤
            C₂ * (tauStep 1 n ^ 2 + gridStep 0 1 m₁ ^ 4 + gridStep 0 1 m₂ ^ 4)) ∧
      (∀ K : ℕ, 0 < K →
        stepRatio (1 / 100) (tauStep 1 (6 * K ^ 2)) (gridStep 0 1 (10 * K)) = 1 / 6 ∧
        stepRatio (1 / 100) (tauStep 1 (6 * K ^ 2)) (gridStep 0 1 (10 * K)) = 1 / 6 ∧
        ∀ k < 6 * K ^ 2, ∀ ij ∈ omega2D (10 * K) (10 * K),
          |nonlinearLocalTruncErr2D 0 1 0 1 1 (1 / 100) (1 / 100) burgersFlux burgersFlux
            (fun _ ↦ 0) (burgersExactSol (1 / 100)) (10 * K) (10 * K) (6 * K ^ 2) k ij| ≤
            C₂ * (tauStep 1 (6 * K ^ 2) ^ 2 + gridStep 0 1 (10 * K) ^ 4 +
              gridStep 0 1 (10 * K) ^ 4))) := by
  constructor
  · have hr1_0 : stepRatio 1 (tauStep 1 600) (gridStep 0 1 10) = 1 / 6 := by
      simp [stepRatio_def, tauStep_def, gridStep_def]; norm_num
    obtain ⟨_, hu1, hf, hpde1⟩ := burgers_exact_witness (μ := 1) zero_lt_one
    obtain ⟨C₁, hC₁, h⟩ := nonlinearLocalTruncErr2D_order4 zero_lt_one zero_lt_one zero_lt_one
      hu1 hf hf contDiff_const hpde1
    refine ⟨C₁, hC₁, h, fun K hK ↦ ?_⟩
    have hr1 := stepRatio_scale hK hr1_0
    exact ⟨hr1, hr1, fun k hk ij hij ↦ h (10 * K) (10 * K) (600 * K ^ 2)
      (Nat.mul_pos (by omega : 0 < 10) hK) (Nat.mul_pos (by omega : 0 < 10) hK)
      (nat_mul_sq_pos 600 (by omega) hK) hr1 hr1 k hk ij hij⟩
  · have hr2_0 : stepRatio (1 / 100) (tauStep 1 6) (gridStep 0 1 10) = 1 / 6 := by
      simp [stepRatio_def, tauStep_def, gridStep_def]; norm_num
    obtain ⟨_, hu2, hf, hpde2⟩ := burgers_exact_witness (μ := 1 / 100) (by norm_num)
    obtain ⟨C₂, hC₂, h⟩ := nonlinearLocalTruncErr2D_order4 zero_lt_one zero_lt_one zero_lt_one
      hu2 hf hf contDiff_const hpde2
    refine ⟨C₂, hC₂, h, fun K hK ↦ ?_⟩
    have hr2 := stepRatio_scale hK hr2_0
    exact ⟨hr2, hr2, fun k hk ij hij ↦ h (10 * K) (10 * K) (6 * K ^ 2)
      (Nat.mul_pos (by omega : 0 < 10) hK) (Nat.mul_pos (by omega : 0 < 10) hK)
      (nat_mul_sq_pos 6 (by omega) hK) hr2 hr2 k hk ij hij⟩

/-! ### Example 6: Nonlinear Fluxes & S-Shape Two-Phase Flow (, lines 1235--1275) -/

/-- Case I $x$-flux $f(v) = v + v^2$ in Example 6. -/
def example6FluxF1 (v : ℝ) : ℝ :=
  v + v ^ 2

theorem example6FluxF1_def : example6FluxF1 = fun v ↦ v + v ^ 2 := by rfl

@[simp]
theorem example6FluxF1_apply (v : ℝ) : example6FluxF1 v = v + v ^ 2 := by rfl

/-- Case I $y$-flux $g(v) = (v - 1/4)^3$ in Example 6. -/
noncomputable def example6FluxG1 (v : ℝ) : ℝ :=
  (v - 1 / 4) ^ 3

theorem example6FluxG1_def : example6FluxG1 = fun v ↦ (v - 1 / 4) ^ 3 := by rfl

@[simp]
theorem example6FluxG1_apply (v : ℝ) : example6FluxG1 v = (v - 1 / 4) ^ 3 := by rfl

/-- Case I fluxes in Example 6 have $\mathcal{C}^3$ regularity. -/
theorem example6_case1_fluxes :
    ContDiff ℝ 3 example6FluxF1 ∧ ContDiff ℝ 3 example6FluxG1 :=
  ⟨contDiff_id.add (contDiff_id.pow 2), (contDiff_id.sub contDiff_const).pow 3⟩

/-- Case II S-shape $y$-flux $g(v) = v^2 / (v^2 + (1 - v)^2)$ in Example 6. -/
noncomputable def example6FluxG2 (v : ℝ) : ℝ :=
  v ^ 2 / (v ^ 2 + (1 - v) ^ 2)

theorem example6FluxG2_def : example6FluxG2 = fun v ↦ v ^ 2 / (v ^ 2 + (1 - v) ^ 2) := by rfl

@[simp]
theorem example6FluxG2_apply (v : ℝ) :
    example6FluxG2 v = v ^ 2 / (v ^ 2 + (1 - v) ^ 2) := by rfl

/-- Case II S-shape $x$-flux $f(v) = g(v) (1 - 5(1 - v)^2)$ in Example 6. -/
noncomputable def example6FluxF2 (v : ℝ) : ℝ :=
  example6FluxG2 v * (1 - 5 * (1 - v) ^ 2)

theorem example6FluxF2_def :
    example6FluxF2 = fun v ↦ example6FluxG2 v * (1 - 5 * (1 - v) ^ 2) := by rfl

@[simp]
theorem example6FluxF2_apply (v : ℝ) :
    example6FluxF2 v = example6FluxG2 v * (1 - 5 * (1 - v) ^ 2) := by rfl

/-- Case II two-phase flow fluxes in Example 6: uniform denominator lower
bound $1/2 \le v^2 + (1 - v)^2$, $\mathcal{C}^3$ regularity, and endpoint values
$f(0) = g(0) = 0$ and $f(1) = g(1) = 1$. -/
theorem example6_case2_fluxes :
    (∀ v : ℝ, 1 / 2 ≤ v ^ 2 + (1 - v) ^ 2) ∧
      ContDiff ℝ 3 example6FluxG2 ∧
      ContDiff ℝ 3 example6FluxF2 ∧
      example6FluxF2 0 = 0 ∧ example6FluxG2 0 = 0 ∧
      example6FluxF2 1 = 1 ∧ example6FluxG2 1 = 1 := by
  have hden : ∀ v : ℝ, 1 / 2 ≤ v ^ 2 + (1 - v) ^ 2 := fun v ↦ by nlinarith [sq_nonneg (2 * v - 1)]
  have hg2 : ContDiff ℝ 3 example6FluxG2 :=
    (contDiff_id.pow 2).div ((contDiff_id.pow 2).add ((contDiff_const.sub contDiff_id).pow 2))
      fun v ↦ by linarith [hden v]
  have hf2 : ContDiff ℝ 3 example6FluxF2 :=
    hg2.mul (contDiff_const.sub (contDiff_const.mul ((contDiff_const.sub contDiff_id).pow 2)))
  refine ⟨hden, hg2, hf2, ?_, ?_, ?_, ?_⟩ <;> norm_num

end Papers.arxiv_2205_05864
