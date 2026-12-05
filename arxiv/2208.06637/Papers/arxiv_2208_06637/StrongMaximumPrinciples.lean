module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuanyang Hu and Chengxia Lei, "Monotone methods for semilinear parabolic and elliptic equations on
graphs", arXiv:2208.06637 (2022-08-13), https://arxiv.org/abs/2208.06637. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_06637.Eigenvalues
public import Papers.arxiv_2208_06637.WeakMaximumPrinciples

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Heat Kernels and Parabolic Strong Maximum Principles (`arxiv-2208.06637`)

Spectral heat kernels and strong maximum principles for parabolic initial-boundary value problems
(Dirichlet and Neumann) and parabolic Cauchy problems on finite connected weighted graphs
$G = (V, E)$ and induced subgraph domains $\Omega \subseteq V$.

## Main declarations

- **Dirichlet heat kernel**: `dirichletHeatKernel`, `dirichletHeatKernel_def`,
  `continuous_dirichletHeatKernel`, `dirichletHeatKernel_boundary_zero`,
  `dirichletHeatKernel_hasDerivAt`, `dirichletHeatKernel_zero`, `dirichletHeatKernel_nonneg`,
  `dirichletHeatKernel_pos`.
- **Neumann heat kernel**: `neumannHeatKernel`, `neumannHeatKernel_def`,
  `continuous_neumannHeatKernel`, `normalDeriv_neumannHeatKernel`, `neumannHeatKernel_hasDerivAt`,
  `neumannHeatKernel_zero`, `neumannHeatKernel_nonneg`, `neumannHeatKernel_pos`.
- **Whole-graph heat kernel**: `wholeHeatKernel`, `wholeHeatKernel_def`,
  `continuous_wholeHeatKernel`, `wholeHeatKernel_hasDerivAt`, `wholeHeatKernel_zero`,
  `wholeHeatKernel_nonneg`, `wholeHeatKernel_pos`, `wholeHeatKernel_sum_eq_one`,
  `wholeHeatKernel_linear_exp_sol`.
- **Strong maximum principles**: `parabolic_ibv_strong_max_principle`,
  `parabolic_ibv_strong_max_principle_dirichlet`, `parabolic_ibv_strong_max_principle_neumann`,
  `parabolic_cauchy_strong_max_principle`.

## Source correspondence

Section 3.2 of `sx1f.tex`, together
with the linear exponential heat-kernel solution identity used in Section 5.2.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_06637

open SimpleGraph
open scoped Topology

/-! ### Private Helpers for Spectral Kernels, Linearity, and Zero Propagation -/

section Helpers

variable {V : Type*}

private lemma laplacianOmega_finset_sum [Fintype V] {ι : Type*} {G : SimpleGraph V}
    {Ω : Finset V} {ω : V → V → ℝ} {μ : V → ℝ} (s : Finset ι) (f : ι → V → ℝ) (x : V) :
    laplacianOmega G Ω ω μ (fun z ↦ ∑ i ∈ s, f i z) x =
      ∑ i ∈ s, laplacianOmega G Ω ω μ (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun z ↦ ∑ i ∈ insert a s, f i z) = f a + fun z ↦ ∑ i ∈ s, f i z from
      funext fun z ↦ Finset.sum_insert ha, laplacianOmega_add, ih, Finset.sum_insert ha]

private lemma laplacianV_finset_sum [Fintype V] {ι : Type*} {ω : V → V → ℝ} {μ : V → ℝ}
    (s : Finset ι) (f : ι → V → ℝ) (x : V) :
    laplacianV ω μ (fun z ↦ ∑ i ∈ s, f i z) x = ∑ i ∈ s, laplacianV ω μ (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun z ↦ ∑ i ∈ insert a s, f i z) = f a + fun z ↦ ∑ i ∈ s, f i z from
      funext fun z ↦ Finset.sum_insert ha, laplacianV_add, ih, Finset.sum_insert ha]

private lemma normalDeriv_finset_sum {ι : Type*} {Ω : Finset V} {ω : V → V → ℝ} {μ : V → ℝ}
    (s : Finset ι) (f : ι → V → ℝ) (z : V) :
    normalDeriv Ω ω μ (fun y ↦ ∑ i ∈ s, f i y) z = ∑ i ∈ s, normalDeriv Ω ω μ (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y from
      funext fun y ↦ Finset.sum_insert ha, normalDeriv_add, ih, Finset.sum_insert ha]

private lemma boundaryOp_finset_sum {ι : Type*} {bc : BoundaryCondition} {Ω : Finset V}
    {ω : V → V → ℝ} {μ : V → ℝ} (s : Finset ι) (f : ι → V → ℝ) (z : V) :
    boundaryOp bc Ω ω μ (fun y ↦ ∑ i ∈ s, f i y) z =
      ∑ i ∈ s, boundaryOp bc Ω ω μ (f i) z := by
  cases bc
  · simp only [boundaryOp_dirichlet]
  · exact normalDeriv_finset_sum s f z

private lemma continuous_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    rw [show (fun t ↦ ∑ i ∈ insert a s, f i t) = f a + fun t ↦ ∑ i ∈ s, f i t from
      funext fun t ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_spectralKernel {ι : Type*} (s : Finset ι) (ev a b : ι → ℝ) (m : ℝ) :
    Continuous (fun τ ↦ ∑ j ∈ s, Real.exp (-ev j * τ) * a j * b j * m) :=
  continuous_sum_real s _ fun _ _ ↦
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const).mul
      continuous_const).mul continuous_const

private lemma hasDerivAt_spectralKernel {ι : Type*} (s : Finset ι) (ev a b : ι → ℝ)
    (m t : ℝ) :
    HasDerivAt (fun τ ↦ ∑ j ∈ s, Real.exp (-ev j * τ) * a j * b j * m)
      (∑ j ∈ s, (-ev j * Real.exp (-ev j * t)) * a j * b j * m) t :=
  HasDerivAt.fun_sum fun j _ ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ -ev j * τ) (-ev j) t := by
      simpa using (hasDerivAt_id t).const_mul (-ev j)
    convert ((hlin.exp.mul_const (a j)).mul_const (b j)).mul_const m using 1
    ring

private lemma continuous_laplacianOmega_of_all_continuous [Fintype V] {G : SimpleGraph V}
    {Ω : Finset V} {ω : V → V → ℝ} {μ : V → ℝ} {f : V → ℝ → ℝ}
    (hf : ∀ z : V, Continuous (f z)) (x : V) :
    Continuous (fun t ↦ laplacianOmega G Ω ω μ (fun z ↦ f z t) x) := by
  simp only [laplacianOmega_def]
  exact continuous_sum_real _ _ fun y _ ↦ ((hf y).sub (hf x)).mul continuous_const

private lemma continuous_laplacianV_of_all_continuous [Fintype V] {ω : V → V → ℝ} {μ : V → ℝ}
    {f : V → ℝ → ℝ} (hf : ∀ z : V, Continuous (f z)) (x : V) :
    Continuous (fun t ↦ laplacianV ω μ (fun z ↦ f z t) x) := by
  simp only [laplacianV_def]
  exact continuous_sum_real _ _ fun y _ ↦ ((hf y).sub (hf x)).mul continuous_const

private lemma spectralKernel_omega_hasDerivAt [Fintype V] {m : ℕ} {G : SimpleGraph V}
    {Ω : Finset V} {ω : V → V → ℝ} {μ : V → ℝ} (ev : Fin m → ℝ) (ef : Fin m → V → ℝ)
    {x : V} (heig : ∀ j, -laplacianOmega G Ω ω μ (ef j) x = ev j * ef j x) (y : V) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∑ j : Fin m, Real.exp (-ev j * τ) * ef j x * ef j y * μ y)
      (laplacianOmega G Ω ω μ
        (fun z ↦ ∑ j : Fin m, Real.exp (-ev j * t) * ef j z * ef j y * μ y) x) t := by
  have hlap : laplacianOmega G Ω ω μ
        (fun z ↦ ∑ j : Fin m, Real.exp (-ev j * t) * ef j z * ef j y * μ y) x =
      ∑ j : Fin m, (-ev j * Real.exp (-ev j * t)) * ef j x * ef j y * μ y := by
    have hfn : (fun z ↦ ∑ j : Fin m, Real.exp (-ev j * t) * ef j z * ef j y * μ y) =
        fun z ↦ ∑ j : Fin m, ((Real.exp (-ev j * t) * ef j y * μ y) • ef j) z := by
      ext z; simp only [Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfn, laplacianOmega_finset_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [laplacianOmega_smul]
    have hj : laplacianOmega G Ω ω μ (ef j) x = -(ev j * ef j x) := by linarith [heig j]
    rw [hj]; ring
  rw [hlap]
  exact hasDerivAt_spectralKernel Finset.univ ev (fun j ↦ ef j x) (fun j ↦ ef j y) (μ y) t

private lemma heatKernel_omega_nonneg [Fintype V] {G : SimpleGraph V} {Ω : Finset V}
    {ω : V → V → ℝ} {μ : V → ℝ} (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    (bc : BoundaryCondition) {K : V → V → ℝ → ℝ}
    (hcont : ∀ x y, Continuous (K x y))
    (hderiv : ∀ x ∈ Ω, ∀ y t, HasDerivAt (K x y) (laplacianOmega G Ω ω μ (fun z ↦ K z y t) x) t)
    (hzero : ∀ x ∈ Ω, ∀ y ∈ Ω, K x y 0 = by classical exact if x = y then 1 else 0)
    (hbdry : ∀ z ∈ vertexBoundary G Ω, ∀ y t, boundaryOp bc Ω ω μ (fun w ↦ K w y t) z = 0)
    {x y : V} (hx : x ∈ subgraphClosure G Ω) (hy : y ∈ Ω) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ K x y t := by
  let v : V → ℝ → ℝ := fun z τ ↦ K z y τ
  let v' : V → ℝ → ℝ := fun z τ ↦ laplacianOmega G Ω ω μ (fun w ↦ v w τ) z
  have hnn := parabolic_ibv_weak_max_principle_boundary hG hΩ (T := t + 1) (by linarith) (bc := bc)
    (v := v) (v' := v') (k := 0)
    ((isParabolicC1_iff _ _ _ _).mpr ⟨fun z hz τ _ ↦ (hderiv z hz y τ).hasDerivWithinAt,
      fun z _ ↦ (continuous_laplacianOmega_of_all_continuous (fun w ↦ hcont w y) z).continuousOn⟩)
    ((isParabolicC0_iff _ _ _).mpr fun z _ ↦ (hcont z y).continuousOn)
    (fun z _ τ _ ↦ by simp [v'])
    (fun z hz ↦ by classical change 0 ≤ K z y 0; rw [hzero z hz y hy]; split_ifs <;> norm_num)
    (fun z hz τ _ ↦ (hbdry z hz y τ).ge)
    ⟨0, fun _ _ _ _ ↦ le_rfl⟩
  exact hnn x hx t ⟨ht, by linarith⟩

private lemma false_of_spectral_diag_eq_zero {ι : Type*} [Fintype ι] (ev val : ι → ℝ)
    {m t : ℝ} (hm : 0 < m)
    (hsum0 : ∑ j : ι, Real.exp (-ev j * t) * val j * val j * m = 0)
    (hcomp : ∑ j : ι, val j * val j * m = 1) : False := by
  have hnn : ∀ j ∈ (Finset.univ : Finset ι),
      0 ≤ Real.exp (-ev j * t) * val j * val j * m := fun j _ ↦ by
    rw [show Real.exp (-ev j * t) * val j * val j * m =
      Real.exp (-ev j * t) * (val j * val j) * m by ring]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)) hm.le
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0
  have hval0 : ∀ j : ι, val j * val j * m = 0 := fun j ↦ by
    have hj := hzero j (Finset.mem_univ j)
    rw [show Real.exp (-ev j * t) * val j * val j * m =
      Real.exp (-ev j * t) * (val j * val j * m) by ring] at hj
    exact (mul_eq_zero.mp hj).resolve_left (Real.exp_pos _).ne'
  have h0 : ∑ j : ι, val j * val j * m = 0 := Finset.sum_eq_zero fun j _ ↦ hval0 j
  linarith

private lemma heat_kernel_omega_zero_walk [Fintype V] {G : SimpleGraph V} {Ω : Finset V}
    {ω : V → V → ℝ} {μ : V → ℝ} (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {f : V → ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hderiv : ∀ z ∈ Ω, HasDerivAt (f z) (laplacianOmega G Ω ω μ (fun w ↦ f w t) z) t)
    (hnonneg : ∀ z ∈ subgraphClosure G Ω, ∀ τ, 0 ≤ τ → 0 ≤ f z τ)
    {x y : V} (hx : x ∈ Ω) (hy : y ∈ Ω) (h0 : f x t = 0) : f y t = 0 := by
  have hwalk : ∀ {a b : {z : V // z ∈ Ω}},
      (G.induce (Ω : Set V)).Walk a b → f a.1 t = 0 → f b.1 t = 0 := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons a c b hstep _ ih =>
      intro ha0
      have hmin_t : IsLocalMin (f a.1) t :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun τ hτ ↦
          ha0.symm ▸ hnonneg a.1 (subset_subgraphClosure G Ω a.2) τ hτ.le
      have hlap0 : laplacianOmega G Ω ω μ (fun w ↦ f w t) a.1 = 0 :=
        hmin_t.hasDerivAt_eq_zero (hderiv a.1 a.2)
      have hmin_x : ∀ w ∈ subgraphClosure G Ω, f a.1 t ≤ f w t := fun w hw ↦
        ha0.symm ▸ hnonneg w hw t ht.le
      exact ih ((eq_of_adj_of_laplacianOmega_le_zero_of_isMin hG hmin_x hlap0.le
        (subset_subgraphClosure G Ω c.2) hstep).trans ha0)
  obtain ⟨w⟩ := hΩ.connected.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  exact hwalk w h0

private lemma sum_kronecker_mul {S : Finset V} {x : V} (hx : x ∈ S) (w₀ : V → ℝ) :
    ∑ y ∈ S, (by classical exact if x = y then (1 : ℝ) else 0) * w₀ y = w₀ x := by
  classical
  have hcongr : ∑ y ∈ S, (if x = y then (1 : ℝ) else 0) * w₀ y =
      ∑ y ∈ S, if y = x then w₀ y else 0 :=
    Finset.sum_congr rfl fun y _ ↦ by
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy, Ne.symm hxy]
  rw [hcongr, Finset.sum_ite_eq' S x w₀, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]

private lemma exp_kernel_omega_sol [Fintype V] {G : SimpleGraph V} {Ω : Finset V}
    {ω : V → V → ℝ} {μ : V → ℝ} {bc : BoundaryCondition} {K : V → V → ℝ → ℝ}
    (hcontK : ∀ x y, Continuous (K x y))
    (hderivK : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ t,
      HasDerivAt (K x y) (laplacianOmega G Ω ω μ (fun z ↦ K z y t) x) t)
    (hbdryK : ∀ z ∈ vertexBoundary G Ω, ∀ y ∈ Ω, ∀ t,
      boundaryOp bc Ω ω μ (fun w ↦ K w y t) z = 0)
    (hzeroK : ∀ x ∈ Ω, ∀ y ∈ Ω, K x y 0 = by classical exact if x = y then 1 else 0)
    (s : ℝ) (w₀ : V → ℝ) :
    let w : V → ℝ → ℝ := fun x t ↦ Real.exp (s * t) * ∑ y ∈ Ω, K x y t * w₀ y
    (∀ x ∈ Ω, ∀ t, HasDerivAt (w x) (laplacianOmega G Ω ω μ (fun z ↦ w z t) x + s * w x t) t) ∧
    (∀ x, Continuous (w x)) ∧
    (∀ x, Continuous (fun t ↦ laplacianOmega G Ω ω μ (fun z ↦ w z t) x + s * w x t)) ∧
    (∀ z ∈ vertexBoundary G Ω, ∀ t, boundaryOp bc Ω ω μ (fun y ↦ w y t) z = 0) ∧
    (∀ x ∈ Ω, w x 0 = w₀ x) := by
  intro w
  have hw_cont : ∀ x, Continuous (w x) := fun x ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_sum_real Ω _ fun y _ ↦ (hcontK x y).mul continuous_const)
  refine ⟨fun x hx t ↦ ?_, hw_cont,
    fun x ↦ (continuous_laplacianOmega_of_all_continuous hw_cont x).add
      (continuous_const.mul (hw_cont x)),
    fun z hz t ↦ ?_, fun x hx ↦ ?_⟩
  · have hexp : HasDerivAt (fun τ ↦ Real.exp (s * τ)) (Real.exp (s * t) * s) t := by
      simpa using ((hasDerivAt_id t).const_mul s).exp
    have hsum : HasDerivAt (fun τ ↦ ∑ y ∈ Ω, K x y τ * w₀ y)
        (∑ y ∈ Ω, laplacianOmega G Ω ω μ (fun z ↦ K z y t) x * w₀ y) t :=
      HasDerivAt.fun_sum fun y hy ↦ (hderivK x hx y hy t).mul_const (w₀ y)
    have hlap : laplacianOmega G Ω ω μ (fun z ↦ w z t) x =
        Real.exp (s * t) * ∑ y ∈ Ω, laplacianOmega G Ω ω μ (fun z ↦ K z y t) x * w₀ y := by
      rw [show (fun z ↦ w z t) =
          Real.exp (s * t) • (fun z ↦ ∑ y ∈ Ω, (w₀ y • fun p ↦ K p y t) z) from
        funext fun z ↦ by simp [w, mul_comm], laplacianOmega_smul, laplacianOmega_finset_sum]
      congr 1; exact Finset.sum_congr rfl fun y _ ↦ by rw [laplacianOmega_smul, mul_comm]
    convert hexp.mul hsum using 1
    rw [hlap]; dsimp only [w]; ring
  · rw [show (fun y ↦ w y t) =
        Real.exp (s * t) • (fun y ↦ ∑ p ∈ Ω, (w₀ p • fun q ↦ K q p t) y) from
      funext fun y ↦ by simp [w, mul_comm], boundaryOp_smul, boundaryOp_finset_sum]
    rw [Finset.sum_eq_zero fun p hp ↦ by rw [boundaryOp_smul, hbdryK z hz p hp t, mul_zero],
      mul_zero]
  · simp only [w, mul_zero, Real.exp_zero, one_mul]
    rw [Finset.sum_congr rfl fun y hy ↦ by rw [hzeroK x hx y hy]]
    exact sum_kronecker_mul hx w₀

end Helpers

/-! ### 1. Dirichlet Heat Kernel -/

section DirichletHeatKernel

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Ω : Finset V}
  {ω : V → V → ℝ} {μ : V → ℝ}

/-- The Dirichlet heat kernel $P(x, y, t) = \sum_{j=1}^{|\Omega|} e^{-\lambda_j t} \phi_j(x)
\phi_j(y) \mu(y)$ on a subgraph domain `Ω`. -/
noncomputable def dirichletHeatKernel (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ)
    (μ : V → ℝ) (x y : V) (t : ℝ) : ℝ :=
  ∑ j : Fin Ω.card,
    Real.exp (-dirichletEigenvalue G Ω ω μ j * t) *
      dirichletEigenvec G Ω ω μ j x * dirichletEigenvec G Ω ω μ j y * μ y

/-- Definitional unfolding of `dirichletHeatKernel`. -/
lemma dirichletHeatKernel_def (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ)
    (μ : V → ℝ) (x y : V) (t : ℝ) :
    dirichletHeatKernel G Ω ω μ x y t =
      ∑ j : Fin Ω.card,
        Real.exp (-dirichletEigenvalue G Ω ω μ j * t) *
          dirichletEigenvec G Ω ω μ j x * dirichletEigenvec G Ω ω μ j y * μ y := rfl

/-- The Dirichlet heat kernel is continuous in time. -/
theorem continuous_dirichletHeatKernel (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ)
    (μ : V → ℝ) (x y : V) : Continuous (dirichletHeatKernel G Ω ω μ x y) :=
  continuous_spectralKernel Finset.univ (dirichletEigenvalue G Ω ω μ)
    (fun j ↦ dirichletEigenvec G Ω ω μ j x) (fun j ↦ dirichletEigenvec G Ω ω μ j y) (μ y)

/-- The Dirichlet heat kernel vanishes on the vertex boundary `∂Ω`. -/
theorem dirichletHeatKernel_boundary_zero (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ)
    (μ : V → ℝ) {z : V} (hz : z ∈ vertexBoundary G Ω) (y : V) (t : ℝ) :
    dirichletHeatKernel G Ω ω μ z y t = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by
    rw [dirichletEigenvec_boundary_zero G Ω ω μ j hz, mul_zero, zero_mul, zero_mul]

/-- The Dirichlet heat kernel solves the discrete heat equation $\partial_t P = \Delta_\Omega P$
on `Ω × ℝ`. -/
theorem dirichletHeatKernel_hasDerivAt (hG : IsWeightedGraph G ω μ) {x : V} (hx : x ∈ Ω)
    (y : V) (t : ℝ) :
    HasDerivAt (dirichletHeatKernel G Ω ω μ x y)
      (laplacianOmega G Ω ω μ (fun z ↦ dirichletHeatKernel G Ω ω μ z y t) x) t :=
  spectralKernel_omega_hasDerivAt (dirichletEigenvalue G Ω ω μ) (dirichletEigenvec G Ω ω μ)
    (fun j ↦ laplacianOmega_dirichletEigenvec hG j hx) y t

/-- At `t = 0`, the Dirichlet heat kernel reduces to the Kronecker delta on `Ω`. -/
theorem dirichletHeatKernel_zero (hG : IsWeightedGraph G ω μ) {x y : V} (hx : x ∈ Ω)
    (hy : y ∈ Ω) :
    dirichletHeatKernel G Ω ω μ x y 0 = by classical exact if x = y then 1 else 0 := by
  simp only [dirichletHeatKernel_def, mul_zero, Real.exp_zero, one_mul]
  exact dirichlet_eigenvec_completeness hG hx hy

/-- The Dirichlet heat kernel is nonnegative on `subgraphClosure G Ω × Ω × [0, ∞)`. -/
theorem dirichletHeatKernel_nonneg (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {x y : V} (hx : x ∈ subgraphClosure G Ω) (hy : y ∈ Ω) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ dirichletHeatKernel G Ω ω μ x y t :=
  heatKernel_omega_nonneg hG hΩ .dirichlet (continuous_dirichletHeatKernel G Ω ω μ)
    (fun _ hz y τ ↦ dirichletHeatKernel_hasDerivAt hG hz y τ)
    (fun _ hz _ hw ↦ dirichletHeatKernel_zero hG hz hw)
    (fun _ hz y τ ↦ dirichletHeatKernel_boundary_zero G Ω ω μ hz y τ) hx hy ht

/-- The Dirichlet heat kernel is strictly positive on `Ω × Ω × (0, ∞)`. -/
theorem dirichletHeatKernel_pos (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {x y : V} (hx : x ∈ Ω) (hy : y ∈ Ω) {t : ℝ} (ht : 0 < t) :
    0 < dirichletHeatKernel G Ω ω μ x y t := by
  rcases (dirichletHeatKernel_nonneg hG hΩ (subset_subgraphClosure G Ω hx) hy ht.le).eq_or_lt with
    h0 | hpos
  · exfalso
    have hPy : dirichletHeatKernel G Ω ω μ y y t = 0 :=
      heat_kernel_omega_zero_walk hG hΩ ht
        (fun z hz ↦ dirichletHeatKernel_hasDerivAt hG hz y t)
        (fun z hz τ hτ ↦ dirichletHeatKernel_nonneg hG hΩ hz hy hτ) hx hy h0.symm
    have hcomp := dirichlet_eigenvec_completeness hG hy hy
    simp only [↓reduceIte] at hcomp
    exact false_of_spectral_diag_eq_zero (dirichletEigenvalue G Ω ω μ)
      (fun j ↦ dirichletEigenvec G Ω ω μ j y) (hG.mu_pos y) hPy hcomp
  · exact hpos

end DirichletHeatKernel

/-! ### 2. Neumann Heat Kernel -/

section NeumannHeatKernel

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Ω : Finset V}
  {ω : V → V → ℝ} {μ : V → ℝ}

/-- The Neumann heat kernel $Q(x, y, t) = \sum_{j=1}^{|\Omega|} e^{-K_j t} \Phi_j(x)
\Phi_j(y) \mu(y)$ on a subgraph domain `Ω`. -/
noncomputable def neumannHeatKernel (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ)
    (μ : V → ℝ) (x y : V) (t : ℝ) : ℝ :=
  ∑ j : Fin Ω.card,
    Real.exp (-neumannEigenvalue G Ω ω μ j * t) *
      neumannEigenvec G Ω ω μ j x * neumannEigenvec G Ω ω μ j y * μ y

/-- Definitional unfolding of `neumannHeatKernel`. -/
lemma neumannHeatKernel_def (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ)
    (μ : V → ℝ) (x y : V) (t : ℝ) :
    neumannHeatKernel G Ω ω μ x y t =
      ∑ j : Fin Ω.card,
        Real.exp (-neumannEigenvalue G Ω ω μ j * t) *
          neumannEigenvec G Ω ω μ j x * neumannEigenvec G Ω ω μ j y * μ y := rfl

/-- The Neumann heat kernel is continuous in time. -/
theorem continuous_neumannHeatKernel (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ)
    (μ : V → ℝ) (x y : V) : Continuous (neumannHeatKernel G Ω ω μ x y) :=
  continuous_spectralKernel Finset.univ (neumannEigenvalue G Ω ω μ)
    (fun j ↦ neumannEigenvec G Ω ω μ j x) (fun j ↦ neumannEigenvec G Ω ω μ j y) (μ y)

/-- The Neumann heat kernel has vanishing outward normal derivative on `∂Ω`. -/
theorem normalDeriv_neumannHeatKernel (hG : IsWeightedGraph G ω μ) {z : V}
    (hz : z ∈ vertexBoundary G Ω) (y : V) (t : ℝ) :
    normalDeriv Ω ω μ (fun w ↦ neumannHeatKernel G Ω ω μ w y t) z = 0 := by
  rw [show (fun w ↦ neumannHeatKernel G Ω ω μ w y t) =
      fun w ↦ ∑ j : Fin Ω.card,
        ((Real.exp (-neumannEigenvalue G Ω ω μ j * t) * neumannEigenvec G Ω ω μ j y * μ y) •
          neumannEigenvec G Ω ω μ j) w from funext fun w ↦ by
        simp only [neumannHeatKernel_def, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring,
    normalDeriv_finset_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [normalDeriv_smul, normalDeriv_neumannEigenvec hG j hz, mul_zero]

/-- The Neumann heat kernel solves the discrete heat equation $\partial_t Q = \Delta_\Omega Q$
on `Ω × ℝ`. -/
theorem neumannHeatKernel_hasDerivAt (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {x : V} (hx : x ∈ Ω) (y : V) (t : ℝ) :
    HasDerivAt (neumannHeatKernel G Ω ω μ x y)
      (laplacianOmega G Ω ω μ (fun z ↦ neumannHeatKernel G Ω ω μ z y t) x) t :=
  spectralKernel_omega_hasDerivAt (neumannEigenvalue G Ω ω μ) (neumannEigenvec G Ω ω μ)
    (fun j ↦ laplacianOmega_neumannEigenvec hG hΩ j hx) y t

/-- At `t = 0`, the Neumann heat kernel reduces to the Kronecker delta on `Ω`. -/
theorem neumannHeatKernel_zero (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {x y : V} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    neumannHeatKernel G Ω ω μ x y 0 = by classical exact if x = y then 1 else 0 := by
  simp only [neumannHeatKernel_def, mul_zero, Real.exp_zero, one_mul]
  exact neumann_eigenvec_completeness hG hΩ hx hy

/-- The Neumann heat kernel is nonnegative on `subgraphClosure G Ω × Ω × [0, ∞)`. -/
theorem neumannHeatKernel_nonneg (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {x y : V} (hx : x ∈ subgraphClosure G Ω) (hy : y ∈ Ω) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ neumannHeatKernel G Ω ω μ x y t :=
  heatKernel_omega_nonneg hG hΩ .neumann (continuous_neumannHeatKernel G Ω ω μ)
    (fun _ hz y τ ↦ neumannHeatKernel_hasDerivAt hG hΩ hz y τ)
    (fun _ hz _ hw ↦ neumannHeatKernel_zero hG hΩ hz hw)
    (fun _ hz y τ ↦ normalDeriv_neumannHeatKernel hG hz y τ) hx hy ht

/-- The Neumann heat kernel is strictly positive on `Ω × Ω × (0, ∞)`. -/
theorem neumannHeatKernel_pos (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {x y : V} (hx : x ∈ Ω) (hy : y ∈ Ω) {t : ℝ} (ht : 0 < t) :
    0 < neumannHeatKernel G Ω ω μ x y t := by
  rcases (neumannHeatKernel_nonneg hG hΩ (subset_subgraphClosure G Ω hx) hy ht.le).eq_or_lt with
    h0 | hpos
  · exfalso
    have hQy : neumannHeatKernel G Ω ω μ y y t = 0 :=
      heat_kernel_omega_zero_walk hG hΩ ht
        (fun z hz ↦ neumannHeatKernel_hasDerivAt hG hΩ hz y t)
        (fun z hz τ hτ ↦ neumannHeatKernel_nonneg hG hΩ hz hy hτ) hx hy h0.symm
    have hcomp := neumann_eigenvec_completeness hG hΩ hy hy
    simp only [↓reduceIte] at hcomp
    exact false_of_spectral_diag_eq_zero (neumannEigenvalue G Ω ω μ)
      (fun j ↦ neumannEigenvec G Ω ω μ j y) (hG.mu_pos y) hQy hcomp
  · exact hpos

end NeumannHeatKernel

/-! ### 3. Whole-Graph Heat Kernel -/

section WholeHeatKernel

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}

/-- The whole-graph heat kernel $p(x, y, t) = \sum_{j=0}^{|V|-1} e^{-\mu_j t} \Psi_j(x)
\Psi_j(y) \mu(y)$ on a finite connected weighted graph. -/
noncomputable def wholeHeatKernel (ω : V → V → ℝ) (μ : V → ℝ) (x y : V) (t : ℝ) : ℝ :=
  ∑ j : Fin (Fintype.card V),
    Real.exp (-wholeEigenvalue ω μ j * t) *
      wholeEigenvec ω μ j x * wholeEigenvec ω μ j y * μ y

/-- Definitional unfolding of `wholeHeatKernel`. -/
lemma wholeHeatKernel_def (ω : V → V → ℝ) (μ : V → ℝ) (x y : V) (t : ℝ) :
    wholeHeatKernel ω μ x y t =
      ∑ j : Fin (Fintype.card V),
        Real.exp (-wholeEigenvalue ω μ j * t) *
          wholeEigenvec ω μ j x * wholeEigenvec ω μ j y * μ y := rfl

/-- The whole-graph heat kernel is continuous in time. -/
theorem continuous_wholeHeatKernel (ω : V → V → ℝ) (μ : V → ℝ) (x y : V) :
    Continuous (wholeHeatKernel ω μ x y) :=
  continuous_spectralKernel Finset.univ (wholeEigenvalue ω μ)
    (fun j ↦ wholeEigenvec ω μ j x) (fun j ↦ wholeEigenvec ω μ j y) (μ y)

/-- The whole-graph heat kernel solves the discrete heat equation $\partial_t p = \Delta_V p$
on `V × ℝ`. -/
theorem wholeHeatKernel_hasDerivAt (hG : IsWeightedGraph G ω μ) (x y : V) (t : ℝ) :
    HasDerivAt (wholeHeatKernel ω μ x y)
      (laplacianV ω μ (fun z ↦ wholeHeatKernel ω μ z y t) x) t := by
  have hlap : laplacianV ω μ (fun z ↦ wholeHeatKernel ω μ z y t) x =
      ∑ j : Fin (Fintype.card V),
        (-wholeEigenvalue ω μ j * Real.exp (-wholeEigenvalue ω μ j * t)) *
          wholeEigenvec ω μ j x * wholeEigenvec ω μ j y * μ y := by
    rw [show (fun z ↦ wholeHeatKernel ω μ z y t) = fun z ↦ ∑ j : Fin (Fintype.card V),
        ((Real.exp (-wholeEigenvalue ω μ j * t) * wholeEigenvec ω μ j y * μ y) •
          wholeEigenvec ω μ j) z from funext fun z ↦ by
        simp only [wholeHeatKernel_def, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring,
      laplacianV_finset_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [laplacianV_smul]
    have hj : laplacianV ω μ (wholeEigenvec ω μ j) x =
        -(wholeEigenvalue ω μ j * wholeEigenvec ω μ j x) := by
      linarith [laplacianV_wholeEigenvec hG j x]
    rw [hj]; ring
  rw [hlap]
  exact hasDerivAt_spectralKernel Finset.univ (wholeEigenvalue ω μ)
    (fun j ↦ wholeEigenvec ω μ j x) (fun j ↦ wholeEigenvec ω μ j y) (μ y) t

/-- At `t = 0`, the whole-graph heat kernel reduces to the Kronecker delta on `V`. -/
theorem wholeHeatKernel_zero (hG : IsWeightedGraph G ω μ) (x y : V) :
    wholeHeatKernel ω μ x y 0 = by classical exact if x = y then 1 else 0 := by
  simp only [wholeHeatKernel_def, mul_zero, Real.exp_zero, one_mul]
  exact whole_eigenvec_completeness hG x y

/-- The whole-graph heat kernel is nonnegative on `V × V × [0, ∞)`. -/
theorem wholeHeatKernel_nonneg (hG : IsWeightedGraph G ω μ) (x y : V) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ wholeHeatKernel ω μ x y t := by
  let v : V → ℝ → ℝ := fun z τ ↦ wholeHeatKernel ω μ z y τ
  let v' : V → ℝ → ℝ := fun z τ ↦ laplacianV ω μ (fun w ↦ v w τ) z
  have hv_cont : ∀ z, Continuous (v z) := fun z ↦ continuous_wholeHeatKernel ω μ z y
  have hnn := parabolic_cauchy_weak_max_principle hG (T := t + 1) (by linarith) (v := v)
    (v' := v') (k := 0)
    ((isParabolicC1_iff _ _ _ _).mpr ⟨fun z _ τ _ ↦
      (wholeHeatKernel_hasDerivAt hG z y τ).hasDerivWithinAt,
      fun z _ ↦ (continuous_laplacianV_of_all_continuous hv_cont z).continuousOn⟩)
    ((isParabolicC0_iff _ _ _).mpr fun z _ ↦ (hv_cont z).continuousOn)
    (fun z τ _ ↦ by simp [v'])
    (fun z ↦ by
      classical change 0 ≤ wholeHeatKernel ω μ z y 0
      rw [wholeHeatKernel_zero hG z y]; split_ifs <;> norm_num)
    ⟨0, fun _ _ _ ↦ le_rfl⟩
  exact hnn x t ⟨ht, by linarith⟩

/-- The whole-graph heat kernel is strictly positive on `V × V × (0, ∞)`. -/
theorem wholeHeatKernel_pos (hG : IsWeightedGraph G ω μ) (x y : V) {t : ℝ} (ht : 0 < t) :
    0 < wholeHeatKernel ω μ x y t := by
  rcases (wholeHeatKernel_nonneg hG x y ht.le).eq_or_lt with h0 | hpos
  · exfalso
    have hwalk : ∀ {a b : V}, G.Walk a b →
        wholeHeatKernel ω μ a y t = 0 → wholeHeatKernel ω μ b y t = 0 := by
      intro a b w
      induction w with
      | nil => exact id
      | @cons a c b hstep _ ih =>
        intro ha0
        have hmin_t : IsLocalMin (wholeHeatKernel ω μ a y) t :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun τ hτ ↦
            ha0.symm ▸ wholeHeatKernel_nonneg hG a y hτ.le
        have hlap0 : laplacianV ω μ (fun w ↦ wholeHeatKernel ω μ w y t) a = 0 :=
          hmin_t.hasDerivAt_eq_zero (wholeHeatKernel_hasDerivAt hG a y t)
        have hmin_x : ∀ w : V, wholeHeatKernel ω μ a y t ≤ wholeHeatKernel ω μ w y t :=
          fun w ↦ ha0.symm ▸ wholeHeatKernel_nonneg hG w y ht.le
        exact ih ((eq_of_adj_of_laplacianV_le_zero_of_isMin hG hmin_x hlap0.le hstep).trans ha0)
    obtain ⟨w⟩ := hG.connected.preconnected x y
    have hcomp := whole_eigenvec_completeness hG y y
    simp only [↓reduceIte] at hcomp
    exact false_of_spectral_diag_eq_zero (wholeEigenvalue ω μ)
      (fun j ↦ wholeEigenvec ω μ j y) (hG.mu_pos y) (hwalk w h0.symm) hcomp
  · exact hpos

/-- Conservation of mass for the whole-graph heat kernel: $\sum_{y \in V} p(x, y, t) = 1$ for
all `x : V` and `t : ℝ`. -/
theorem wholeHeatKernel_sum_eq_one (hG : IsWeightedGraph G ω μ) (x : V) (t : ℝ) :
    ∑ y : V, wholeHeatKernel ω μ x y t = 1 := by
  have _ : Nonempty V := hG.connected.nonempty
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  let j₀ : Fin (Fintype.card V) := ⟨0, hpos⟩
  obtain ⟨c, hc, hconst⟩ := wholeEigenvec_zero_const hG hpos
  simp only [wholeHeatKernel_def]
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin (Fintype.card V),
      ∑ y : V, Real.exp (-wholeEigenvalue ω μ j * t) *
          wholeEigenvec ω μ j x * wholeEigenvec ω μ j y * μ y =
        if j = j₀ then 1 else 0 := by
    intro j
    rw [show ∑ y : V, Real.exp (-wholeEigenvalue ω μ j * t) *
          wholeEigenvec ω μ j x * wholeEigenvec ω μ j y * μ y =
        Real.exp (-wholeEigenvalue ω μ j * t) * wholeEigenvec ω μ j x *
          ∑ y : V, wholeEigenvec ω μ j y * μ y by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring]
    by_cases hj : j = j₀
    · subst hj
      simp only [↓reduceIte, j₀, wholeEigenvalue_zero_eq hG hpos, neg_zero, zero_mul,
        Real.exp_zero, one_mul]
      have h1 := wholeEigenvec_orthonormal hG ⟨0, hpos⟩ ⟨0, hpos⟩
      simp only [↓reduceIte, graphIntegral_def] at h1
      rw [← h1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [hconst x, hconst y]; ring
    · simp only [hj, ↓reduceIte]
      have horth := wholeEigenvec_orthonormal hG j₀ j
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hj), graphIntegral_def] at horth
      have hmul0 : c * ∑ y : V, wholeEigenvec ω μ j y * μ y = 0 := by
        rw [← horth, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [hconst y]; ring
      rw [(mul_eq_zero.mp hmul0).resolve_left hc, mul_zero]
  simp_rw [hterm]
  simp

/-- For any rate `s : ℝ` and initial datum `w₀ : V → ℝ`, the exponentially tilted heat-kernel
solution $w(x, t) = e^{st} \sum_{y \in V} p(x, y, t) w_0(y)$ is smooth in time, solves
$w_t - \Delta_V w = s w$ on `V × ℝ` with $w(x, 0) = w_0(x)$, and preserves nonnegativity for
`t ≥ 0`. -/
theorem wholeHeatKernel_linear_exp_sol (hG : IsWeightedGraph G ω μ) (s : ℝ) (w₀ : V → ℝ) :
    let w : V → ℝ → ℝ := fun x t ↦
      Real.exp (s * t) * ∑ y : V, wholeHeatKernel ω μ x y t * w₀ y
    (∀ x t, HasDerivAt (w x) (laplacianV ω μ (fun z ↦ w z t) x + s * w x t) t) ∧
    (∀ x, Continuous (w x)) ∧
    (∀ x, Continuous (fun t ↦ laplacianV ω μ (fun z ↦ w z t) x + s * w x t)) ∧
    (∀ x, w x 0 = w₀ x) ∧
    ((∀ y, 0 ≤ w₀ y) → ∀ x, ∀ t, 0 ≤ t → 0 ≤ w x t) := by
  intro w
  have hw_cont : ∀ x, Continuous (w x) := fun x ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_sum_real Finset.univ _ fun y _ ↦
        (continuous_wholeHeatKernel ω μ x y).mul continuous_const)
  refine ⟨fun x t ↦ ?_, hw_cont,
    fun x ↦ (continuous_laplacianV_of_all_continuous hw_cont x).add
      (continuous_const.mul (hw_cont x)),
    fun x ↦ ?_, fun hw₀ x t ht ↦ ?_⟩
  · have hexp : HasDerivAt (fun τ ↦ Real.exp (s * τ)) (Real.exp (s * t) * s) t := by
      simpa using ((hasDerivAt_id t).const_mul s).exp
    have hsum : HasDerivAt (fun τ ↦ ∑ y : V, wholeHeatKernel ω μ x y τ * w₀ y)
        (∑ y : V, laplacianV ω μ (fun z ↦ wholeHeatKernel ω μ z y t) x * w₀ y) t :=
      HasDerivAt.fun_sum fun y _ ↦ (wholeHeatKernel_hasDerivAt hG x y t).mul_const (w₀ y)
    have hlap : laplacianV ω μ (fun z ↦ w z t) x =
        Real.exp (s * t) *
          ∑ y : V, laplacianV ω μ (fun z ↦ wholeHeatKernel ω μ z y t) x * w₀ y := by
      rw [show (fun z ↦ w z t) =
          Real.exp (s * t) • (fun z ↦ ∑ y : V, (w₀ y • fun p ↦ wholeHeatKernel ω μ p y t) z) from
        funext fun z ↦ by simp [w, mul_comm], laplacianV_smul, laplacianV_finset_sum]
      congr 1; exact Finset.sum_congr rfl fun y _ ↦ by rw [laplacianV_smul, mul_comm]
    convert hexp.mul hsum using 1
    rw [hlap]; dsimp only [w]; ring
  · simp only [w, mul_zero, Real.exp_zero, one_mul]
    rw [Finset.sum_congr rfl fun y _ ↦ by rw [wholeHeatKernel_zero hG x y]]
    exact sum_kronecker_mul (Finset.mem_univ x) w₀
  · exact mul_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun y _ ↦ mul_nonneg (wholeHeatKernel_nonneg hG x y ht) (hw₀ y))

end WholeHeatKernel

/-! ### 4. Parabolic Strong Maximum Principles (`\label{sm}` and `\label{smc}`) -/

section StrongMaximumPrinciples

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Ω : Finset V}
  {ω : V → V → ℝ} {μ : V → ℝ}

/-- Strong maximum principle for the parabolic initial-boundary value problem with Dirichlet or
Neumann boundary operator `boundaryOp bc`: a supersolution with nonnegative, non-identically-zero
initial data is strictly positive on `Ω × (0, T]`, and for Neumann boundary conditions strictly
positive on the entire closure `subgraphClosure G Ω × (0, T]`. -/
theorem parabolic_ibv_strong_max_principle
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {T : ℝ} (hT : 0 < T) {bc : BoundaryCondition} {u u' k : V → ℝ → ℝ}
    (hu1 : IsParabolicC1 Ω (Set.Ioc 0 T) u u')
    (hu0 : IsParabolicC0 (subgraphClosure G Ω) (Set.Icc 0 T) u)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
      u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x + k x t * u x t ≥ 0)
    (hbdry : ∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Ioc 0 T,
      0 ≤ boundaryOp bc Ω ω μ (fun y ↦ u y t) z)
    (hinit_nonneg : ∀ x ∈ Ω, 0 ≤ u x 0)
    (hinit_pos : ∃ x ∈ Ω, 0 < u x 0)
    (hk : ∃ K : ℝ, ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, |k x t| ≤ K) :
    (∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, 0 < u x t) ∧
      (bc = .neumann → ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Ioc 0 T, 0 < u x t) := by
  obtain ⟨K, hK⟩ := hk
  have hu_nn : ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, 0 ≤ u x t :=
    parabolic_ibv_weak_max_principle_boundary_Ioc hG hΩ hT (bc := bc) (k := fun x t ↦ -k x t)
      hu1 hu0 (fun x hx t ht ↦ by linarith [hpde x hx t ht]) hinit_nonneg hbdry
      ⟨K, fun x hx t ht ↦ by linarith [(abs_le.mp (hK x hx t ht)).1]⟩
  let kbar : ℝ := max K 0 + 1
  have hk_le : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, k x t ≤ kbar := fun x hx t ht ↦
    ((abs_le.mp (hK x hx t ht)).2).trans (by linarith [le_max_left K 0])
  have hpos_of_kernel : ∀ (Kfn : V → V → ℝ → ℝ),
      (∀ x y, Continuous (Kfn x y)) →
      (∀ x ∈ Ω, ∀ y ∈ Ω, ∀ t,
        HasDerivAt (Kfn x y) (laplacianOmega G Ω ω μ (fun z ↦ Kfn z y t) x) t) →
      (∀ z ∈ vertexBoundary G Ω, ∀ y ∈ Ω, ∀ t,
        boundaryOp bc Ω ω μ (fun w ↦ Kfn w y t) z = 0) →
      (∀ x ∈ Ω, ∀ y ∈ Ω, Kfn x y 0 = by classical exact if x = y then 1 else 0) →
      (∀ x ∈ Ω, ∀ y ∈ Ω, ∀ t, 0 < t → 0 < Kfn x y t) →
      ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, 0 < u x t := by
    intro Kfn hcontK hderivK hbdryK hzeroK hposK
    let v : V → ℝ → ℝ := fun x t ↦ Real.exp (-kbar * t) * ∑ y ∈ Ω, Kfn x y t * u y 0
    let v' : V → ℝ → ℝ := fun x t ↦ laplacianOmega G Ω ω μ (fun z ↦ v z t) x + (-kbar) * v x t
    obtain ⟨hv_deriv, hv_cont, hv'_cont, hv_bdry, hv_zero⟩ :=
      exp_kernel_omega_sol hcontK hderivK hbdryK hzeroK (-kbar) (fun y ↦ u y 0)
    have hv_le_u : ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, v x t ≤ u x t :=
      parabolic_ibv_weak_max_principle_boundary_Ioc_le hG hΩ hT (bc := bc)
        (u := v) (u' := v') (v := u) (v' := u') (k := fun _ _ ↦ -kbar)
        ((isParabolicC1_iff _ _ _ _).mpr ⟨fun x hx t _ ↦ (hv_deriv x hx t).hasDerivWithinAt,
          fun x _ ↦ (hv'_cont x).continuousOn⟩)
        hu1 ((isParabolicC0_iff _ _ _).mpr fun x _ ↦ (hv_cont x).continuousOn) hu0
        (fun x hx t ht ↦ by
          have h0 : v' x t - laplacianOmega G Ω ω μ (fun y ↦ v y t) x - (-kbar) * v x t = 0 := by
            dsimp only [v']; ring
          have hu_ge : 0 ≤ (kbar - k x t) * u x t :=
            mul_nonneg (sub_nonneg.mpr (hk_le x hx t ht))
              (hu_nn x (subset_subgraphClosure G Ω hx) t (Set.Ioc_subset_Icc_self ht))
          linarith [hpde x hx t ht])
        (fun x hx ↦ (hv_zero x hx).le)
        (fun z hz t ht ↦ by rw [hv_bdry z hz t]; exact hbdry z hz t ht)
        ⟨-kbar, fun _ _ _ _ ↦ le_rfl⟩
    intro x hx t ht
    obtain ⟨y₀, hy₀, hy₀_pos⟩ := hinit_pos
    have hv_pos : 0 < v x t := mul_pos (Real.exp_pos _) <|
      Finset.sum_pos' (fun y hy ↦ mul_nonneg (hposK x hx y hy t ht.1).le (hinit_nonneg y hy))
        ⟨y₀, hy₀, mul_pos (hposK x hx y₀ hy₀ t ht.1) hy₀_pos⟩
    exact hv_pos.trans_le (hv_le_u x (subset_subgraphClosure G Ω hx) t (Set.Ioc_subset_Icc_self ht))
  have hu_pos_Ω : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, 0 < u x t := by
    cases bc
    · exact hpos_of_kernel (dirichletHeatKernel G Ω ω μ) (continuous_dirichletHeatKernel G Ω ω μ)
        (fun _ hx y _ t ↦ dirichletHeatKernel_hasDerivAt hG hx y t)
        (fun _ hz y _ t ↦ dirichletHeatKernel_boundary_zero G Ω ω μ hz y t)
        (fun _ hx _ hy ↦ dirichletHeatKernel_zero hG hx hy)
        (fun _ hx _ hy _ ht ↦ dirichletHeatKernel_pos hG hΩ hx hy ht)
    · exact hpos_of_kernel (neumannHeatKernel G Ω ω μ) (continuous_neumannHeatKernel G Ω ω μ)
        (fun _ hx y _ t ↦ neumannHeatKernel_hasDerivAt hG hΩ hx y t)
        (fun _ hz y _ t ↦ normalDeriv_neumannHeatKernel hG hz y t)
        (fun _ hx _ hy ↦ neumannHeatKernel_zero hG hΩ hx hy)
        (fun _ hx _ hy _ ht ↦ neumannHeatKernel_pos hG hΩ hx hy ht)
  refine ⟨hu_pos_Ω, fun hbc x hx t ht ↦ ?_⟩
  subst hbc
  rcases (mem_subgraphClosure_iff G Ω x).mp hx with hxΩ | hxB
  · exact hu_pos_Ω x hxΩ t ht
  · rcases (hu_nn x hx t (Set.Ioc_subset_Icc_self ht)).eq_or_lt with h0 | hpos
    · exfalso
      have hnd_neg : normalDeriv Ω ω μ (fun y ↦ u y t) x < 0 :=
        normalDeriv_neg_of_lt_min hG hxB fun y hy ↦ by linarith [hu_pos_Ω y hy t ht]
      have hnd_nn : 0 ≤ normalDeriv Ω ω μ (fun y ↦ u y t) x := hbdry x hxB t ht
      linarith
    · exact hpos

/-- Strong maximum principle for the parabolic Dirichlet initial-boundary value problem:
`0 < u x t` on `Ω × (0, T]`. -/
theorem parabolic_ibv_strong_max_principle_dirichlet
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {T : ℝ} (hT : 0 < T) {u u' k : V → ℝ → ℝ}
    (hu1 : IsParabolicC1 Ω (Set.Ioc 0 T) u u')
    (hu0 : IsParabolicC0 (subgraphClosure G Ω) (Set.Icc 0 T) u)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
      u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x + k x t * u x t ≥ 0)
    (hbdry : ∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Ioc 0 T, 0 ≤ u z t)
    (hinit_nonneg : ∀ x ∈ Ω, 0 ≤ u x 0)
    (hinit_pos : ∃ x ∈ Ω, 0 < u x 0)
    (hk : ∃ K : ℝ, ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, |k x t| ≤ K) :
    ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, 0 < u x t :=
  (parabolic_ibv_strong_max_principle hG hΩ hT (bc := .dirichlet) hu1 hu0 hpde
    hbdry hinit_nonneg hinit_pos hk).1

/-- Strong maximum principle for the parabolic Neumann initial-boundary value problem:
`0 < u x t` on `subgraphClosure G Ω × (0, T]`. -/
theorem parabolic_ibv_strong_max_principle_neumann
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {T : ℝ} (hT : 0 < T) {u u' k : V → ℝ → ℝ}
    (hu1 : IsParabolicC1 Ω (Set.Ioc 0 T) u u')
    (hu0 : IsParabolicC0 (subgraphClosure G Ω) (Set.Icc 0 T) u)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
      u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x + k x t * u x t ≥ 0)
    (hbdry : ∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Ioc 0 T,
      0 ≤ normalDeriv Ω ω μ (fun y ↦ u y t) z)
    (hinit_nonneg : ∀ x ∈ Ω, 0 ≤ u x 0)
    (hinit_pos : ∃ x ∈ Ω, 0 < u x 0)
    (hk : ∃ K : ℝ, ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, |k x t| ≤ K) :
    ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Ioc 0 T, 0 < u x t :=
  (parabolic_ibv_strong_max_principle hG hΩ hT (bc := .neumann) hu1 hu0 hpde
    hbdry hinit_nonneg hinit_pos hk).2 rfl

/-- Strong maximum principle for the parabolic Cauchy problem on a finite connected weighted graph:
a supersolution with nonnegative, non-identically-zero initial data is strictly positive on
`V × (0, T]`. -/
theorem parabolic_cauchy_strong_max_principle
    (hG : IsWeightedGraph G ω μ) {T : ℝ} (hT : 0 < T) {u u' k : V → ℝ → ℝ}
    (hu1 : IsParabolicC1 Finset.univ (Set.Ioc 0 T) u u')
    (hu0 : IsParabolicC0 Finset.univ (Set.Icc 0 T) u)
    (hpde : ∀ x, ∀ t ∈ Set.Ioc 0 T,
      u' x t - laplacianV ω μ (fun y ↦ u y t) x + k x t * u x t ≥ 0)
    (hinit_nonneg : ∀ x, 0 ≤ u x 0)
    (hinit_pos : ∃ x, 0 < u x 0)
    (hk : ∃ K : ℝ, ∀ x, ∀ t ∈ Set.Ioc 0 T, |k x t| ≤ K) :
    ∀ x, ∀ t ∈ Set.Ioc 0 T, 0 < u x t := by
  obtain ⟨K, hK⟩ := hk
  have hu_nn : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ u x t :=
    parabolic_cauchy_weak_max_principle hG hT (k := fun x t ↦ -k x t) hu1 hu0
      (fun x t ht ↦ by linarith [hpde x t ht]) hinit_nonneg
      ⟨K, fun x t ht ↦ by linarith [(abs_le.mp (hK x t ht)).1]⟩
  let kbar : ℝ := max K 0 + 1
  have hk_le : ∀ x, ∀ t ∈ Set.Ioc 0 T, k x t ≤ kbar := fun x t ht ↦
    ((abs_le.mp (hK x t ht)).2).trans (by linarith [le_max_left K 0])
  let v : V → ℝ → ℝ := fun x t ↦
    Real.exp (-kbar * t) * ∑ y : V, wholeHeatKernel ω μ x y t * u y 0
  let v' : V → ℝ → ℝ := fun x t ↦ laplacianV ω μ (fun z ↦ v z t) x + (-kbar) * v x t
  obtain ⟨hv_deriv, hv_cont, hv'_cont, hv_zero, _⟩ :=
    wholeHeatKernel_linear_exp_sol hG (-kbar) (fun y ↦ u y 0)
  have hv_le_u : ∀ x, ∀ t ∈ Set.Icc 0 T, v x t ≤ u x t :=
    parabolic_cauchy_weak_max_principle_le hG hT (u := v) (u' := v') (v := u) (v' := u')
      (k := fun _ _ ↦ -kbar)
      ((isParabolicC1_iff _ _ _ _).mpr ⟨fun x _ t _ ↦ (hv_deriv x t).hasDerivWithinAt,
        fun x _ ↦ (hv'_cont x).continuousOn⟩)
      hu1 ((isParabolicC0_iff _ _ _).mpr fun x _ ↦ (hv_cont x).continuousOn) hu0
      (fun x t ht ↦ by
        have h0 : v' x t - laplacianV ω μ (fun y ↦ v y t) x - (-kbar) * v x t = 0 := by
          dsimp only [v']; ring
        have hu_ge : 0 ≤ (kbar - k x t) * u x t :=
          mul_nonneg (sub_nonneg.mpr (hk_le x t ht)) (hu_nn x t (Set.Ioc_subset_Icc_self ht))
        linarith [hpde x t ht])
      (fun x ↦ (hv_zero x).le) ⟨-kbar, fun _ _ _ ↦ le_rfl⟩
  intro x t ht
  obtain ⟨y₀, hy₀_pos⟩ := hinit_pos
  have hv_pos : 0 < v x t := mul_pos (Real.exp_pos _) <|
    Finset.sum_pos' (fun y _ ↦ mul_nonneg (wholeHeatKernel_pos hG x y ht.1).le (hinit_nonneg y))
      ⟨y₀, Finset.mem_univ y₀, mul_pos (wholeHeatKernel_pos hG x y₀ ht.1) hy₀_pos⟩
  exact hv_pos.trans_le (hv_le_u x t (Set.Ioc_subset_Icc_self ht))

end StrongMaximumPrinciples

end Papers.arxiv_2208_06637
