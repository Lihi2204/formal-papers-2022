module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. A. Larkin, "Global Regular Solutions for
   the Multi-dimensional Kuramoto-Sivashinsky Equation posed on Smooth Domains",
   arXiv:2203.14739v1, https://arxiv.org/abs/2203.14739. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_14739.SteklovElliptic
public import PaperLib.Analysis.Sobolev.BallPoincareSobolev

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Strong–Regular Solution Concept and First-Order Integration by Parts for the K–S System

This module defines the strong-regular solution concept `IsRegularKSSolution` for the
multi-dimensional Kuramoto–Sivashinsky initial-boundary value problem `(3.1)`–`(3.4)` of
N. A. Larkin, *Global Regular Solutions for the Multi-dimensional Kuramoto-Sivashinsky Equation
posed on Smooth Domains* (`arXiv:2203.14739v1`), posed on a smooth bounded domain
$\Omega \subset \mathbb{R}^n$ ($2 \le n \le 7$), together with:

1. **Curl-free condition `(3.2)`** (`IsCurlFree`, `curlDefectL`,
   `integral_value_eq_zero_of_isCurlFree_w1p0`):
   $\partial_{x_j} u_i = \partial_{x_i} u_j$ in $L^2(\Omega)$ for all $i, j \in \mathrm{Fin}\,n$,
   and the divergence/mean-zero consequence $\int_\Omega u_{i_0}\,dx = 0$ for every curl-free
   $v \in (H^1_0(\Omega))^n$ ($n \ge 2$).
2. **Nonlinear convective term** (`ksNonlinearityLp`, `norm_ksNonlinearityLp_le`): for $u \in
   (W^{4,2}(\Omega))^n$ on a smooth bounded domain $\Omega \subset \mathbb{R}^n$ ($2 \le n \le 7$),
   the vector field with $j$-th component $\sum_{i=1}^n u_i \partial_{x_j} u_i =
   \frac{1}{2} \sum_{i=1}^n \partial_{x_j}(u_i^2)$ lies in $L^2(\Omega)$ with explicit bound
   $\|\mathcal{N}_j(u)\|_{L^2(\Omega)} \le C_s(\Omega) \sum_i \|\Delta_w^2 u_i\|_{L^2(\Omega)}
   \|\nabla u_i\|_{L^2(\Omega)}$ using the canonical constant `navierSupConst`.
3. **First-order Sobolev–Bochner integration by parts** (`integral_mul_partial_w1p0_eq_neg`):
   for $f, g \in H^1(\Omega)$ with bounded continuous representatives $F, G$ and
   $w \in H^1_0(\Omega)$,
   $$\int_\Omega (F(x) G(x)) \partial_{x_j} w(x)\,dx
     = - \int_\Omega (F(x) \partial_{x_j} g(x) + G(x) \partial_{x_j} f(x)) w(x)\,dx.$$
   Specialized to $f = g = u_i \in W^{4,2}(\Omega)$ (`inner_ksNonlinearityLp_eq_neg_half_sq`),
   this identifies $\langle \sum_i u_i \partial_{x_j} u_i, w \rangle_{L^2(\Omega)} =
   -\frac{1}{2} \sum_i \int_\Omega u_i^2 \partial_{x_j} w$, rigorously justifying the equivalence
   between conservative $\frac{1}{2} \partial_{x_j}(u_i^2)$ and convective $u_i \partial_{x_j} u_i$
   forms used in `(3.14)` and `(3.22)`.
4. **Global regular solution predicate** (`IsRegularKSSolution`): bundles spatial regularity
   $u_j(t) \in W^{4,2}(\Omega)$, Navier boundary conditions $u_j(t), \Delta_w u_j(t) \in
   H^1_0(\Omega)$ for a.e. $t > 0$, strong Bochner integrability
   $u_j \in L^\infty(\mathbb{R}^+; W^{2,2}(\Omega)) \cap L^2(\mathbb{R}^+; W^{4,2}(\Omega))$ and
   $\partial_t u_j \in L^2(\mathbb{R}^+; L^2(\Omega))$, the Bochner fundamental theorem of
   calculus $u_j(t) = u_{j0} + \int_0^t \partial_t u_j(s)\,ds$ in $L^2(\Omega)$ for a.e. $t > 0$,
   and the strong $L^2(\Omega)$ PDE `(3.1)` for a.e. $t > 0$.
5. **Overdetermination of `(3.2)`** (`nonCurlFree_initialData_counterexample`): under Navier
   boundary conditions `(3.3)`, any `IsRegularKSSolution` starting from non-curl-free admissible
   $u_0$ violates `(3.2)` a.e. on an interval $(0, r)$; `GlobalWellPosedness.lean` additionally
   shows that `(3.2)` fails for $t > 0$ even when $u_0 = \nabla \varphi_0$ is curl-free.
-/

public section

namespace Papers.arxiv_2203_14739

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Real Topology ZeroAtInfty

/-! ### Coordinate Partial Derivatives and Curl-Free Vector Fields `(3.2)` -/

/-- The `j`-th weak partial derivative $\partial_{x_j} v \in L^2(\Omega)$ of $v \in H^1(\Omega)$,
extracted as a continuous linear map via the `j`-th standard basis coordinate of `W1p.gradient`. -/
noncomputable def weakPartialL {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (j : Fin n) :
    TauCeti.W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).compLpL 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).comp
    (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))

@[simp]
theorem weakPartialL_apply_ae {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} (j : Fin n)
    (v : TauCeti.W1p volume Ω 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      weakPartialL Ω j v x = TauCeti.W1p.gradient v x j := by
  rw [weakPartialL, ContinuousLinearMap.comp_apply, TauCeti.W1p.gradientL_apply]
  filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) j :
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).coeFn_compLpL (TauCeti.W1p.gradient v)] with x hx
  rw [hx]
  rfl

theorem norm_weakPartialL_le {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} (j : Fin n)
    (v : TauCeti.W1p volume Ω 2) :
    ‖weakPartialL Ω j v‖ ≤ ‖TauCeti.W1p.gradient v‖ := by
  have hsq : ‖weakPartialL Ω j v‖ ^ 2 ≤ ‖TauCeti.W1p.gradient v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    have h1 : ∫ x in (Ω : Set _), ⟪weakPartialL Ω j v x, weakPartialL Ω j v x⟫_ℝ =
        ∫ x in (Ω : Set _), (TauCeti.W1p.gradient v x j) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [weakPartialL_apply_ae j v] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial]; ring
    have h2 : ∫ x in (Ω : Set _),
        ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient v x⟫_ℝ =
        ∫ x in (Ω : Set _), ‖TauCeti.W1p.gradient v x‖ ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq _)
    rw [h1, h2]
    have hi1 : IntegrableOn (fun x ↦ (TauCeti.W1p.gradient v x j) ^ 2) (Ω : Set _) := by
      refine (L2.integrable_inner (weakPartialL Ω j v) (weakPartialL Ω j v)).congr ?_
      filter_upwards [weakPartialL_apply_ae j v] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial]; ring
    have hi2 : IntegrableOn (fun x ↦ ‖TauCeti.W1p.gradient v x‖ ^ 2) (Ω : Set _) :=
      (L2.integrable_inner (TauCeti.W1p.gradient v) (TauCeti.W1p.gradient v)).congr
        (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq _)
    refine integral_mono_ae hi1 hi2 (Eventually.of_forall fun x ↦ ?_)
    have hle : |TauCeti.W1p.gradient v x j| ≤ ‖TauCeti.W1p.gradient v x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (TauCeti.W1p.gradient v x) j
    nlinarith [abs_nonneg (TauCeti.W1p.gradient v x j), sq_abs (TauCeti.W1p.gradient v x j)]
  nlinarith [norm_nonneg (weakPartialL Ω j v), norm_nonneg (TauCeti.W1p.gradient v)]

/-- **Curl-free condition `(3.2)`** on `(H¹(Ω))ⁿ`:
`(u_i)_{x_j} = (u_j)_{x_i}` in `L²(Ω)` for all `i, j : Fin n`. -/
def IsCurlFree {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : Fin n → TauCeti.W1p volume Ω 2) : Prop :=
  ∀ i j : Fin n, weakPartialL Ω j (u i) = weakPartialL Ω i (u j)

@[simp]
theorem isCurlFree_iff {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : Fin n → TauCeti.W1p volume Ω 2} :
    IsCurlFree Ω u ↔ ∀ i j : Fin n, weakPartialL Ω j (u i) = weakPartialL Ω i (u j) :=
  Iff.rfl

theorem isCurlFree_zero {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    IsCurlFree Ω (0 : Fin n → TauCeti.W1p volume Ω 2) := fun i j ↦ by
  simp

/-- Continuous linear map extracting the curl defect $\partial_{x_j} u_i - \partial_{x_i} u_j$ in
$L^2(\Omega)$ for $u \in (H^1(\Omega))^n$. -/
noncomputable def curlDefectL {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (i j : Fin n) :
    (Fin n → TauCeti.W1p volume Ω 2) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  (weakPartialL Ω j).comp (ContinuousLinearMap.proj i) -
    (weakPartialL Ω i).comp (ContinuousLinearMap.proj j)

@[simp]
theorem curlDefectL_apply {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} (i j : Fin n)
    (u : Fin n → TauCeti.W1p volume Ω 2) :
    curlDefectL Ω i j u = weakPartialL Ω j (u i) - weakPartialL Ω i (u j) := by
  rw [curlDefectL, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.proj_apply]

theorem isCurlFree_iff_curlDefectL_eq_zero {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : Fin n → TauCeti.W1p volume Ω 2} :
    IsCurlFree Ω u ↔ ∀ i j : Fin n, curlDefectL Ω i j u = 0 := by
  simp [sub_eq_zero]

/-! ### Nonlinear Convective Operator and First-Order Integration by Parts -/

private lemma lp_coeFn_finset_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [hx, Pi.zero_apply, Finset.sum_empty]
  | @insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hsum
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hsum]

/-- Given an a.e. bounded measurable representative $F : \mathbb{R}^n \to \mathbb{R}$ with
$|F(x)| \le M$ a.e. on $\Omega$ and any $g \in L^2(\Omega)$, the pointwise product
$x \mapsto F(x) g(x)$ belongs to $L^2(\Omega)$ with $L^2$ norm at most $M \|g\|_{L^2(\Omega)}$. -/
theorem memLp_two_mul_of_ae_bdd {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_meas : AEStronglyMeasurable F
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {M : ℝ} (hM : 0 ≤ M)
    (hF_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), |F x| ≤ M)
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∃ hmem : MemLp (fun x ↦ F x * g x) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      ‖hmem.toLp (fun x ↦ F x * g x)‖ ≤ M * ‖g‖ := by
  have hmem : MemLp (fun x ↦ F x * g x) 2 (volume.restrict (Ω : Set _)) := by
    refine ((Lp.memLp g).norm.const_mul M).mono'
      (hF_meas.mul (Lp.aestronglyMeasurable g)) ?_
    filter_upwards [hF_bdd] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  refine ⟨hmem, ?_⟩
  let pLp := hmem.toLp (fun x ↦ F x * g x)
  have hsq : ‖pLp‖ ^ 2 ≤ (M * ‖g‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, mul_pow, ← real_inner_self_eq_norm_sq,
      L2.inner_def, L2.inner_def, ← integral_const_mul]
    have h1 : ∫ x in (Ω : Set _), ⟪pLp x, pLp x⟫_ℝ = ∫ x in (Ω : Set _), (F x * g x) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial]; ring
    have h2 : ∫ x in (Ω : Set _), M ^ 2 * ⟪g x, g x⟫_ℝ =
        ∫ x in (Ω : Set _), M ^ 2 * (g x) ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        change M ^ 2 * ⟪g x, g x⟫_ℝ = M ^ 2 * (g x) ^ 2
        rw [RCLike.inner_apply, conj_trivial]; ring)
    rw [h1, h2]
    have hi1 : IntegrableOn (fun x ↦ (F x * g x) ^ 2) (Ω : Set _) := by
      refine (L2.integrable_inner pLp pLp).congr ?_
      filter_upwards [hmem.coeFn_toLp] with x hx
      change ⟪pLp x, pLp x⟫_ℝ = (F x * g x) ^ 2
      rw [hx, RCLike.inner_apply, conj_trivial]; ring
    have hi2 : IntegrableOn (fun x ↦ M ^ 2 * (g x) ^ 2) (Ω : Set _) :=
      ((L2.integrable_inner g g).const_mul (M ^ 2)).congr
        (Eventually.of_forall fun x ↦ by
          change M ^ 2 * ⟪g x, g x⟫_ℝ = M ^ 2 * (g x) ^ 2
          rw [RCLike.inner_apply, conj_trivial]; ring)
    refine integral_mono_ae hi1 hi2 ?_
    filter_upwards [hF_bdd] with x hx
    have hFx : (F x) ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg (F x), sq_abs (F x)]
    calc (F x * g x) ^ 2 = (F x) ^ 2 * (g x) ^ 2 := by ring
      _ ≤ M ^ 2 * (g x) ^ 2 := mul_le_mul_of_nonneg_right hFx (sq_nonneg _)
  have hnn : 0 ≤ M * ‖g‖ := mul_nonneg hM (norm_nonneg g)
  nlinarith [norm_nonneg pLp]

/-- Given a bounded continuous representative $F : \mathbb{R}^n \to \mathbb{R}$ with
$|F(x)| \le M$ and any $g \in L^2(\Omega)$, the pointwise product $x \mapsto F(x) g(x)$ belongs to
$L^2(\Omega)$ with $L^2$ norm at most $M \|g\|_{L^2(\Omega)}$. -/
theorem memLp_two_mul_of_bdd {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF_cont : Continuous F) {M : ℝ} (hM : 0 ≤ M)
    (hF_bdd : ∀ x, |F x| ≤ M)
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∃ hmem : MemLp (fun x ↦ F x * g x) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      ‖hmem.toLp (fun x ↦ F x * g x)‖ ≤ M * ‖g‖ :=
  memLp_two_mul_of_ae_bdd hF_cont.aestronglyMeasurable hM (Eventually.of_forall hF_bdd) g

private lemma memLp_two_mul_bdd {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF_cont : Continuous F) {M : ℝ}
    (hF_bdd : ∀ x, |F x| ≤ M)
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    MemLp (fun x ↦ F x * g x) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  refine ((Lp.memLp g).norm.const_mul M).mono'
    (hF_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hF_bdd x) (abs_nonneg _)

private lemma memLp_value4_mul {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (v : TauCeti.Wkp volume Ω 2 4)
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    MemLp (fun x ↦ TauCeti.Wkp.value 4 v x * g x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨T₀, C₀, hC₀, hT₀⟩ := PDE.exists_zeroAtInfty_sup_bound_wkp hn hΩ (m := 4) (by omega)
  have hbdd : ∀ᵐ x ∂volume.restrict (Ω : Set _), |TauCeti.Wkp.value 4 v x| ≤ C₀ * ‖v‖ := by
    filter_upwards [(hT₀ v).1] with x hx
    rw [hx]
    exact (hT₀ v).2 x
  exact (memLp_two_mul_of_ae_bdd (Lp.aestronglyMeasurable _) (mul_nonneg hC₀ (norm_nonneg v))
    hbdd g).1

/-- The $j$-th component $\mathcal{N}_j(u) = \sum_{i=1}^n u_i \partial_{x_j} u_i \in L^2(\Omega)$
of the Kuramoto–Sivashinsky convective nonlinearity $\frac{1}{2} \sum_{i=1}^n (u_i^2)_{x_j}$,
defined directly on canonical `Wkp.value 4 (u i)` and `weakPartialL` for $2 \le n \le 7$ and
smooth bounded $\Omega$. -/
noncomputable def ksNonlinearityLp {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : Fin n → TauCeti.Wkp volume Ω 2 4) (j : Fin n) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  ∑ i : Fin n,
    (memLp_value4_mul hn hn7 hΩ (u i)
      (weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 (u i)))).toLp
      (fun x ↦ TauCeti.Wkp.value 4 (u i) x *
        weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 (u i)) x)

theorem ksNonlinearityLp_apply_ae {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : Fin n → TauCeti.Wkp volume Ω 2 4) (j : Fin n) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ksNonlinearityLp hn hn7 hΩ u j x =
        ∑ i : Fin n,
          TauCeti.Wkp.value 4 (u i) x *
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u i)) x j := by
  dsimp only [ksNonlinearityLp]
  have hsum := lp_coeFn_finset_sum (Finset.univ : Finset (Fin n)) (fun i ↦
    (memLp_value4_mul hn hn7 hΩ (u i)
      (weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 (u i)))).toLp
      (fun x ↦ TauCeti.Wkp.value 4 (u i) x *
        weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 (u i)) x))
  have hall : ∀ᵐ x ∂volume.restrict (Ω : Set _), ∀ i : Fin n,
      ((memLp_value4_mul hn hn7 hΩ (u i)
        (weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 (u i)))).toLp
        (fun y ↦ TauCeti.Wkp.value 4 (u i) y *
          weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 (u i)) y)) x =
        TauCeti.Wkp.value 4 (u i) x *
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u i)) x j := by
    rw [ae_all_iff]
    intro i
    filter_upwards [(memLp_value4_mul hn hn7 hΩ (u i)
        (weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 (u i)))).coeFn_toLp,
      weakPartialL_apply_ae j (TauCeti.Wkp.firstOrder 3 (u i))] with x hx1 hx2
    rw [hx1, hx2]
  filter_upwards [hsum, hall] with x hx_sum hx_all
  rw [hx_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hx_all i

/-- Pointwise $L^2(\Omega)$ norm bound on the convective nonlinearity under Navier boundary
conditions (used in `(3.12)` and `(3.16)`):
$\|\mathcal{N}_j(u)\|_{L^2(\Omega)} \le C_s(\Omega) \sum_{i=1}^n \|\Delta_w^2 u_i\|_{L^2(\Omega)}
\|\nabla u_i\|_{L^2(\Omega)}$. -/
theorem norm_ksNonlinearityLp_le {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : Fin n → TauCeti.Wkp volume Ω 2 4)
    (hu_bc1 : ∀ i, TauCeti.Wkp.firstOrder 3 (u i) ∈ TauCeti.w1p0Submodule volume Ω 2)
    (hu_bc2 : ∀ i, TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 (u i)) ∈
      TauCeti.w1p0Submodule volume Ω 2)
    (j : Fin n) :
    ‖ksNonlinearityLp hn hn7 hΩ u j‖ ≤
      ∑ i : Fin n,
        (navierSupConst hn hn7 hΩ *
          ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u i))‖) *
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u i))‖ := by
  dsimp only [ksNonlinearityLp]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  let M_i : ℝ :=
    navierSupConst hn hn7 hΩ * ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u i))‖
  have hM_nn : 0 ≤ M_i := mul_nonneg (navierSupConst_nonneg hn hn7 hΩ) (norm_nonneg _)
  have hbdd_i : ∀ᵐ x ∂volume.restrict (Ω : Set _), |TauCeti.Wkp.value 4 (u i) x| ≤ M_i :=
    ae_abs_value_le_navierSupConst_mul_bilaplacian hn hn7 hΩ (u i) (hu_bc1 i) (hu_bc2 i)
  obtain ⟨hmem_i, hterm⟩ := memLp_two_mul_of_ae_bdd (Lp.aestronglyMeasurable _) hM_nn hbdd_i
    (weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 (u i)))
  have heq_lp : (memLp_value4_mul hn hn7 hΩ (u i)
      (weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 (u i)))).toLp
      (fun x ↦ TauCeti.Wkp.value 4 (u i) x *
        weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 (u i)) x) =
      hmem_i.toLp (fun x ↦ TauCeti.Wkp.value 4 (u i) x *
        weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 (u i)) x) :=
    MemLp.toLp_congr _ _ EventuallyEq.rfl
  rw [heq_lp]
  have hgrad := norm_weakPartialL_le j (TauCeti.Wkp.firstOrder 3 (u i))
  exact hterm.trans (mul_le_mul_of_nonneg_left hgrad hM_nn)

private lemma integral_mul_partial_ofTestFunction_eq_neg {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (f g : TauCeti.W1p volume Ω 2)
    {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_ae : (TauCeti.W1p.value f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] F)
    (hG_ae : (TauCeti.W1p.value g : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] G)
    (fgLp dfgLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (j : Fin n)
    (hfg_ae : (fgLp : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ F x * G x)
    (hdfg_ae : (dfgLp : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ F x * weakPartialL Ω j g x + G x * weakPartialL Ω j f x)
    (φ : 𝓓(Ω, ℝ)) :
    ⟪fgLp, weakPartialL Ω j (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ =
      -⟪dfgLp, TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ := by
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  have hleib := TauCeti.hasWeakFDerivOn_iff.mp (TauCeti.W1p.hasWeakFDerivOn_mul_of_w12 f g) ej
  have hibp := hleib.integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hlhs_eq : ⟪fgLp, weakPartialL Ω j (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ =
      ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x ej •
        (TauCeti.W1p.value f x * TauCeti.W1p.value g x) := by
    rw [L2.inner_def]
    have hsupp : Function.support
        (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x ej •
          (TauCeti.W1p.value f x * TauCeti.W1p.value g x)) ⊆ (Ω : Set _) := by
      intro x hx
      have hne : lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x ej ≠ 0 := fun h0 ↦
        Function.mem_support.mp hx (by simp [h0])
      have hfd_ne : fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x ≠ 0 := by
        intro h0
        rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, h0,
          zero_apply] at hne
        exact hne rfl
      exact φ.tsupport_subset ((tsupport_fderiv_subset ℝ) (subset_tsupport _ hfd_ne))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ by_contra fun hne ↦ hx (hsupp hne))]
    refine integral_congr_ae ?_
    have hgrad_ae : (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x := by
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
    have hgrad_φ : ∀ᵐ x ∂volume.restrict (Ω : Set _),
        weakPartialL Ω j (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x =
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x ej := by
      filter_upwards [weakPartialL_apply_ae j (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ),
        hgrad_ae] with x hx1 hx2
      rw [hx1, hx2, (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
        ← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    filter_upwards [hfg_ae, hF_ae, hG_ae, hgrad_φ] with x hfg hFx hGx hgφ
    have hfx : TauCeti.W1p.value f x = F x := hFx
    have hgx : TauCeti.W1p.value g x = G x := hGx
    have hfgx : fgLp x = F x * G x := hfg
    rw [RCLike.inner_apply, conj_trivial, smul_eq_mul, hfgx, hfx, hgx, hgφ, mul_comm]
  have hrhs_eq : ⟪dfgLp, TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ =
      ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x •
        ((innerSL ℝ (TauCeti.W1p.value f x • TauCeti.W1p.gradient g x +
          TauCeti.W1p.value g x • TauCeti.W1p.gradient f x)) ej) := by
    rw [L2.inner_def]
    have hsupp : Function.support
        (fun x ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x •
          ((innerSL ℝ (TauCeti.W1p.value f x • TauCeti.W1p.gradient g x +
            TauCeti.W1p.value g x • TauCeti.W1p.gradient f x)) ej)) ⊆ (Ω : Set _) := by
      intro x hx
      have hne : (φ : EuclideanSpace ℝ (Fin n) → ℝ) x ≠ 0 := fun h0 ↦
        Function.mem_support.mp hx (by simp [h0])
      exact φ.tsupport_subset (subset_tsupport _ hne)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ by_contra fun hne ↦ hx (hsupp hne))]
    refine integral_congr_ae ?_
    have hval_φ : (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        (φ : EuclideanSpace ℝ (Fin n) → ℝ) := by
      rw [TauCeti.W1p.value_ofTestFunctionₗ]
      exact TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ
    filter_upwards [hdfg_ae, hF_ae, hG_ae, weakPartialL_apply_ae j f, weakPartialL_apply_ae j g,
      hval_φ] with x hdfg hFx hGx hpf hpg hφx
    have hinn : (innerSL ℝ (TauCeti.W1p.value f x • TauCeti.W1p.gradient g x +
        TauCeti.W1p.value g x • TauCeti.W1p.gradient f x)) ej =
        TauCeti.W1p.value f x * TauCeti.W1p.gradient g x j +
          TauCeti.W1p.value g x * TauCeti.W1p.gradient f x j := by
      change ⟪TauCeti.W1p.value f x • TauCeti.W1p.gradient g x +
        TauCeti.W1p.value g x • TauCeti.W1p.gradient f x, ej⟫_ℝ = _
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right,
        one_mul, one_mul, conj_trivial, conj_trivial]
    have h1 : ⟪dfgLp x, TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x⟫_ℝ =
        dfgLp x * (φ : EuclideanSpace ℝ (Fin n) → ℝ) x := by
      rw [RCLike.inner_apply, conj_trivial, hφx, mul_comm]
    have h2 : dfgLp x =
        F x * TauCeti.W1p.gradient g x j + G x * TauCeti.W1p.gradient f x j := by
      have hdx : dfgLp x = F x * weakPartialL Ω j g x + G x * weakPartialL Ω j f x := hdfg
      rw [hdx, hpf, hpg]
    have h3 : (φ : EuclideanSpace ℝ (Fin n) → ℝ) x •
        ((innerSL ℝ (TauCeti.W1p.value f x • TauCeti.W1p.gradient g x +
          TauCeti.W1p.value g x • TauCeti.W1p.gradient f x)) ej) =
        (φ : EuclideanSpace ℝ (Fin n) → ℝ) x *
          (F x * TauCeti.W1p.gradient g x j + G x * TauCeti.W1p.gradient f x j) := by
      have hfx : TauCeti.W1p.value f x = F x := hFx
      have hgx : TauCeti.W1p.value g x = G x := hGx
      rw [smul_eq_mul, hinn, hfx, hgx]
    rw [h1, h2, h3]
    ring
  rw [hlhs_eq, hrhs_eq, hibp]

/-- **First-order Sobolev Leibniz integration by parts against $H^1_0(\Omega)$**:
if $f, g \in H^1(\Omega)$ admit bounded continuous representatives $F, G : \mathbb{R}^n \to
\mathbb{R}$ almost everywhere on $\Omega$, then for every coordinate $j : \mathrm{Fin}\,n$ and
every $w \in H^1_0(\Omega)$,
$$\int_\Omega (F(x) G(x)) \partial_{x_j} w(x)\,dx
  = - \int_\Omega (F(x) \partial_{x_j} g(x) + G(x) \partial_{x_j} f(x)) w(x)\,dx.$$ -/
theorem integral_mul_partial_w1p0_eq_neg {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (f g : TauCeti.W1p volume Ω 2)
    {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_cont : Continuous F) (hG_cont : Continuous G)
    {M_F M_G : ℝ} (hF_bdd : ∀ x, |F x| ≤ M_F) (hG_bdd : ∀ x, |G x| ≤ M_G)
    (hF_ae : (TauCeti.W1p.value f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] F)
    (hG_ae : (TauCeti.W1p.value g : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] G)
    (j : Fin n) (w : TauCeti.W1p volume Ω 2) (hw : w ∈ TauCeti.w1p0Submodule volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (F x * G x) * weakPartialL Ω j w x =
      -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (F x * weakPartialL Ω j g x + G x * weakPartialL Ω j f x) * TauCeti.W1p.value w x := by
  have hmem_fg := memLp_two_mul_bdd hF_cont hF_bdd (TauCeti.W1p.value g)
  have hmem_dfg := (memLp_two_mul_bdd hF_cont hF_bdd (weakPartialL Ω j g)).add
    (memLp_two_mul_bdd hG_cont hG_bdd (weakPartialL Ω j f))
  let fgLp := hmem_fg.toLp (fun x ↦ F x * TauCeti.W1p.value g x)
  let dfgLp := hmem_dfg.toLp
    (fun x ↦ F x * weakPartialL Ω j g x + G x * weakPartialL Ω j f x)
  have hfg_ae : (fgLp : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ F x * G x := by
    filter_upwards [hmem_fg.coeFn_toLp, hG_ae] with x hx1 hx2
    rw [hx1, hx2]
  have hdfg_ae : (dfgLp : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ F x * weakPartialL Ω j g x + G x * weakPartialL Ω j f x :=
    hmem_dfg.coeFn_toLp
  suffices hinner : ⟪fgLp, weakPartialL Ω j w⟫_ℝ = -⟪dfgLp, TauCeti.W1p.value w⟫_ℝ by
    have hlhs : ⟪fgLp, weakPartialL Ω j w⟫_ℝ =
        ∫ x in (Ω : Set _), (F x * G x) * weakPartialL Ω j w x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hfg_ae] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    have hrhs : ⟪dfgLp, TauCeti.W1p.value w⟫_ℝ =
        ∫ x in (Ω : Set _),
          (F x * weakPartialL Ω j g x + G x * weakPartialL Ω j f x) * TauCeti.W1p.value w x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hdfg_ae] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    linarith
  let s : Set (TauCeti.W1p volume Ω 2) :=
    {v | ⟪fgLp, weakPartialL Ω j v⟫_ℝ = -⟪dfgLp, TauCeti.W1p.value v⟫_ℝ}
  have hs_closed : IsClosed s := by
    refine isClosed_eq ?_ ?_
    · exact ((innerSL ℝ fgLp).comp (weakPartialL Ω j)).continuous.congr fun v ↦ rfl
    · exact (-((innerSL ℝ dfgLp).comp
        (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))).continuous.congr fun v ↦ by
        simp [ContinuousLinearMap.comp_apply]
  exact TauCeti.w1p0Submodule_subset_of_isClosed hs_closed
    (fun φ ↦ integral_mul_partial_ofTestFunction_eq_neg f g hF_ae hG_ae fgLp dfgLp j hfg_ae hdfg_ae
      φ) hw

/-- Specialization of `integral_mul_partial_w1p0_eq_neg` to `ksNonlinearityLp`: for any
$u \in (W^{4,2}(\Omega))^n$ and any test function $w \in H^1_0(\Omega)$,
$$\langle \mathcal{N}_j(u), w \rangle_{L^2(\Omega)}
  = -\frac{1}{2} \sum_{i=1}^n \int_\Omega (u_i(x))^2 \partial_{x_j} w(x)\,dx.$$ -/
theorem inner_ksNonlinearityLp_eq_neg_half_sq {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : Fin n → TauCeti.Wkp volume Ω 2 4) (j : Fin n)
    (w : TauCeti.W1p volume Ω 2) (hw : w ∈ TauCeti.w1p0Submodule volume Ω 2) :
    ⟪ksNonlinearityLp hn hn7 hΩ u j, TauCeti.W1p.value w⟫_ℝ =
      -(1 / 2 : ℝ) * ∑ i : Fin n,
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (TauCeti.Wkp.value 4 (u i) x) ^ 2 * weakPartialL Ω j w x := by
  obtain ⟨T₀, C₀, _, hT₀⟩ := PDE.exists_zeroAtInfty_sup_bound_wkp hn hΩ (m := 4) (by omega)
  dsimp only [ksNonlinearityLp]
  rw [sum_inner]
  have hterm : ∀ i : Fin n,
      ⟪(memLp_value4_mul hn hn7 hΩ (u i)
        (weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 (u i)))).toLp
        (fun x ↦ TauCeti.Wkp.value 4 (u i) x *
          weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 (u i)) x),
        TauCeti.W1p.value w⟫_ℝ =
      -(1 / 2 : ℝ) * ∫ x in (Ω : Set _),
        (TauCeti.Wkp.value 4 (u i) x) ^ 2 * weakPartialL Ω j w x := fun i ↦ by
    let fi := TauCeti.Wkp.firstOrder 3 (u i)
    let Fi : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ T₀ (u i) x
    have hFi_cont : Continuous Fi := (T₀ (u i)).continuous
    have hFi_ae : (TauCeti.W1p.value fi : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (Ω : Set _)] Fi := by
      rw [TauCeti.Wkp.value_firstOrder]
      exact (hT₀ (u i)).1
    have hibp := integral_mul_partial_w1p0_eq_neg fi fi hFi_cont hFi_cont
      ((hT₀ (u i)).2) ((hT₀ (u i)).2) hFi_ae hFi_ae j w hw
    have hlhs : ⟪(memLp_value4_mul hn hn7 hΩ (u i) (weakPartialL Ω j fi)).toLp
        (fun x ↦ TauCeti.Wkp.value 4 (u i) x * weakPartialL Ω j fi x),
        TauCeti.W1p.value w⟫_ℝ =
        ∫ x in (Ω : Set _), (Fi x * weakPartialL Ω j fi x) * TauCeti.W1p.value w x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_value4_mul hn hn7 hΩ (u i) (weakPartialL Ω j fi)).coeFn_toLp,
        (hT₀ (u i)).1] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hrhs_two : ∫ x in (Ω : Set _),
        (Fi x * weakPartialL Ω j fi x + Fi x * weakPartialL Ω j fi x) * TauCeti.W1p.value w x =
        2 * ∫ x in (Ω : Set _), (Fi x * weakPartialL Ω j fi x) * TauCeti.W1p.value w x := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    have hsq : ∫ x in (Ω : Set _), (Fi x * Fi x) * weakPartialL Ω j w x =
        ∫ x in (Ω : Set _), (TauCeti.Wkp.value 4 (u i) x) ^ 2 * weakPartialL Ω j w x := by
      refine integral_congr_ae ?_
      filter_upwards [(hT₀ (u i)).1] with x hx
      rw [hx]
      ring
    rw [hsq, hrhs_two] at hibp
    rw [hlhs]
    linarith
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hterm i

/-- Difference identity for the Kuramoto–Sivashinsky nonlinearity tested against
$w \in H^1_0(\Omega)$ (equation `(3.22)` in the uniqueness proof of Lemma 3.3):
$$\langle \mathcal{N}_j(u) - \mathcal{N}_j(v), w \rangle_{L^2(\Omega)}
  = -\frac{1}{2} \sum_{i=1}^n \int_\Omega (u_i(x) + v_i(x))(u_i(x) - v_i(x))
      \partial_{x_j} w(x)\,dx.$$ -/
theorem inner_sub_ksNonlinearityLp_eq {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u v : Fin n → TauCeti.Wkp volume Ω 2 4) (j : Fin n)
    (w : TauCeti.W1p volume Ω 2) (hw : w ∈ TauCeti.w1p0Submodule volume Ω 2) :
    ⟪ksNonlinearityLp hn hn7 hΩ u j - ksNonlinearityLp hn hn7 hΩ v j, TauCeti.W1p.value w⟫_ℝ =
      -(1 / 2 : ℝ) * ∑ i : Fin n,
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ((TauCeti.Wkp.value 4 (u i) x + TauCeti.Wkp.value 4 (v i) x) *
            (TauCeti.Wkp.value 4 (u i) x - TauCeti.Wkp.value 4 (v i) x)) *
            weakPartialL Ω j w x := by
  rw [inner_sub_left, inner_ksNonlinearityLp_eq_neg_half_sq hn hn7 hΩ u j w hw,
    inner_ksNonlinearityLp_eq_neg_half_sq hn hn7 hΩ v j w hw]
  have hsub : (∑ i : Fin n, ∫ x in (Ω : Set _),
        (TauCeti.Wkp.value 4 (u i) x) ^ 2 * weakPartialL Ω j w x) -
      (∑ i : Fin n, ∫ x in (Ω : Set _),
        (TauCeti.Wkp.value 4 (v i) x) ^ 2 * weakPartialL Ω j w x) =
      ∑ i : Fin n, ∫ x in (Ω : Set _),
        ((TauCeti.Wkp.value 4 (u i) x + TauCeti.Wkp.value 4 (v i) x) *
          (TauCeti.Wkp.value 4 (u i) x - TauCeti.Wkp.value 4 (v i) x)) *
          weakPartialL Ω j w x := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_u : IntegrableOn
        (fun x ↦ (TauCeti.Wkp.value 4 (u i) x) ^ 2 * weakPartialL Ω j w x) (Ω : Set _) := by
      have hm := memLp_value4_mul hn hn7 hΩ (u i) (TauCeti.Wkp.value 4 (u i))
      let p_u := hm.toLp (fun x ↦ TauCeti.Wkp.value 4 (u i) x * TauCeti.Wkp.value 4 (u i) x)
      refine (L2.integrable_inner p_u (weakPartialL Ω j w)).congr ?_
      filter_upwards [hm.coeFn_toLp] with x hx
      rw [RCLike.inner_apply, conj_trivial, hx]
      ring
    have hi_v : IntegrableOn
        (fun x ↦ (TauCeti.Wkp.value 4 (v i) x) ^ 2 * weakPartialL Ω j w x) (Ω : Set _) := by
      have hm := memLp_value4_mul hn hn7 hΩ (v i) (TauCeti.Wkp.value 4 (v i))
      let p_v := hm.toLp (fun x ↦ TauCeti.Wkp.value 4 (v i) x * TauCeti.Wkp.value 4 (v i) x)
      refine (L2.integrable_inner p_v (weakPartialL Ω j w)).congr ?_
      filter_upwards [hm.coeFn_toLp] with x hx
      rw [RCLike.inner_apply, conj_trivial, hx]
      ring
    rw [← integral_sub hi_u hi_v]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  linarith

/-- For any bounded open domain $\Omega \subset \mathbb{R}^n$ ($n \ge 2$), every curl-free
$H^1_0(\Omega)$ vector field $v \in (H^1_0(\Omega))^n$ has zero coordinate means
$\int_\Omega v_{i_0}(x)\,dx = 0$ for all $i_0 : \mathrm{Fin}\,n$. -/
theorem integral_value_eq_zero_of_isCurlFree_w1p0 {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {v : Fin n → TauCeti.W1p volume Ω 2}
    (hv_bc : ∀ j : Fin n, v j ∈ TauCeti.w1p0Submodule volume Ω 2)
    (hv_cf : IsCurlFree Ω v) (i₀ : Fin n) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), TauCeti.W1p.value (v i₀) x = 0 := by
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  let i₁ : Fin n := if i₀.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h
    dsimp only [i₁] at h
    split_ifs at h with h0
    · have hv := congrArg Fin.val h; simp only at hv; omega
    · exact h0 (congrArg Fin.val h)
  let μΩ : Measure (EuclideanSpace ℝ (Fin n)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let oneW : TauCeti.W1p volume Ω 2 := TauCeti.W1p.const (mu := volume) (Omega := Ω) (p := 2) 1
  have hone_val : (TauCeti.W1p.value oneW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μΩ]
      fun _ ↦ (1 : ℝ) := by
    rw [TauCeti.W1p.value_const]
    exact Lp.coeFn_const (2 : ℝ≥0∞) μΩ (1 : ℝ)
  have hone_part : ∀ k : Fin n,
      (weakPartialL Ω k oneW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μΩ] fun _ ↦ (0 : ℝ) := fun k ↦ by
    filter_upwards [weakPartialL_apply_ae k oneW,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2 μΩ] with x hx hz
    rw [hx, TauCeti.W1p.gradient_const, hz]
    simp
  obtain ⟨xW, hx_val, hx_grad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (Omega := Ω) (p := 2) hΩ_bdd (EuclideanSpace.proj (𝕜 := ℝ) i₁)
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R' : ℝ := max R 0
  have hR'_nn : 0 ≤ R' := le_max_right R 0
  let G : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ max (-R') (min R' (EuclideanSpace.proj (𝕜 := ℝ) i₁ x))
  have hG_cont : Continuous G :=
    continuous_const.max (continuous_const.min (EuclideanSpace.proj (𝕜 := ℝ) i₁).continuous)
  have hG_bdd : ∀ x, |G x| ≤ R' := fun x ↦ by
    refine abs_le.mpr ⟨le_max_left _ _, ?_⟩
    exact max_le (by linarith) (min_le_left _ _)
  have hG_ae : (TauCeti.W1p.value xW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μΩ] G := by
    have hae_mem : ∀ᵐ x ∂μΩ, x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      ae_restrict_mem Ω.isOpen.measurableSet
    filter_upwards [hx_val, hae_mem] with x hx hmx
    have hnorm_le : ‖x‖ ≤ R' := by
      have hcb := hR hmx
      rw [Metric.mem_closedBall, dist_zero_right] at hcb
      exact hcb.trans (le_max_left _ _)
    have habs_le : |x i₁| ≤ R' := by
      have hcoord : |x i₁| ≤ ‖x‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i₁
      exact hcoord.trans hnorm_le
    rcases abs_le.mp habs_le with ⟨hle1, hle2⟩
    have hproj : EuclideanSpace.proj (𝕜 := ℝ) i₁ x = x i₁ := rfl
    rw [hx]
    dsimp only [G]
    rw [hproj, min_eq_right hle2, max_eq_right hle1]
  have hx_part_eq : ∀ k : Fin n,
      (weakPartialL Ω k xW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μΩ]
        fun _ ↦ if k = i₁ then (1 : ℝ) else 0 := fun k ↦ by
    filter_upwards [weakPartialL_apply_ae k xW, hx_grad] with x hx1 hx2
    rw [hx1]
    have hx2k : TauCeti.W1p.gradient xW x k =
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
          (EuclideanSpace.proj (𝕜 := ℝ) i₁)) k :=
      congrArg (fun y : EuclideanSpace ℝ (Fin n) ↦ y k) hx2
    rw [hx2k]
    let e_k : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k (1 : ℝ)
    let y : EuclideanSpace ℝ (Fin n) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (EuclideanSpace.proj (𝕜 := ℝ) i₁)
    have hdual : y k = (EuclideanSpace.proj (𝕜 := ℝ) i₁) e_k := by
      have h1 : ⟪y, e_k⟫_ℝ = y k := by
        dsimp only [e_k]
        rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
      have h2 : ⟪y, e_k⟫_ℝ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) y) e_k :=
        (InnerProductSpace.toDual_apply_apply (x := y) (y := e_k)).symm
      rw [← h1, h2]
      simp [y]
    rw [hdual]
    change (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin n)) i₁ = _
    simp [eq_comm]
  have hibp₁ := integral_mul_partial_w1p0_eq_neg oneW xW continuous_const hG_cont
    (M_F := 1) (M_G := R') (fun _ ↦ by norm_num) hG_bdd hone_val hG_ae i₁ (v i₀) (hv_bc i₀)
  have hibp₂ := integral_mul_partial_w1p0_eq_neg oneW xW continuous_const hG_cont
    (M_F := 1) (M_G := R') (fun _ ↦ by norm_num) hG_bdd hone_val hG_ae i₀ (v i₁) (hv_bc i₁)
  have hlhs_eq : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (1 * G x) * weakPartialL Ω i₁ (v i₀) x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (1 * G x) * weakPartialL Ω i₀ (v i₁) x := by
    rw [hv_cf i₀ i₁]
  have hrhs₁ : (-∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (1 * weakPartialL Ω i₁ xW x + G x * weakPartialL Ω i₁ oneW x) *
          TauCeti.W1p.value (v i₀) x) =
      -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), TauCeti.W1p.value (v i₀) x := by
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hx_part_eq i₁, hone_part i₁] with x hx1 hx0
    simp [hx1, hx0]
  have hrhs₂ : (-∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (1 * weakPartialL Ω i₀ xW x + G x * weakPartialL Ω i₀ oneW x) *
          TauCeti.W1p.value (v i₁) x) = 0 := by
    rw [neg_eq_zero]
    have hz : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (1 * weakPartialL Ω i₀ xW x + G x * weakPartialL Ω i₀ oneW x) *
          TauCeti.W1p.value (v i₁) x =
        ∫ _x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (0 : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [hx_part_eq i₀, hone_part i₀] with x hx1 hx0
      simp [hx1, hx0, hi₀₁]
    rwa [integral_zero] at hz
  linarith

/-! ### Global Strong–Regular Solution Predicate for `(3.1)`–`(3.4)` -/

/-- **Global regular solution of the multi-dimensional Kuramoto–Sivashinsky IBVP `(3.1)`, `(3.3)`,
`(3.4)`** on $\Omega \times (0, \infty)$ ($2 \le n \le 7$):
given initial data $u_0 \in (W^{2,2}(\Omega))^n$, a pair $(u, u_t)$ with
$u : \mathbb{R} \to \mathrm{Fin}\,n \to W^{4,2}(\Omega)$ and
$u_t : \mathbb{R} \to \mathrm{Fin}\,n \to L^2(\Omega)$ is a global regular solution if:
1. **Bochner regularity**:
   - $t \mapsto \mathrm{lowerOrderIter}_{2 \le 4}(u_j(t)) \in
     L^\infty((0, \infty); W^{2,2}(\Omega))$,
   - $t \mapsto u_j(t) \in L^2((0, \infty); W^{4,2}(\Omega))$,
   - $t \mapsto u_{jt}(t) \in L^2((0, \infty); L^2(\Omega))$;
2. **Navier boundary conditions `(3.3)`** for a.e. $t \in (0, \infty)$:
   $u_j(t) \in H^1_0(\Omega)$ and $\Delta_w u_j(t) \in H^1_0(\Omega)$;
3. **Initial condition `(3.4)` and Bochner time-derivative identity**: for a.e. $t > 0$ and
   every $j : \mathrm{Fin}\,n$,
   $$u_j(t)|_{L^2(\Omega)} = u_{0, j}|_{L^2(\Omega)} + \int_0^t u_{jt}(s)\,ds;$$
4. **Strong $L^2(\Omega)$ Kuramoto–Sivashinsky PDE `(3.1)`** for a.e. $t \in (0, \infty)$ and
   every $j : \mathrm{Fin}\,n$:
   $$u_{jt}(t) + \Delta_w^2 u_j(t) + \Delta_w u_j(t)
     + \sum_{i=1}^n u_i(t) \partial_{x_j} u_i(t) = 0 \quad \text{in } L^2(\Omega).$$
(The auxiliary gradient-compatibility equation `(3.2)` is analyzed separately via `IsCurlFree`,
`nonCurlFree_initialData_counterexample`, and `curlFree_initialData_breaks_curlFree_counterexample`;
see `README.md`, `## Formalization Notes`.) -/
structure IsRegularKSSolution {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u₀ : Fin n → TauCeti.Wkp volume Ω 2 2)
    (u : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4)
    (u_t : ℝ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) : Prop where
  /-- $u_j \in L^\infty(\mathbb{R}^+; H^2(\Omega))$. -/
  memLp_top_h2 : ∀ j : Fin n,
    MemLp (fun t ↦ TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ 4) (u t j)) ⊤
      (volume.restrict (Ioi (0 : ℝ)))
  /-- $u_j \in L^2(\mathbb{R}^+; H^4(\Omega))$. -/
  memLp_two_h4 : ∀ j : Fin n,
    MemLp (fun t ↦ u t j) 2 (volume.restrict (Ioi (0 : ℝ)))
  /-- $(u_j)_t \in L^2(\mathbb{R}^+; L^2(\Omega))$. -/
  memLp_two_dt : ∀ j : Fin n,
    MemLp (fun t ↦ u_t t j) 2 (volume.restrict (Ioi (0 : ℝ)))
  /-- Homogeneous Dirichlet trace $u_j|_{\partial\Omega} = 0$ (`u_j(t) ∈ H¹₀(Ω)`)
  for a.e. $t > 0$. -/
  dirichlet_u : ∀ j : Fin n, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
    TauCeti.Wkp.firstOrder 3 (u t j) ∈ TauCeti.w1p0Submodule volume Ω 2
  /-- Homogeneous Navier Laplacian trace $\Delta u_j|_{\partial\Omega} = 0$
  (`Δ_w u_j(t) ∈ H¹₀(Ω)`) for a.e. $t > 0$. -/
  dirichlet_laplacian : ∀ j : Fin n, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
    TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 (u t j)) ∈
      TauCeti.w1p0Submodule volume Ω 2
  /-- Bochner fundamental theorem of calculus $u_j(t) = u_{j0} + \int_0^t u_{jt}(s)\,ds$ in
  $L^2(\Omega)$ for a.e. $t > 0$, encoding `(3.4)` $u_j(0) = u_{j0}$ in the continuous $L^2$
  primitive sense and weak time derivative $u_{jt}$. -/
  bochner_ftc : ∀ j : Fin n, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
    TauCeti.Wkp.value 4 (u t j) =
      TauCeti.Wkp.value 2 (u₀ j) + ∫ s in (0 : ℝ)..t, u_t s j
  /-- Strong $L^2(\Omega)$ PDE `(3.1)`:
  $(u_j)_t + \Delta^2 u_j + \Delta u_j + \frac{1}{2} \sum_i (u_i^2)_{x_j} = 0$ for a.e. $t > 0$. -/
  pde_ae : ∀ j : Fin n, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
    u_t t j +
      TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u t j)) +
      TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (u t j)) +
      ksNonlinearityLp hn hn7 hΩ (u t) j = 0

/-- On any finite time interval $(0, T_1)$ with $T_1 \ge 0$, `u_t · j` belongs to
$L^2((0, T_1); L^2(\Omega))$. -/
theorem IsRegularKSSolution.memLp_two_dt_Ioo {n : ℕ} {hn : 2 ≤ n} {hn7 : n ≤ 7}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2}
    {u : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4}
    {u_t : ℝ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hsol : IsRegularKSSolution hn hn7 hΩ u₀ u u_t) (j : Fin n) (T₁ : ℝ) :
    MemLp (fun t ↦ u_t t j) 2 (volume.restrict (Ioo 0 T₁)) :=
  (hsol.memLp_two_dt j).mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)

/-- For any `IsRegularKSSolution`, the continuous $L^2(\Omega)$ Bochner primitive representative
$t \mapsto u_{0, j}|_{L^2} + \int_0^t u_{jt}(s)\,ds$ converges to $u_{0, j}|_{L^2}$ in $L^2(\Omega)$
as $t \to 0^+$. -/
theorem IsRegularKSSolution.tendsto_primitive_zero {n : ℕ} {hn : 2 ≤ n} {hn7 : n ≤ 7}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2}
    {u : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4}
    {u_t : ℝ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hsol : IsRegularKSSolution hn hn7 hΩ u₀ u u_t) (j : Fin n) :
    Filter.Tendsto (fun t : ℝ ↦ TauCeti.Wkp.value 2 (u₀ j) + ∫ s in (0 : ℝ)..t, u_t s j)
      (nhdsWithin 0 (Ici 0)) (nhds (TauCeti.Wkp.value 2 (u₀ j))) := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hint : IntervalIntegrable (fun s ↦ u_t s j) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      ((hsol.memLp_two_dt_Ioo j 1).integrable one_le_two)
  have hcont : ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, u_t s j) (Icc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  have hwithin : ContinuousWithinAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, u_t s j) (Ici 0) 0 := by
    refine (hcont 0 (left_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, by norm_num, fun x ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1.le⟩⟩
  simpa only [intervalIntegral.integral_same, add_zero] using
    (tendsto_const_nhds.add hwithin.tendsto)

/-- On any finite time interval $(0, T_1)$, `u · j` belongs to $L^2((0, T_1); W^{4,2}(\Omega))$. -/
theorem IsRegularKSSolution.memLp_two_h4_Ioo {n : ℕ} {hn : 2 ≤ n} {hn7 : n ≤ 7}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2}
    {u : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4}
    {u_t : ℝ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hsol : IsRegularKSSolution hn hn7 hΩ u₀ u u_t) (j : Fin n) (T₁ : ℝ) :
    MemLp (fun t ↦ u t j) 2 (volume.restrict (Ioo 0 T₁)) :=
  (hsol.memLp_two_h4 j).mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)

/-! ### Counterexample for `(3.2)`: Non-Curl-Free Initial Data -/

private lemma exists_shear_wkp2_partial_ne_zero {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    let i₁ : Fin n := ⟨1, by omega⟩
    ∃ w_base : TauCeti.Wkp volume Ω 2 2,
      TauCeti.Wkp.firstOrder 1 w_base ∈ TauCeti.w1p0Submodule volume Ω 2 ∧
      weakPartialL Ω i₁ (TauCeti.Wkp.firstOrder 1 w_base) ≠ 0 := by
  dsimp only
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  let bump : ContDiffBump x₀ :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let i₁ : Fin n := ⟨1, by omega⟩
  let proj₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i₁
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (proj₁ x - proj₁ x₀) * bump x
  have hg_cd : ContDiff ℝ ∞ g :=
    (proj₁.contDiff.sub contDiff_const).mul bump.contDiff
  have hg_cs : HasCompactSupport g := bump.hasCompactSupport.mul_left
  have htsupp : tsupport g ⊆ (Ω : Set _) := by
    refine (closure_minimal (fun x hx ↦ ?_)
      (Metric.isClosed_closedBall (x := x₀) (ε := r / 2))).trans ?_
    · have hne : bump x ≠ 0 := right_ne_zero_of_mul (Function.mem_support.mp hx)
      have hmem : x ∈ tsupport (bump : EuclideanSpace ℝ (Fin n) → ℝ) := subset_tsupport _ hne
      rw [bump.tsupport_eq] at hmem
      exact hmem
    · intro x hx
      rw [Metric.mem_closedBall] at hx
      exact hr_sub (Metric.mem_ball.mpr (by linarith))
  let ψ : 𝓓(Ω, ℝ) := TestFunction.mk g hg_cd hg_cs htsupp
  let w_base : TauCeti.Wkp volume Ω 2 2 := TauCeti.Wkp.ofTestFunctionₗ 2 ψ
  have hfo : TauCeti.Wkp.firstOrder 1 w_base = TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψ := by
    apply TauCeti.W1p.ext_value
    rw [TauCeti.Wkp.value_firstOrder, TauCeti.Wkp.value_ofTestFunctionₗ,
      TauCeti.W1p.value_ofTestFunctionₗ]
  refine ⟨w_base, hfo ▸ TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ, fun h0 ↦ ?_⟩
  have hae0 : (weakPartialL Ω i₁ (TauCeti.Wkp.firstOrder 1 w_base) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] 0 := by
    rw [h0]; exact Lp.coeFn_zero ℝ 2 _
  let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₁ 1
  have hgrad_ψ : (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψ) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x := by
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 ψ
  have hae_grad : (weakPartialL Ω i₁ (TauCeti.Wkp.firstOrder 1 w_base) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ lineDeriv ℝ g x e₁ := by
    rw [hfo]
    filter_upwards [weakPartialL_apply_ae i₁ (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψ),
      hgrad_ψ] with x hx1 hx2
    have hψg : (ψ : EuclideanSpace ℝ (Fin n) → ℝ) = g := rfl
    rw [hx1, hx2, hψg, (hg_cd.differentiable (by simp) x).lineDeriv_eq_fderiv,
      ← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  have hld_cont : Continuous (fun x ↦ lineDeriv ℝ g x e₁) := by
    have heq : (fun x ↦ lineDeriv ℝ g x e₁) =
        fun x ↦ (fderiv ℝ g x) e₁ :=
      funext fun x ↦ (hg_cd.differentiable (by simp) x).lineDeriv_eq_fderiv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ e₁).continuous.comp
      (hg_cd.continuous_fderiv (by simp))
  have heq_zero : EqOn (fun x ↦ lineDeriv ℝ g x e₁) 0 (Ω : Set _) :=
    Measure.eqOn_open_of_ae_eq (hae_grad.symm.trans hae0) Ω.isOpen hld_cont.continuousOn
      continuous_zero.continuousOn
  have hev : g =ᶠ[𝓝 x₀] fun y : EuclideanSpace ℝ (Fin n) ↦ proj₁ y - proj₁ x₀ := by
    filter_upwards [Metric.ball_mem_nhds x₀ (by positivity : 0 < r / 4)] with y hy
    have hcl : y ∈ Metric.closedBall x₀ bump.rIn :=
      Metric.ball_subset_closedBall hy
    simp [g, bump.one_of_mem_closedBall hcl]
  have hhas : HasFDerivAt g proj₁ x₀ :=
    ((proj₁.hasFDerivAt (x := x₀)).sub_const (proj₁ x₀)).congr_of_eventuallyEq hev
  have hval1 : lineDeriv ℝ g x₀ e₁ = 1 := by
    rw [hhas.differentiableAt.lineDeriv_eq_fderiv, hhas.fderiv]
    change (EuclideanSpace.single i₁ (1 : ℝ) : EuclideanSpace ℝ (Fin n)) i₁ = 1
    simp
  have hval0 : lineDeriv ℝ g x₀ e₁ = 0 := heq_zero hx₀
  linarith

private lemma inner_weakPartialL_testFunction_eq_neg {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (d : Fin n)
    (v : TauCeti.W1p volume Ω 2) (φ : 𝓓(Ω, ℝ)) :
    ⟪weakPartialL Ω d v, TauCeti.testFunctionLp (mu := volume) 2 φ⟫_ℝ =
      -⟪TauCeti.W1p.value v,
        TauCeti.testFunctionLp (mu := volume) 2
          (LineDeriv.lineDerivOp (EuclideanSpace.single d (1 : ℝ)) φ : 𝓓(Ω, ℝ))⟫_ℝ := by
  let e_d : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single d 1
  let dφ : 𝓓(Ω, ℝ) := LineDeriv.lineDerivOp e_d φ
  have hibp := (TauCeti.hasWeakFDerivOn_iff.mp (TauCeti.W1p.hasWeakFDerivOn v)
    e_d).integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hsupp_l : Function.support (fun x ↦ dφ x • TauCeti.W1p.value v x) ⊆
      (Ω : Set _) := by
    intro x hx
    have hne : dφ x ≠ 0 :=
      fun h0 ↦ Function.mem_support.mp hx (by simp [h0])
    exact dφ.tsupport_subset (subset_tsupport _ hne)
  have hsupp_r : Function.support
      (fun x ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • (TauCeti.W1p.gradient v x d)) ⊆
      (Ω : Set _) := by
    intro x hx
    have hne : (φ : EuclideanSpace ℝ (Fin n) → ℝ) x ≠ 0 :=
      fun h0 ↦ Function.mem_support.mp hx (by simp [h0])
    exact φ.tsupport_subset (subset_tsupport _ hne)
  have hl : ⟪TauCeti.W1p.value v,
      TauCeti.testFunctionLp (mu := volume) 2 dφ⟫_ℝ =
      ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x e_d • TauCeti.W1p.value v x := by
    have heq_f : (fun x ↦ dφ x • TauCeti.W1p.value v x) =
        fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x e_d • TauCeti.W1p.value v x :=
      funext fun x ↦ congrArg (· • TauCeti.W1p.value v x) (TestFunction.lineDerivOp_apply φ e_d x)
    rw [L2.inner_def, ← heq_f, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ by_contra fun hne ↦ hx (hsupp_l hne))]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2 dφ] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]
  have hr : ⟪weakPartialL Ω d v, TauCeti.testFunctionLp (mu := volume) 2 φ⟫_ℝ =
      ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x •
        (TauCeti.W1p.gradient v x d : ℝ) := by
    rw [L2.inner_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ by_contra fun hne ↦ hx (hsupp_r hne))]
    refine integral_congr_ae ?_
    filter_upwards [weakPartialL_apply_ae d v,
      TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]
  rw [hl]
  change _ = _
  rw [hr]
  have hrew : (fun x ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • (TauCeti.W1p.gradient v x d)) =
      fun x ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x •
        ((innerSL ℝ (TauCeti.W1p.gradient v x)) e_d) := by
    ext x
    congr 1
    change TauCeti.W1p.gradient v x d = ⟪TauCeti.W1p.gradient v x, e_d⟫_ℝ
    dsimp only [e_d]
    rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  rw [hrew, hibp, neg_neg]

private lemma exists_admissible_nonCurlFree_initialData {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ u₀ : Fin n → TauCeti.Wkp volume Ω 2 2,
      (∀ j : Fin n, TauCeti.Wkp.firstOrder 1 (u₀ j) ∈ TauCeti.w1p0Submodule volume Ω 2) ∧
      (∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2 < ε) ∧
      ¬ IsCurlFree Ω (fun j ↦ TauCeti.Wkp.firstOrder 1 (u₀ j)) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  obtain ⟨w_base, hw_bc, hpart_ne⟩ := exists_shear_wkp2_partial_ne_zero hn hΩ_ne
  let M : ℝ := ‖TauCeti.Wkp.weakLaplacianL w_base‖ ^ 2 + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := Real.sqrt (ε / (2 * M))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  let u₀ : Fin n → TauCeti.Wkp volume Ω 2 2 := fun j ↦ if j = i₀ then δ • w_base else 0
  let hfoL := TauCeti.Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) 1
  have hu₀_bc : ∀ j : Fin n,
      TauCeti.Wkp.firstOrder 1 (u₀ j) ∈ TauCeti.w1p0Submodule volume Ω 2 := fun j ↦ by
    dsimp only [u₀]
    split_ifs
    · rw [← TauCeti.Wkp.firstOrderL_apply, hfoL.map_smul, TauCeti.Wkp.firstOrderL_apply]
      exact Submodule.smul_mem _ δ hw_bc
    · rw [← TauCeti.Wkp.firstOrderL_apply, hfoL.map_zero]
      exact Submodule.zero_mem _
  have hu₀_small : ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2 < ε := by
    have hsum : ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2 =
        δ ^ 2 * ‖TauCeti.Wkp.weakLaplacianL w_base‖ ^ 2 := by
      rw [Finset.sum_eq_single i₀]
      · simp [u₀, norm_smul, Real.norm_of_nonneg hδ_pos.le, mul_pow]
      · intro j _ hj
        simp [u₀, hj]
      · intro hi₀
        exact absurd (Finset.mem_univ i₀) hi₀
    rw [hsum, Real.sq_sqrt (by positivity : 0 ≤ ε / (2 * M))]
    have hle : ‖TauCeti.Wkp.weakLaplacianL w_base‖ ^ 2 ≤ M := by
      dsimp only [M]; linarith
    calc ε / (2 * M) * ‖TauCeti.Wkp.weakLaplacianL w_base‖ ^ 2
        ≤ ε / (2 * M) * M := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ε / 2 := by field_simp [hM_pos.ne']
      _ < ε := by linarith
  have hdef_u₀ : curlDefectL Ω i₀ i₁ (fun j ↦ TauCeti.Wkp.firstOrder 1 (u₀ j)) ≠ 0 := by
    rw [curlDefectL_apply]
    have hu₀_i₀ : u₀ i₀ = δ • w_base := by simp [u₀]
    have hu₀_i₁ : u₀ i₁ = 0 := by simp [u₀, hi₀₁.symm]
    have h1 : weakPartialL Ω i₁ (TauCeti.Wkp.firstOrder 1 (u₀ i₀)) =
        δ • weakPartialL Ω i₁ (TauCeti.Wkp.firstOrder 1 w_base) := by
      rw [hu₀_i₀, ← TauCeti.Wkp.firstOrderL_apply, ← TauCeti.Wkp.firstOrderL_apply]
      exact ((weakPartialL Ω i₁).comp hfoL).map_smul δ w_base
    have h2 : weakPartialL Ω i₀ (TauCeti.Wkp.firstOrder 1 (u₀ i₁)) = 0 := by
      rw [hu₀_i₁, ← TauCeti.Wkp.firstOrderL_apply]
      exact ((weakPartialL Ω i₀).comp hfoL).map_zero
    have hsub0 : δ • weakPartialL Ω i₁ (TauCeti.Wkp.firstOrder 1 w_base) - 0 =
        δ • weakPartialL Ω i₁ (TauCeti.Wkp.firstOrder 1 w_base) :=
      sub_zero _
    rw [h1, h2, hsub0]
    exact smul_ne_zero hδ_pos.ne' hpart_ne
  exact ⟨u₀, hu₀_bc, hu₀_small, fun hcf ↦
    hdef_u₀ ((isCurlFree_iff_curlDefectL_eq_zero.mp hcf) i₀ i₁)⟩

/-- **Counterexample to `(3.2)` for admissible small initial data in Theorem 3.1**:
on every smooth bounded nonempty open set $\Omega \subset \mathbb{R}^n$ ($2 \le n \le 7$) and
for any $\varepsilon > 0$, there exists smooth compactly supported initial data
$u_0 \in (W^{2,2}(\Omega))^n$ satisfying $u_{0, j} \in H^1_0(\Omega)$,
$\sum_{j=1}^n \|\Delta_w u_{0, j}\|_{L^2(\Omega)}^2 < \varepsilon$, and
$\neg \mathrm{IsCurlFree}\,\Omega\,(\mathrm{firstOrder}_1 \circ u_0)$. Moreover, **every** global
regular solution $(u, u_t)$ of `(3.1)`, `(3.3)`, `(3.4)` starting from $u_0$ violates `(3.2)`
almost everywhere on an explicit interval $(0, r)$ ($r > 0$), even though $u_0$ satisfies every
stated hypothesis of Theorem 3.1 (`u_{j0} ∈ H²(D_n) ∩ H¹₀(D_n)` with arbitrarily small `(3.10)`
norm). -/
theorem nonCurlFree_initialData_counterexample {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ u₀ : Fin n → TauCeti.Wkp volume Ω 2 2,
      (∀ j : Fin n, TauCeti.Wkp.firstOrder 1 (u₀ j) ∈ TauCeti.w1p0Submodule volume Ω 2) ∧
      (∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2 < ε) ∧
      ¬ IsCurlFree Ω (fun j ↦ TauCeti.Wkp.firstOrder 1 (u₀ j)) ∧
      ∀ (u : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4)
        (u_t : ℝ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))),
        IsRegularKSSolution hn hn7 hΩ u₀ u u_t →
        ∃ r : ℝ, 0 < r ∧
          ∀ᵐ t ∂volume.restrict (Ioo 0 r),
            ¬ IsCurlFree Ω (fun j ↦ TauCeti.Wkp.firstOrder 3 (u t j)) := by
  obtain ⟨u₀, hu₀_bc, hu₀_small, hnot_cf⟩ :=
    exists_admissible_nonCurlFree_initialData hn hΩ_ne hε
  have hex_def : ∃ i₀ i₁ : Fin n,
      curlDefectL Ω i₀ i₁ (fun j ↦ TauCeti.Wkp.firstOrder 1 (u₀ j)) ≠ 0 := by
    by_contra! hzero
    exact hnot_cf (isCurlFree_iff_curlDefectL_eq_zero.mpr hzero)
  obtain ⟨i₀, i₁, hdef_u₀⟩ := hex_def
  let def₀ := curlDefectL Ω i₀ i₁ (fun j ↦ TauCeti.Wkp.firstOrder 1 (u₀ j))
  have hex_w₀ : ∃ w₀ : TauCeti.W1p volume Ω 2,
      w₀ ∈ TauCeti.w1p0Submodule volume Ω 2 ∧ ⟪def₀, TauCeti.W1p.value w₀⟫_ℝ ≠ 0 := by
    by_contra! hzero
    have hclosed : IsClosed
        {y : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) |
          ⟪def₀, y⟫_ℝ = 0} :=
      isClosed_eq (innerSL ℝ def₀).continuous continuous_const
    have hsub :
        closure (Set.range (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2))) ⊆
          {y | ⟪def₀, y⟫_ℝ = 0} := by
      refine closure_minimal ?_ hclosed
      rintro _ ⟨w, rfl⟩
      rw [Set.mem_ofPred_eq, TauCeti.W1p0.valueL_apply]
      exact hzero w.1 w.2
    rw [(TauCeti.W1p0.denseRange_valueL_two (mu := volume) (Omega := Ω)).closure_eq] at hsub
    exact hdef_u₀ (inner_self_eq_zero.mp (hsub (Set.mem_univ def₀)))
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := hex_w₀
  have hex_φ : ∃ φ : 𝓓(Ω, ℝ),
      ⟪def₀, TauCeti.testFunctionLp (mu := volume) 2 φ⟫_ℝ ≠ 0 := by
    by_contra! hzero
    have hclosed : IsClosed
        {w : TauCeti.W1p volume Ω 2 |
          ⟪def₀, TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2) w⟫_ℝ = 0} :=
      isClosed_eq ((innerSL ℝ def₀).comp
        (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2))).continuous continuous_const
    have hsub : (TauCeti.w1p0Submodule volume Ω 2 : Set (TauCeti.W1p volume Ω 2)) ⊆
        {w | ⟪def₀, TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2) w⟫_ℝ = 0} := by
      refine TauCeti.w1p0Submodule_subset_of_isClosed hclosed fun φ ↦ ?_
      rw [Set.mem_ofPred_eq, TauCeti.W1p.valueL_apply, TauCeti.W1p.value_ofTestFunctionₗ]
      exact hzero φ
    exact hw₀_ne (by
      simpa only [Set.mem_ofPred_eq, TauCeti.W1p.valueL_apply] using hsub hw₀_mem)
  obtain ⟨φ, hφ_ne⟩ := hex_φ
  let φ₁ : 𝓓(Ω, ℝ) := LineDeriv.lineDerivOp (EuclideanSpace.single i₁ (1 : ℝ)) φ
  let φ₀ : 𝓓(Ω, ℝ) := LineDeriv.lineDerivOp (EuclideanSpace.single i₀ (1 : ℝ)) φ
  let Ψ₁ := innerSL ℝ (TauCeti.testFunctionLp (mu := volume) 2 φ₁)
  let Ψ₀ := innerSL ℝ (TauCeti.testFunctionLp (mu := volume) 2 φ₀)
  have hpair_eq : ∀ v : Fin n → TauCeti.W1p volume Ω 2,
      ⟪curlDefectL Ω i₀ i₁ v, TauCeti.testFunctionLp (mu := volume) 2 φ⟫_ℝ =
        Ψ₀ (TauCeti.W1p.value (v i₁)) - Ψ₁ (TauCeti.W1p.value (v i₀)) := fun v ↦ by
    rw [curlDefectL_apply, inner_sub_left,
      inner_weakPartialL_testFunction_eq_neg i₁ (v i₀) φ,
      inner_weakPartialL_testFunction_eq_neg i₀ (v i₁) φ]
    change _ = ⟪TauCeti.testFunctionLp (mu := volume) 2 φ₀, TauCeti.W1p.value (v i₁)⟫_ℝ -
      ⟪TauCeti.testFunctionLp (mu := volume) 2 φ₁, TauCeti.W1p.value (v i₀)⟫_ℝ
    rw [real_inner_comm _ (TauCeti.W1p.value (v i₁)),
      real_inner_comm _ (TauCeti.W1p.value (v i₀))]
    ring
  refine ⟨u₀, hu₀_bc, hu₀_small, hnot_cf, fun u u_t hsol ↦ ?_⟩
  let P : ℝ → ℝ := fun t ↦
    Ψ₀ (TauCeti.Wkp.value 2 (u₀ i₁) + ∫ s in (0 : ℝ)..t, u_t s i₁) -
      Ψ₁ (TauCeti.Wkp.value 2 (u₀ i₀) + ∫ s in (0 : ℝ)..t, u_t s i₀)
  have hP0 : P 0 ≠ 0 := by
    have h0_val : P 0 =
        Ψ₀ (TauCeti.Wkp.value 2 (u₀ i₁)) - Ψ₁ (TauCeti.Wkp.value 2 (u₀ i₀)) := by
      dsimp only [P]
      rw [intervalIntegral.integral_same, add_zero, intervalIntegral.integral_same, add_zero]
    rw [h0_val]
    have hp := hpair_eq (fun j ↦ TauCeti.Wkp.firstOrder 1 (u₀ j))
    rw [TauCeti.Wkp.value_firstOrder, TauCeti.Wkp.value_firstOrder] at hp
    have hφ_ne' :
        ⟪curlDefectL Ω i₀ i₁ (fun j ↦ TauCeti.Wkp.firstOrder 1 (u₀ j)),
          TauCeti.testFunctionLp (mu := volume) 2 φ⟫_ℝ ≠ 0 := hφ_ne
    rw [← hp]
    exact hφ_ne'
  have hP_tend : Tendsto P (nhdsWithin 0 (Ici 0)) (nhds (P 0)) := by
    have h0_val : P 0 =
        Ψ₀ (TauCeti.Wkp.value 2 (u₀ i₁)) - Ψ₁ (TauCeti.Wkp.value 2 (u₀ i₀)) := by
      dsimp only [P]
      rw [intervalIntegral.integral_same, add_zero, intervalIntegral.integral_same, add_zero]
    rw [h0_val]
    change Tendsto
        (fun t ↦ Ψ₀ (TauCeti.Wkp.value 2 (u₀ i₁) + ∫ s in (0 : ℝ)..t, u_t s i₁) -
          Ψ₁ (TauCeti.Wkp.value 2 (u₀ i₀) + ∫ s in (0 : ℝ)..t, u_t s i₀))
        (nhdsWithin 0 (Ici 0))
        (nhds (Ψ₀ (TauCeti.Wkp.value 2 (u₀ i₁)) - Ψ₁ (TauCeti.Wkp.value 2 (u₀ i₀))))
    exact (Ψ₀.continuous.tendsto _ |>.comp (hsol.tendsto_primitive_zero i₁)).sub
      (Ψ₁.continuous.tendsto _ |>.comp (hsol.tendsto_primitive_zero i₀))
  have hpos_mem : {t : ℝ | 0 < |P t|} ∈ 𝓝[Ici (0 : ℝ)] 0 :=
    (continuous_abs.continuousAt.tendsto.comp hP_tend) (Ioi_mem_nhds (abs_pos.mpr hP0))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp hpos_mem
  refine ⟨r, hr_pos, ?_⟩
  have hsub_oo : ∀ t ∈ Ioo (0 : ℝ) r, P t ≠ 0 := fun t ht ↦ by
    have hgt : 0 < |P t| := hr_sub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2, ht.1.le⟩
    exact abs_pos.mp hgt
  have hftc_i₀ :=
    ae_restrict_of_ae_restrict_of_subset (s := Ioo (0 : ℝ) r) Ioo_subset_Ioi_self
      (hsol.bochner_ftc i₀)
  have hftc_i₁ :=
    ae_restrict_of_ae_restrict_of_subset (s := Ioo (0 : ℝ) r) Ioo_subset_Ioi_self
      (hsol.bochner_ftc i₁)
  filter_upwards [hftc_i₀, hftc_i₁, ae_restrict_mem measurableSet_Ioo] with t ht₀ ht₁ ht_mem hcf
  have hz_def : curlDefectL Ω i₀ i₁ (fun j ↦ TauCeti.Wkp.firstOrder 3 (u t j)) = 0 :=
    (isCurlFree_iff_curlDefectL_eq_zero.mp hcf) i₀ i₁
  have hz_pair := congrArg (fun z ↦ ⟪z, TauCeti.testFunctionLp (mu := volume) 2 φ⟫_ℝ) hz_def
  rw [inner_zero_left, hpair_eq] at hz_pair
  rw [TauCeti.Wkp.value_firstOrder, TauCeti.Wkp.value_firstOrder, ht₀, ht₁] at hz_pair
  exact hsub_oo t ht_mem hz_pair

end Papers.arxiv_2203_14739

end

