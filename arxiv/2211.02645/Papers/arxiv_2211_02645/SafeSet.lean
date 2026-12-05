module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Baiwei Guo, Yuning Jiang, Maryam Kamgarpour, and Giancarlo Ferrari-Trecate, "Safe Zeroth-Order
Convex Optimization Using Quadratic Local Approximations", arXiv:2211.02645,
https://arxiv.org/abs/2211.02645. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.FirstOrder.FiniteDifferenceGrad
public import Papers.arxiv_2211_02645.Basic

/-!
# Quadratic Local Safe Sets and Conservativeness Analysis (`arXiv:2211.02645`)

Coordinate forward finite-difference gradient estimation error, Lipschitz step-size radii,
quadratic local safe sets around strictly feasible iterates, closed-ball completion-of-the-square
geometry, strict-feasibility preservation under strict smoothness upper bounds, comparison against
isotropic Lipschitz ball safe sets, and the one-dimensional benchmark from Baiwei Guo, Yuning
Jiang, Maryam Kamgarpour, and Giancarlo Ferrari-Trecate, *Safe Zeroth-Order Convex Optimization
Using Quadratic Local Approximations* (`main.tex`, Section III and
Appendix C).

## Main declarations

* `Papers.arxiv_2211_02645.szoGradError`,
  `Papers.arxiv_2211_02645.szoGradError_eq_sum_single_sub_gradient`,
  `Papers.arxiv_2211_02645.norm_szoGradError_le`,
  `Papers.arxiv_2211_02645.tendsto_szoGradError_zero`:
  forward finite-difference gradient estimation error
  $\Delta^\nu_i(x) := \nabla^\nu f_i(x) - \nabla f_i(x)$, canonical basis expansion, Euclidean
  error bound $\|\Delta^\nu_i(x)\| \le \frac{\sqrt{d} M_i}{2} \nu$, and uniform vanishing as
  $\nu \to 0^+$.
* `Papers.arxiv_2211_02645.szoLipRadius`, `Papers.arxiv_2211_02645.szoBaseStep`,
  `Papers.arxiv_2211_02645.closedBall_szoLipRadius_subset_szoFeasibleSet`:
  isotropic Lipschitz safe radius $l^* = \min_i (-f_i(x) / L_{\max})$ and base finite-difference
  step $\nu^* = 2 l^* / \sqrt{d}$.
* `Papers.arxiv_2211_02645.szoQuadApprox`, `Papers.arxiv_2211_02645.szoSafeSetConstraint`,
  `Papers.arxiv_2211_02645.szoSafeSetWithStep`,
  `Papers.arxiv_2211_02645.szoBaseSafeSetConstraint`,
  `Papers.arxiv_2211_02645.szoBaseSafeSet`:
  step-parameterized and base-step quadratic constraint models and local safe sets
  $\mathcal{S}_i(x_k)$, $\mathcal{S}(x_k)$, $\mathcal{S}^\circ_i(x_0)$, and
  $\mathcal{S}^\circ(x_0)$.
* `Papers.arxiv_2211_02645.szoSafeSetWithStep_subset_szoFeasibleSet`,
  `Papers.arxiv_2211_02645.szoBaseSafeSet_subset_szoFeasibleSet`:
  containment of quadratic local safe sets inside $\Omega$ for all $0 < \nu \le \nu^*$ and
  unconditionally at $\nu = \nu^*$.
* `Papers.arxiv_2211_02645.szoSafeBallCenter`, `Papers.arxiv_2211_02645.szoSafeBallRadiusSq`,
  `Papers.arxiv_2211_02645.szoSafeBallRadius`,
  `Papers.arxiv_2211_02645.szoSafeSetConstraint_eq_closedBall`,
  `Papers.arxiv_2211_02645.convex_szoSafeSetWithStep`,
  `Papers.arxiv_2211_02645.isCompact_szoSafeSetWithStep`:
  closedness, convexity, completion-of-the-square Euclidean ball representation, boundedness,
  compactness, and moving-center/radius consistency of quadratic local safe sets.
* `Papers.arxiv_2211_02645.isStrictlyFeasible_of_mem_szoSafeSetWithStep`,
  `Papers.arxiv_2211_02645.isStrictlyFeasible_of_mem_szoBaseSafeSet`:
  preservation of strict feasibility across all points of $\mathcal{S}(x_k)$ whenever
  $M_i > M_{i,\mathrm{inf}}$.
* `Papers.arxiv_2211_02645.szoLipApprox`, `Papers.arxiv_2211_02645.szoLipSafeSet`,
  `Papers.arxiv_2211_02645.szoQuadApprox_lt_szoLipApprox`,
  `Papers.arxiv_2211_02645.exists_pos_szoQuadApprox_lt_szoLipApprox`,
  `Papers.arxiv_2211_02645.szoLipSafeSet_ssubset_szoSafeSetWithStep`,
  `Papers.arxiv_2211_02645.szoLipSafeSet_ssubset_szoBaseSafeSet_of_gradient_lt`,
  `Papers.arxiv_2211_02645.not_szoLipSafeSet_subset_szoBaseSafeSet_tight_lip`:
  comparison between the Lipschitz ball safe set $\mathcal{C}(x_0)$ and quadratic safe set
  $\mathcal{S}^\circ(x_0)$ near the boundary under strict Lipschitz slack, together with a 1D
  sharpness witness when $\|\nabla f_1(x_0)\| = L_{\max}$.
* `Papers.arxiv_2211_02645.szoExample1Obj`, `Papers.arxiv_2211_02645.szoExample1Constraint`,
  `Papers.arxiv_2211_02645.szoExample1Init`,
  `Papers.arxiv_2211_02645.mem_szoFeasibleSet_szoExample1Constraint_iff`,
  `Papers.arxiv_2211_02645.mem_szoLipSafeSet_szoExample1_iff`,
  `Papers.arxiv_2211_02645.szoLipSafeSet_ssubset_szoBaseSafeSet_szoExample1`:
  exact rational analysis of the one-dimensional boundary-conservativeness benchmark.

## Source correspondence

From `main.tex`:

* , ,
   (lines 173–187):
  `Papers.arxiv_2211_02645.szoGradError`,
  `Papers.arxiv_2211_02645.szoGradError_eq_sum_single_sub_gradient`,
  `Papers.arxiv_2211_02645.norm_szoGradError_le`,
  `Papers.arxiv_2211_02645.tendsto_szoGradError_zero`.
* , ,
  (lines 194–230): `Papers.arxiv_2211_02645.szoLipRadius`,
  `Papers.arxiv_2211_02645.szoBaseStep`,
  `Papers.arxiv_2211_02645.closedBall_szoLipRadius_subset_szoFeasibleSet`,
  `Papers.arxiv_2211_02645.szoBaseSafeSetConstraint`, `Papers.arxiv_2211_02645.szoBaseSafeSet`,
  `Papers.arxiv_2211_02645.szoBaseSafeSet_subset_szoFeasibleSet`,
  `Papers.arxiv_2211_02645.self_mem_szoBaseSafeSet`,
  `Papers.arxiv_2211_02645.convex_szoBaseSafeSet`.
*  (lines 232–238):
  `Papers.arxiv_2211_02645.szoLipApprox`, `Papers.arxiv_2211_02645.szoLipSafeSet`,
  `Papers.arxiv_2211_02645.szoLipSafeSet_eq_setOf_szoLipApprox_nonpos`,
  `Papers.arxiv_2211_02645.szoLipSafeSet_eq_closedBall_szoLipRadius`,
  `Papers.arxiv_2211_02645.szoQuadApprox_lt_szoLipApprox`,
  `Papers.arxiv_2211_02645.exists_pos_szoQuadApprox_lt_szoLipApprox`,
  `Papers.arxiv_2211_02645.szoLipSafeSet_subset_szoSafeSetWithStep`,
  `Papers.arxiv_2211_02645.szoLipSafeSet_ssubset_szoSafeSetWithStep`,
  `Papers.arxiv_2211_02645.szoLipSafeSet_ssubset_szoBaseSafeSet_of_gradient_lt`,
  `Papers.arxiv_2211_02645.not_szoLipSafeSet_subset_szoBaseSafeSet_tight_lip`.
*  (lines 239–242):
  `Papers.arxiv_2211_02645.szoExample1Obj`, `Papers.arxiv_2211_02645.szoExample1Constraint`,
  `Papers.arxiv_2211_02645.szoExample1Init`, `Papers.arxiv_2211_02645.szoExample1Lip`,
  `Papers.arxiv_2211_02645.szoExample1Smooth`,
  `Papers.arxiv_2211_02645.mem_szoFeasibleSet_szoExample1Constraint_iff`,
  `Papers.arxiv_2211_02645.mem_szoLipSafeSet_szoExample1_iff`,
  `Papers.arxiv_2211_02645.Icc_subset_szoBaseSafeSet_szoExample1`,
  `Papers.arxiv_2211_02645.szoLipSafeSet_ssubset_szoBaseSafeSet_szoExample1`.
* , ,  (lines 270–288):
  `Papers.arxiv_2211_02645.szoQuadApprox`, `Papers.arxiv_2211_02645.szoSafeSetConstraint`,
  `Papers.arxiv_2211_02645.szoSafeSetWithStep`,
  `Papers.arxiv_2211_02645.szoSafeSetWithStep_subset_szoFeasibleSet`,
  `Papers.arxiv_2211_02645.isStrictlyFeasible_of_mem_szoSafeSetWithStep`,
  `Papers.arxiv_2211_02645.szoSafeSetWithStep_antitone_smooth`,
  `Papers.arxiv_2211_02645.not_isStrictlyFeasible_of_zero_smooth_witness`,
  `Papers.arxiv_2211_02645.not_szoBaseSafeSet_subset_szoFeasibleSet_of_underestimated_constants`.
* Appendix C closed-ball identity and limiting ball convergence (lines 519–530):
  `Papers.arxiv_2211_02645.szoSafeBallCenter`, `Papers.arxiv_2211_02645.szoSafeBallRadiusSq`,
  `Papers.arxiv_2211_02645.szoSafeBallRadius`,
  `Papers.arxiv_2211_02645.szoSafeSetConstraint_eq_closedBall`,
  `Papers.arxiv_2211_02645.tendsto_szoSafeBallCenter`,
  `Papers.arxiv_2211_02645.tendsto_szoSafeBallRadius`.

## Formalization Notes

* **Equation (5) / Theorem 1 notation (, line 204)**:
  writes $\mathcal{S}^\circ(x_0) \subset \Omega$ for weak set inclusion, matching
  $\mathcal{S}^\circ(x_0) \subseteq \Omega$ concluded on line 227.
* **Remark 3 slack condition (, lines 236–238)**:
  strict dominance $F^M_i(x) < F^L_i(x)$ holds for small nonzero displacements $0 < \|x - x_0\|$
  provided $\|\nabla^{\nu^*} f_i(x_0)\| < L_{\max}$ (guaranteed near the boundary when
  $L_i > L_{i,\mathrm{inf}}$ as in Remark 3). At the tight threshold
  $\|\nabla f_1(x_0)\| = L_{\max}$ with $M_1 > 0$, $\mathcal{C}(x_0) \not\subseteq
  \mathcal{S}^\circ(x_0)$ for every strictly feasible $x_0$
  (`Papers.arxiv_2211_02645.not_szoLipSafeSet_subset_szoBaseSafeSet_tight_lip`).
* **Example 1 numerical values (, lines 239–242)**:
  states $m = 2$ and feasible set $[-1, 1.5]$ while specifying only $f_1(x) = x^2 - x - 0.75$,
  whose $0$-sublevel set is $[-0.5, 1.5]$; writes $\mathcal{T}(x_0) = [1.4836, 1.4964]$ for
  $\mathcal{C}(x_0) = [893/602, 11262/7525] \approx [1.4834, 1.4966]$; and reports
  $\mathcal{S}^\circ(x_0) = [1.1502, 1.4998]$ (4-decimal rounding of exact-gradient roots
  $[1.150238\dots, 1.499761\dots]$ rather than forward-difference roots
  $[1.148095\dots, 1.499700\dots]$ of Equation (5), so $1.4998 \notin \mathcal{S}^\circ(x_0)$).
  The strict inclusion $\mathcal{C}(x_0) \subsetneq \mathcal{S}^\circ(x_0)$ holds with a wide
  margin (`Papers.arxiv_2211_02645.szoLipSafeSet_ssubset_szoBaseSafeSet_szoExample1`).
* **Equation (8) center typo (, lines 279–280)**:
  the right-hand side of $\mathcal{S}_i(x_k)$ writes $x_0$ in place of $x_k$ (cf. Appendix B
  line 458 and Appendix C line 519).
* **Appendix C closed-ball denominators (lines 519–521)**:
  completing the square on $f_i(x) + \langle \nabla^\nu f_i(x), y - x \rangle + 2 M_i \|y - x\|^2
  \le 0$ yields center $x - \nabla^\nu f_i(x) / (4 M_i)$ and squared radius
  $-f_i(x) / (2 M_i) + \|\nabla^\nu f_i(x)\|^2 / (16 M_i^2)$ rather than denominators
  $2 M_i$, $M_i$, and $4 M_i^2$.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2211_02645

open Optimization

/-! ### 1. Coordinate finite-difference gradient estimation error -/

section GradError

variable {d m : ℕ}

private lemma gradient_const_eq_zero (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 := by
  have hd : HasGradientAt (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) 0 x := by
    change HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) (innerSL ℝ 0) x
    simpa using hasFDerivAt_const c x
  exact hd.gradient

/-- Coordinate forward finite-difference gradient estimation error
$\Delta^\nu(x) := \nabla^\nu g(x) - \nabla g(x)$ on $\mathbb{R}^d$. -/
def szoGradError (ν : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  forwardFDGrad ν g x - gradient g x

theorem szoGradError_def (ν : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    szoGradError ν g x = forwardFDGrad ν g x - gradient g x := rfl

@[simp, grind =] theorem szoGradError_apply (ν : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    szoGradError ν g x j = forwardFDQuot ν g x j - gradient g x j := by
  rw [szoGradError_def, PiLp.sub_apply, forwardFDGrad_apply]

@[simp, grind =] theorem szoGradError_zero_step (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : szoGradError 0 g x = -gradient g x := by
  rw [szoGradError_def, forwardFDGrad_zero_step, zero_sub]

@[simp] theorem szoGradError_const (ν c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    szoGradError ν (fun _ ↦ c) x = 0 := by
  rw [szoGradError_def, forwardFDGrad_const, gradient_const_eq_zero, sub_self]

/-- Additive decomposition $\nabla^\nu g(x) = \nabla g(x) + \Delta^\nu(x)$. -/
theorem forwardFDGrad_eq_gradient_add_szoGradError (ν : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    forwardFDGrad ν g x = gradient g x + szoGradError ν g x := by
  rw [szoGradError_def, add_sub_cancel]

/-- Canonical basis representation of $\Delta^\nu(x)$ matching
$\sum_{j=1}^d \frac{g(x + \nu e_j) - g(x)}{\nu} e_j - \nabla g(x)$. -/
theorem szoGradError_eq_sum_single_sub_gradient (ν : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    szoGradError ν g x =
      (∑ j : Fin d, ((g (x + ν • EuclideanSpace.single j 1) - g x) / ν) •
        EuclideanSpace.single j 1) - gradient g x := by
  rw [szoGradError_def, forwardFDGrad_eq_sum_single]

/-- Vanishing of `szoGradError` on affine functions $y \mapsto \langle a, y \rangle + c$ for
$\nu \ne 0$. -/
theorem szoGradError_inner_add_const {ν : ℝ} (hν : ν ≠ 0) (a : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : szoGradError ν (fun y ↦ ⟪a, y⟫ + c) x = 0 := by
  have hd : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪a, y⟫ + c) a x := by
    change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪a, y⟫ + c) (innerSL ℝ a) x
    simpa using ((innerSL ℝ a).hasFDerivAt (x := x)).add_const c
  rw [szoGradError_def, forwardFDGrad_inner_add_const hν, hd.gradient, sub_self]

/-- Euclidean $\ell_2$ forward finite-difference gradient error bound for any differentiable
$g : \mathbb{R}^d \to \mathbb{R}$ with $M_i$-Lipschitz gradient and $\nu > 0$. -/
theorem norm_szoGradError_le_of_differentiable {M_i ν : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_diff : Differentiable ℝ g)
    (hg_lip : ∀ x₁ x₂, ‖gradient g x₁ - gradient g x₂‖ ≤ M_i * ‖x₁ - x₂‖)
    (hν : 0 < ν) (x : EuclideanSpace ℝ (Fin d)) :
    ‖szoGradError ν g x‖ ≤ √(d : ℝ) * M_i / 2 * ν := by
  rw [szoGradError_def]
  simpa [Fintype.card_fin] using norm_forwardFDGrad_sub_gradient_le hg_diff hg_lip x hν

section SmoothGradError

variable {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {L₀ : ℝ} {L : Fin m → ℝ} {M₀ : ℝ} {M : Fin m → ℝ}

/-- **Constraint gradient estimation error bound:** under `HasSmoothnessBounds` and $\nu > 0$,
$\|\Delta^\nu_i(x)\| \le \frac{\sqrt{d} M_i}{2} \nu$ for all $d \in \mathbb{N}$ (including
$d = 0$). -/
theorem norm_szoGradError_le {ν : ℝ} (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hν : 0 < ν)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin d)) :
    ‖szoGradError ν (f i) x‖ ≤ √(d : ℝ) * M i / 2 * ν :=
  norm_szoGradError_le_of_differentiable (h.differentiable_constraint i)
    (h.norm_gradient_constraint_sub_le i) hν x

/-- Objective gradient estimation error bound $\|\Delta^\nu_{f_0}(x)\| \le \frac{\sqrt{d} M_0}{2}
\nu$ under `HasSmoothnessBounds` and $\nu > 0$. -/
theorem norm_szoGradError_obj_le {ν : ℝ} (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hν : 0 < ν)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖szoGradError ν f₀ x‖ ≤ √(d : ℝ) * M₀ / 2 * ν :=
  norm_szoGradError_le_of_differentiable h.differentiable_obj h.norm_gradient_obj_sub_le hν x

/-- Uniform vanishing $\Delta^{\nu_k}_i(u_k) \to 0$ along any point sequence $u_k \in \mathbb{R}^d$
whenever $\nu_k \to 0$ with $\nu_k > 0$ eventually. -/
theorem tendsto_szoGradError_zero {α : Type*} {l : Filter α}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (i : Fin m)
    (u : α → EuclideanSpace ℝ (Fin d)) {ν : α → ℝ}
    (hν : Tendsto ν l (𝓝 0)) (hν_pos : ∀ᶠ k in l, 0 < ν k) :
    Tendsto (fun k ↦ szoGradError (ν k) (f i) (u k)) l (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hmaj : Tendsto (fun k ↦ √(d : ℝ) * M i / 2 * ν k) l (𝓝 0) := by
    simpa using hν.const_mul (√(d : ℝ) * M i / 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
  filter_upwards [hν_pos] with k hk
  exact norm_szoGradError_le h hk i (u k)

/-- Joint moving-point consistency $\nabla^{\nu_k} f_i(u_k) \to \nabla f_i(x)$ as $u_k \to x$ and
$\nu_k \to 0^+$. -/
theorem tendsto_forwardFDGrad_constraint {α : Type*} {l : Filter α}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (i : Fin m)
    {u : α → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)} {ν : α → ℝ}
    (hu : Tendsto u l (𝓝 x)) (hν : Tendsto ν l (𝓝 0)) (hν_pos : ∀ᶠ k in l, 0 < ν k) :
    Tendsto (fun k ↦ forwardFDGrad (ν k) (f i) (u k)) l (𝓝 (gradient (f i) x)) :=
  tendsto_forwardFDGrad_gradient (h.differentiable_constraint i)
    (h.norm_gradient_constraint_sub_le i) hu hν hν_pos

/-- Uniform norm upper bound $\|\nabla^\nu f_i(x)\| \le L_{\max} + \frac{\sqrt{d} M_i}{2} \nu$ in
positive dimension with $m \ge 1$ under `HasSmoothnessBounds` and $\nu > 0$. -/
theorem norm_forwardFDGrad_constraint_le [NeZero d] [NeZero m] {ν : ℝ}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hν : 0 < ν) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖forwardFDGrad ν (f i) x‖ ≤ maxLipConst L + √(d : ℝ) * M i / 2 * ν := by
  rw [forwardFDGrad_eq_gradient_add_szoGradError]
  exact (norm_add_le _ _).trans
    (add_le_add (h.norm_gradient_constraint_le_maxLipConst i x) (norm_szoGradError_le h hν i x))

end SmoothGradError

end GradError

/-! ### 2. Step-size radii, quadratic local approximations, and closed-ball geometry -/

section RadiiAndSafeSets

variable {d m : ℕ}

/-- Isotropic Lipschitz safe radius $l^*(x) := \min_{i=1,\dots,m} (-f_i(x) / L_{\max})$ around $x$
for a nonempty family of $m$ constraints. -/
def szoLipRadius [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L_max : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ -f i x / L_max

theorem szoLipRadius_def [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L_max : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    szoLipRadius f L_max x = Finset.univ.inf' Finset.univ_nonempty fun i ↦ -f i x / L_max := rfl

/-- Each ratio $-f_i(x) / L_{\max}$ bounds `szoLipRadius f L_max x` from above. -/
theorem szoLipRadius_le_neg_div [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L_max : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    szoLipRadius f L_max x ≤ -f i x / L_max :=
  Finset.inf'_le _ (Finset.mem_univ i)

@[simp, grind =] theorem le_szoLipRadius_iff [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_max c : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    c ≤ szoLipRadius f L_max x ↔ ∀ i, c ≤ -f i x / L_max := by simp [szoLipRadius_def]

@[simp, grind =] theorem szoLipRadius_zero_lip [NeZero m]
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    szoLipRadius f 0 x = 0 := by simp [szoLipRadius_def]

/-- Attainment of `szoLipRadius f L_max x` by some constraint index $i$. -/
theorem exists_eq_szoLipRadius [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L_max : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ∃ i, -f i x / L_max = szoLipRadius f L_max x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ -f i x / L_max)
  exact ⟨i, hi.symm⟩

/-- Nonnegativity of `szoLipRadius f L_max x` for feasible $x \in \Omega$ and $0 \le L_{\max}$. -/
theorem szoLipRadius_nonneg [NeZero m] {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_max : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ szoFeasibleSet f) (hL : 0 ≤ L_max) :
    0 ≤ szoLipRadius f L_max x :=
  le_szoLipRadius_iff.mpr fun i ↦ div_nonneg (neg_nonneg.mpr (mem_szoFeasibleSet_iff.mp hx i)) hL

/-- Strict positivity of `szoLipRadius f L_max x` at strictly feasible $x$ when $0 < L_{\max}$. -/
theorem szoLipRadius_pos [NeZero m] {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_max : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsStrictlyFeasible f x) (hL : 0 < L_max) :
    0 < szoLipRadius f L_max x := by
  rw [szoLipRadius_def, Finset.lt_inf'_iff]
  exact fun i _ ↦ div_pos (neg_pos.mpr (isStrictlyFeasible_iff.mp hx i)) hL

/-- Product bound $L_{\max} \cdot l^*(x) \le -f_i(x)$ when $0 < L_{\max}$. -/
theorem mul_szoLipRadius_le_neg [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) {L_max : ℝ}
    (hL : 0 < L_max) (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    L_max * szoLipRadius f L_max x ≤ -f i x := by
  rw [mul_comm, ← le_div_iff₀ hL]; exact szoLipRadius_le_neg_div f L_max x i

/-- Product bound $L_{\max} \cdot l^*(x) \le -f_i(x)$ valid for all $0 \le L_{\max}$ whenever
$x \in \Omega$. -/
theorem mul_szoLipRadius_le_neg_of_mem_szoFeasibleSet [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_max : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ szoFeasibleSet f) (hL : 0 ≤ L_max) (i : Fin m) :
    L_max * szoLipRadius f L_max x ≤ -f i x := by
  rcases hL.eq_or_lt with rfl | hLpos
  · simp [mem_szoFeasibleSet_iff.mp hx i]
  · exact mul_szoLipRadius_le_neg f hLpos x i

/-- Under `HasSmoothnessBounds` and $0 \le L_{\max}$, $\mathcal{B}_{l^*(x)}(x) \subseteq \Omega$
for any $x \in \Omega$. -/
theorem closedBall_szoLipRadius_subset_szoFeasibleSet_of_nonneg [NeZero m]
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {L₀ : ℝ} {L : Fin m → ℝ} {M₀ : ℝ} {M : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx : x ∈ szoFeasibleSet f)
    (hL : 0 ≤ maxLipConst L) :
    closedBall x (szoLipRadius f (maxLipConst L) x) ⊆ szoFeasibleSet f := by
  intro y hy
  rw [mem_closedBall_iff_norm] at hy
  rw [mem_szoFeasibleSet_iff]
  intro i
  have h1 : f i y - f i x ≤ L i * ‖y - x‖ := (le_abs_self _).trans (h.abs_sub_constraint_le i y x)
  have h2 : L i * ‖y - x‖ ≤ maxLipConst L * ‖y - x‖ :=
    mul_le_mul_of_nonneg_right (le_maxLipConst L i) (norm_nonneg _)
  have h3 : maxLipConst L * ‖y - x‖ ≤ maxLipConst L * szoLipRadius f (maxLipConst L) x :=
    mul_le_mul_of_nonneg_left hy hL
  linarith [mul_szoLipRadius_le_neg_of_mem_szoFeasibleSet hx hL i]

/-- In positive dimension with $m \ge 1$, under `HasSmoothnessBounds`,
$\mathcal{B}_{l^*(x)}(x) \subseteq \Omega$ for any $x \in \Omega$. -/
theorem closedBall_szoLipRadius_subset_szoFeasibleSet [NeZero d] [NeZero m]
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {L₀ : ℝ} {L : Fin m → ℝ} {M₀ : ℝ} {M : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx : x ∈ szoFeasibleSet f) :
    closedBall x (szoLipRadius f (maxLipConst L) x) ⊆ szoFeasibleSet f :=
  closedBall_szoLipRadius_subset_szoFeasibleSet_of_nonneg h hx h.maxLipConst_nonneg

/-- Base finite-difference step size $\nu^*(x) := 2 l^*(x) / \sqrt{d}$ around $x$. -/
def szoBaseStep (d : ℕ) [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L_max : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * szoLipRadius f L_max x / √(d : ℝ)

theorem szoBaseStep_def (d : ℕ) [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L_max : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    szoBaseStep d f L_max x = 2 * szoLipRadius f L_max x / √(d : ℝ) := rfl

@[simp, grind =] theorem szoBaseStep_zero_dim [NeZero m]
    (f : Fin m → EuclideanSpace ℝ (Fin 0) → ℝ) (L_max : ℝ) (x : EuclideanSpace ℝ (Fin 0)) :
    szoBaseStep 0 f L_max x = 0 := by simp [szoBaseStep_def]

@[simp, grind =] theorem szoBaseStep_zero_lip [NeZero m]
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    szoBaseStep d f 0 x = 0 := by simp [szoBaseStep_def]

/-- Nonnegativity of `szoBaseStep` for feasible $x \in \Omega$ and $0 \le L_{\max}$. -/
theorem szoBaseStep_nonneg [NeZero m] {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_max : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ szoFeasibleSet f) (hL : 0 ≤ L_max) :
    0 ≤ szoBaseStep d f L_max x :=
  div_nonneg (mul_nonneg zero_le_two (szoLipRadius_nonneg hx hL)) (Real.sqrt_nonneg _)

/-- Strict positivity of `szoBaseStep` in positive dimension at strictly feasible $x$ when
$0 < L_{\max}$. -/
theorem szoBaseStep_pos [NeZero d] [NeZero m] {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {L_max : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : IsStrictlyFeasible f x) (hL : 0 < L_max) :
    0 < szoBaseStep d f L_max x :=
  div_pos (mul_pos two_pos (szoLipRadius_pos hx hL))
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d)))

/-- Exact cancellation $\sqrt{d} \cdot \nu^*(x) / 2 = l^*(x)$ in positive dimension. -/
theorem sqrt_mul_szoBaseStep_div_two [NeZero d] [NeZero m]
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L_max : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    √(d : ℝ) * szoBaseStep d f L_max x / 2 = szoLipRadius f L_max x := by
  have hsqrt : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))).ne'
  rw [szoBaseStep_def]; field_simp [hsqrt]

/-- When $d \ge 4$, $x \in \Omega$, and $0 \le L_{\max}$, $\nu^*(x) \le l^*(x)$. -/
theorem szoBaseStep_le_szoLipRadius_of_four_le [NeZero m] (hd : 4 ≤ d)
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_max : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ szoFeasibleSet f) (hL : 0 ≤ L_max) :
    szoBaseStep d f L_max x ≤ szoLipRadius f L_max x := by
  have htwo_le : (2 : ℝ) ≤ √(d : ℝ) := by
    rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num; exact_mod_cast hd)
  rw [szoBaseStep_def, div_le_iff₀ (lt_of_lt_of_le two_pos htwo_le)]
  nlinarith [szoLipRadius_nonneg hx hL]

/-- Feasibility of coordinate forward-difference sample points $x + \nu e_j$ whenever
$0 \le \nu \le l^*(x)$, $x \in \Omega$, and `HasSmoothnessBounds` holds in positive dimension. -/
theorem mem_szoFeasibleSet_add_smul_single [NeZero d] [NeZero m]
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {L₀ : ℝ} {L : Fin m → ℝ} {M₀ : ℝ} {M : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin d)} {ν : ℝ}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx : x ∈ szoFeasibleSet f)
    (hν_nonneg : 0 ≤ ν) (hν_le : ν ≤ szoLipRadius f (maxLipConst L) x) (j : Fin d) :
    x + ν • EuclideanSpace.single j 1 ∈ szoFeasibleSet f := by
  refine closedBall_szoLipRadius_subset_szoFeasibleSet h hx ?_
  rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hν_nonneg,
    EuclideanSpace.orthonormal_single.1 j, mul_one]
  exact hν_le

/-- Local quadratic upper approximation model
$F^M_i(x) := f_i(x_0) + \langle \nabla^\nu f_i(x_0), x - x_0 \rangle + 2 M_i \|x - x_0\|^2$. -/
def szoQuadApprox (ν M_i : ℝ) (f_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f_i x₀ + ⟪forwardFDGrad ν f_i x₀, x - x₀⟫ + 2 * M_i * ‖x - x₀‖ ^ 2

theorem szoQuadApprox_def (ν M_i : ℝ) (f_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    szoQuadApprox ν M_i f_i x₀ x =
      f_i x₀ + ⟪forwardFDGrad ν f_i x₀, x - x₀⟫ + 2 * M_i * ‖x - x₀‖ ^ 2 := rfl

@[simp, grind =] theorem szoQuadApprox_self (ν M_i : ℝ) (f_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : szoQuadApprox ν M_i f_i x₀ x₀ = f_i x₀ := by
  simp [szoQuadApprox_def]

/-- Monotonicity of `szoQuadApprox` in the curvature parameter $M_i \le M'_i$. -/
theorem szoQuadApprox_mono_smooth {ν M_i M'_i : ℝ} (hM : M_i ≤ M'_i)
    (f_i : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    szoQuadApprox ν M_i f_i x₀ x ≤ szoQuadApprox ν M'_i f_i x₀ x := by
  rw [szoQuadApprox_def, szoQuadApprox_def]; nlinarith [sq_nonneg ‖x - x₀‖]

/-- Continuity of `x ↦ szoQuadApprox ν M_i f_i x₀ x` on $\mathbb{R}^d$. -/
theorem continuous_szoQuadApprox (ν M_i : ℝ) (f_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : Continuous (szoQuadApprox ν M_i f_i x₀) := by
  change Continuous fun x ↦ f_i x₀ + ⟪forwardFDGrad ν f_i x₀, x - x₀⟫ + 2 * M_i * ‖x - x₀‖ ^ 2
  fun_prop

private lemma convex_combination_norm_sq {u v : EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
  have hdiff : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
    have ha1 : a * ‖u‖ ^ 2 = a * (a + b) * ‖u‖ ^ 2 := by rw [hab, mul_one]
    have hb1 : b * ‖v‖ ^ 2 = b * (a + b) * ‖v‖ ^ 2 := by rw [hab, mul_one]
    rw [ha1, hb1, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
    ring
  nlinarith [sq_nonneg ‖u - v‖, mul_nonneg ha hb]

/-- Convexity of `szoQuadApprox ν M_i f_i x₀` on $\mathbb{R}^d$ whenever $0 \le M_i$. -/
theorem convexOn_szoQuadApprox (ν : ℝ) {M_i : ℝ} (hM : 0 ≤ M_i)
    (f_i : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (szoQuadApprox ν M_i f_i x₀) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [szoQuadApprox_def, smul_eq_mul]
  have hcomb : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by
    rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
  rw [hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hnorm := convex_combination_norm_sq (u := x - x₀) (v := y - x₀) ha hb hab
  have hc : a * f_i x₀ + b * f_i x₀ = f_i x₀ := by rw [← add_mul, hab, one_mul]
  nlinarith

/-- Single-constraint quadratic safe set $\mathcal{S}_i(x_0; \nu) := \{x : F^M_i(x) \le 0\}$. -/
def szoSafeSetConstraint (ν M_i : ℝ) (f_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | szoQuadApprox ν M_i f_i x₀ x ≤ 0}

theorem szoSafeSetConstraint_def (ν M_i : ℝ) (f_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    szoSafeSetConstraint ν M_i f_i x₀ = {x | szoQuadApprox ν M_i f_i x₀ x ≤ 0} := rfl

@[simp, grind =] theorem mem_szoSafeSetConstraint_iff {ν M_i : ℝ}
    {f_i : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ x : EuclideanSpace ℝ (Fin d)} :
    x ∈ szoSafeSetConstraint ν M_i f_i x₀ ↔ szoQuadApprox ν M_i f_i x₀ x ≤ 0 := Iff.rfl

/-- Step-parameterized quadratic local safe set
$\mathcal{S}(x_0; \nu) := \bigcap_{i=1}^m \mathcal{S}_i(x_0; \nu)$. -/
def szoSafeSetWithStep (ν : ℝ) (M : Fin m → ℝ) (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋂ i, szoSafeSetConstraint ν (M i) (f i) x₀

theorem szoSafeSetWithStep_def (ν : ℝ) (M : Fin m → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    szoSafeSetWithStep ν M f x₀ = ⋂ i, szoSafeSetConstraint ν (M i) (f i) x₀ := rfl

@[simp, grind =] theorem mem_szoSafeSetWithStep_iff {ν : ℝ} {M : Fin m → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {x₀ x : EuclideanSpace ℝ (Fin d)} :
    x ∈ szoSafeSetWithStep ν M f x₀ ↔ ∀ i, szoQuadApprox ν (M i) (f i) x₀ x ≤ 0 := by
  simp [szoSafeSetWithStep_def]

/-- Base-step single-constraint quadratic safe set $\mathcal{S}^\circ_i(x_0)$ using
$\nu^* = 2 l^*(x_0) / \sqrt{d}$. -/
def szoBaseSafeSetConstraint [NeZero m] (L M : Fin m → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (i : Fin m) : Set (EuclideanSpace ℝ (Fin d)) :=
  szoSafeSetConstraint (szoBaseStep d f (maxLipConst L) x₀) (M i) (f i) x₀

theorem szoBaseSafeSetConstraint_def [NeZero m] (L M : Fin m → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    szoBaseSafeSetConstraint L M f x₀ i =
      szoSafeSetConstraint (szoBaseStep d f (maxLipConst L) x₀) (M i) (f i) x₀ := rfl

@[simp, grind =] theorem mem_szoBaseSafeSetConstraint_iff [NeZero m] {L M : Fin m → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {x₀ x : EuclideanSpace ℝ (Fin d)} {i : Fin m} :
    x ∈ szoBaseSafeSetConstraint L M f x₀ i ↔
      szoQuadApprox (szoBaseStep d f (maxLipConst L) x₀) (M i) (f i) x₀ x ≤ 0 := Iff.rfl

/-- Base-step quadratic local safe set $\mathcal{S}^\circ(x_0) := \mathcal{S}(x_0; \nu^*(x_0))$. -/
def szoBaseSafeSet [NeZero m] (L M : Fin m → ℝ) (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  szoSafeSetWithStep (szoBaseStep d f (maxLipConst L) x₀) M f x₀

theorem szoBaseSafeSet_def [NeZero m] (L M : Fin m → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    szoBaseSafeSet L M f x₀ = szoSafeSetWithStep (szoBaseStep d f (maxLipConst L) x₀) M f x₀ := rfl

/-- Intersection identity $\mathcal{S}^\circ(x_0) = \bigcap_{i=1}^m \mathcal{S}^\circ_i(x_0)$. -/
theorem szoBaseSafeSet_eq_iInter [NeZero m] (L M : Fin m → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    szoBaseSafeSet L M f x₀ = ⋂ i, szoBaseSafeSetConstraint L M f x₀ i := rfl

@[simp, grind =] theorem mem_szoBaseSafeSet_iff [NeZero m] {L M : Fin m → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {x₀ x : EuclideanSpace ℝ (Fin d)} :
    x ∈ szoBaseSafeSet L M f x₀ ↔
      ∀ i, szoQuadApprox (szoBaseStep d f (maxLipConst L) x₀) (M i) (f i) x₀ x ≤ 0 :=
  mem_szoSafeSetWithStep_iff

/-- Self-membership $x_0 \in \mathcal{S}_i(x_0; \nu)$ whenever $f_i(x_0) \le 0$. -/
theorem self_mem_szoSafeSetConstraint {ν M_i : ℝ} {f_i : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : f_i x₀ ≤ 0) :
    x₀ ∈ szoSafeSetConstraint ν M_i f_i x₀ := by simpa using hx₀

/-- Self-membership $x_0 \in \mathcal{S}(x_0; \nu)$ for any feasible point $x_0 \in \Omega$. -/
theorem self_mem_szoSafeSetWithStep {ν : ℝ} {M : Fin m → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ szoFeasibleSet f) : x₀ ∈ szoSafeSetWithStep ν M f x₀ := by
  simpa using mem_szoFeasibleSet_iff.mp hx₀

/-- Every strictly feasible point $x_0$ belongs to `szoSafeSetWithStep ν M f x₀`. -/
theorem IsStrictlyFeasible.self_mem_szoSafeSetWithStep {ν : ℝ} {M : Fin m → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : IsStrictlyFeasible f x₀) : x₀ ∈ szoSafeSetWithStep ν M f x₀ :=
  Papers.arxiv_2211_02645.self_mem_szoSafeSetWithStep hx₀.mem_szoFeasibleSet

/-- Every feasible point $x_0 \in \Omega$ belongs to `szoBaseSafeSet L M f x₀`. -/
theorem self_mem_szoBaseSafeSet [NeZero m] {L M : Fin m → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ szoFeasibleSet f) : x₀ ∈ szoBaseSafeSet L M f x₀ :=
  self_mem_szoSafeSetWithStep hx₀

/-- Every strictly feasible point $x_0$ belongs to `szoBaseSafeSet L M f x₀`. -/
theorem IsStrictlyFeasible.self_mem_szoBaseSafeSet [NeZero m] {L M : Fin m → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : IsStrictlyFeasible f x₀) : x₀ ∈ szoBaseSafeSet L M f x₀ :=
  Papers.arxiv_2211_02645.self_mem_szoBaseSafeSet hx₀.mem_szoFeasibleSet

/-- Antitonicity of `szoSafeSetConstraint` as $M_i$ increases. -/
theorem szoSafeSetConstraint_antitone_smooth {ν M_i M'_i : ℝ} (hM : M_i ≤ M'_i)
    (f_i : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    szoSafeSetConstraint ν M'_i f_i x₀ ⊆ szoSafeSetConstraint ν M_i f_i x₀ :=
  fun _ hx ↦ (szoQuadApprox_mono_smooth hM f_i x₀ _).trans hx

/-- Antitonicity (increased conservativeness) of `szoSafeSetWithStep` as $M$ increases. -/
theorem szoSafeSetWithStep_antitone_smooth {ν : ℝ} {M M' : Fin m → ℝ} (hM : ∀ i, M i ≤ M' i)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    szoSafeSetWithStep ν M' f x₀ ⊆ szoSafeSetWithStep ν M f x₀ :=
  iInter_mono fun i ↦ szoSafeSetConstraint_antitone_smooth (hM i) (f i) x₀

/-- Closedness of `szoSafeSetConstraint`. -/
theorem isClosed_szoSafeSetConstraint (ν M_i : ℝ) (f_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : IsClosed (szoSafeSetConstraint ν M_i f_i x₀) :=
  isClosed_le (continuous_szoQuadApprox ν M_i f_i x₀) continuous_const

/-- Closedness of `szoSafeSetWithStep`. -/
theorem isClosed_szoSafeSetWithStep (ν : ℝ) (M : Fin m → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsClosed (szoSafeSetWithStep ν M f x₀) :=
  isClosed_iInter fun i ↦ isClosed_szoSafeSetConstraint ν (M i) (f i) x₀

/-- Closedness of `szoBaseSafeSet`. -/
theorem isClosed_szoBaseSafeSet [NeZero m] (L M : Fin m → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsClosed (szoBaseSafeSet L M f x₀) :=
  isClosed_szoSafeSetWithStep _ M f x₀

/-- Convexity of `szoSafeSetConstraint` whenever $0 \le M_i$. -/
theorem convex_szoSafeSetConstraint (ν : ℝ) {M_i : ℝ} (hM : 0 ≤ M_i)
    (f_i : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (szoSafeSetConstraint ν M_i f_i x₀) := by
  simpa [szoSafeSetConstraint_def] using (convexOn_szoQuadApprox ν hM f_i x₀).convex_le 0

/-- Convexity of `szoSafeSetWithStep` whenever $0 \le M_i$ for all $i$. -/
theorem convex_szoSafeSetWithStep (ν : ℝ) {M : Fin m → ℝ} (hM : ∀ i, 0 ≤ M i)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (szoSafeSetWithStep ν M f x₀) :=
  convex_iInter fun i ↦ convex_szoSafeSetConstraint ν (hM i) (f i) x₀

/-- Convexity of `szoBaseSafeSet` in positive dimension under `HasSmoothnessBounds`. -/
theorem convex_szoBaseSafeSet [NeZero d] [NeZero m]
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {L₀ : ℝ} {L : Fin m → ℝ} {M₀ : ℝ} {M : Fin m → ℝ}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (szoBaseSafeSet L M f x₀) :=
  convex_szoSafeSetWithStep _ h.constraint_smooth_nonneg f x₀

/-- Center $O^\nu_i(x_0) := x_0 - \frac{1}{4 M_i} \nabla^\nu f_i(x_0)$ of the Euclidean closed ball
representing `szoSafeSetConstraint ν M_i f_i x₀` for $M_i > 0$. -/
def szoSafeBallCenter (ν M_i : ℝ) (f_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x₀ - (4 * M_i)⁻¹ • forwardFDGrad ν f_i x₀

theorem szoSafeBallCenter_def (ν M_i : ℝ) (f_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    szoSafeBallCenter ν M_i f_i x₀ = x₀ - (4 * M_i)⁻¹ • forwardFDGrad ν f_i x₀ := rfl

/-- Squared radius $(r^\nu_i(x_0))^2 := -\frac{f_i(x_0)}{2 M_i} +
\frac{\|\nabla^\nu f_i(x_0)\|^2}{16 M_i^2}$ of the safe-set ball. -/
def szoSafeBallRadiusSq (ν M_i : ℝ) (f_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -f_i x₀ / (2 * M_i) + ‖forwardFDGrad ν f_i x₀‖ ^ 2 / (16 * M_i ^ 2)

theorem szoSafeBallRadiusSq_def (ν M_i : ℝ) (f_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    szoSafeBallRadiusSq ν M_i f_i x₀ =
      -f_i x₀ / (2 * M_i) + ‖forwardFDGrad ν f_i x₀‖ ^ 2 / (16 * M_i ^ 2) := rfl

/-- Radius $r^\nu_i(x_0) := \sqrt{(r^\nu_i(x_0))^2}$ of the safe-set Euclidean closed ball. -/
def szoSafeBallRadius (ν M_i : ℝ) (f_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  √(szoSafeBallRadiusSq ν M_i f_i x₀)

theorem szoSafeBallRadius_def (ν M_i : ℝ) (f_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    szoSafeBallRadius ν M_i f_i x₀ = √(szoSafeBallRadiusSq ν M_i f_i x₀) := rfl

/-- Exact completion-of-the-square identity $F^M_i(x) = 2 M_i (\|x - O^\nu_i(x_0)\|^2 -
(r^\nu_i(x_0))^2)$ whenever $M_i \ne 0$. -/
theorem szoQuadApprox_eq_two_mul_norm_sub_sq_sub {ν M_i : ℝ} (hM : M_i ≠ 0)
    (f_i : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    szoQuadApprox ν M_i f_i x₀ x =
      2 * M_i * (‖x - szoSafeBallCenter ν M_i f_i x₀‖ ^ 2 - szoSafeBallRadiusSq ν M_i f_i x₀) := by
  have hshift : x - szoSafeBallCenter ν M_i f_i x₀ =
      (x - x₀) + (4 * M_i)⁻¹ • forwardFDGrad ν f_i x₀ := by rw [szoSafeBallCenter_def]; abel
  have h4M : 4 * M_i ≠ 0 := mul_ne_zero four_ne_zero hM
  rw [szoQuadApprox_def, szoSafeBallRadiusSq_def, hshift, norm_add_sq_real, real_inner_smul_right,
    real_inner_comm (forwardFDGrad ν f_i x₀) (x - x₀), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hM, h4M]; ring

/-- Nonnegativity of `szoSafeBallRadiusSq` when $0 < M_i$ and $f_i(x_0) \le 0$. -/
theorem szoSafeBallRadiusSq_nonneg {ν M_i : ℝ} {f_i : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hM : 0 < M_i) (hx₀ : f_i x₀ ≤ 0) :
    0 ≤ szoSafeBallRadiusSq ν M_i f_i x₀ := by
  rw [szoSafeBallRadiusSq_def]
  exact add_nonneg (div_nonneg (neg_nonneg.mpr hx₀) (by positivity)) (by positivity)

/-- Strict positivity of `szoSafeBallRadius` when $0 < M_i$ and $f_i(x_0) < 0$. -/
theorem szoSafeBallRadius_pos {ν M_i : ℝ} {f_i : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hM : 0 < M_i) (hx₀ : f_i x₀ < 0) :
    0 < szoSafeBallRadius ν M_i f_i x₀ := by
  rw [szoSafeBallRadius_def, Real.sqrt_pos, szoSafeBallRadiusSq_def]
  exact add_pos_of_pos_of_nonneg (div_pos (neg_pos.mpr hx₀) (by positivity)) (by positivity)

/-- **Closed-ball completion-of-the-square identity:** for $0 < M_i$ and $f_i(x_0) \le 0$,
`szoSafeSetConstraint ν M_i f_i x₀` coincides with the Euclidean closed ball centered at
$x_0 - (4 M_i)^{-1} \nabla^\nu f_i(x_0)$ of radius
$\sqrt{-f_i(x_0) / (2 M_i) + \|\nabla^\nu f_i(x_0)\|^2 / (16 M_i^2)}$. -/
theorem szoSafeSetConstraint_eq_closedBall {ν M_i : ℝ} {f_i : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hM : 0 < M_i) (hx₀ : f_i x₀ ≤ 0) :
    szoSafeSetConstraint ν M_i f_i x₀ =
      closedBall (x₀ - (4 * M_i)⁻¹ • forwardFDGrad ν f_i x₀)
        (√(-f_i x₀ / (2 * M_i) + ‖forwardFDGrad ν f_i x₀‖ ^ 2 / (16 * M_i ^ 2))) := by
  have hr0 := szoSafeBallRadiusSq_nonneg (ν := ν) hM hx₀
  ext x
  rw [mem_szoSafeSetConstraint_iff, szoQuadApprox_eq_two_mul_norm_sub_sq_sub hM.ne',
    mem_closedBall_iff_norm, ← szoSafeBallCenter_def, ← szoSafeBallRadiusSq_def,
    Real.le_sqrt (norm_nonneg _) hr0]
  have h2M : 0 < 2 * M_i := by positivity
  exact ⟨fun hle ↦ by nlinarith,
    fun hsq ↦ mul_nonpos_of_nonneg_of_nonpos h2M.le (sub_nonpos.mpr hsq)⟩

/-- Closed-ball inclusion valid for every center $x_0$ whenever $0 < M_i$. -/
theorem szoSafeSetConstraint_subset_closedBall {ν M_i : ℝ} (hM : 0 < M_i)
    (f_i : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    szoSafeSetConstraint ν M_i f_i x₀ ⊆
      closedBall (szoSafeBallCenter ν M_i f_i x₀) (szoSafeBallRadius ν M_i f_i x₀) := by
  intro x hx
  rw [mem_szoSafeSetConstraint_iff, szoQuadApprox_eq_two_mul_norm_sub_sq_sub hM.ne'] at hx
  rw [mem_closedBall_iff_norm, szoSafeBallRadius_def]
  exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- Boundedness of `szoSafeSetConstraint ν M_i f_i x₀` whenever $0 < M_i$. -/
theorem isBounded_szoSafeSetConstraint (ν : ℝ) {M_i : ℝ} (hM : 0 < M_i)
    (f_i : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Bornology.IsBounded (szoSafeSetConstraint ν M_i f_i x₀) :=
  isBounded_closedBall.subset (szoSafeSetConstraint_subset_closedBall hM f_i x₀)

/-- Compactness of `szoSafeSetConstraint ν M_i f_i x₀` whenever $0 < M_i$. -/
theorem isCompact_szoSafeSetConstraint (ν : ℝ) {M_i : ℝ} (hM : 0 < M_i)
    (f_i : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsCompact (szoSafeSetConstraint ν M_i f_i x₀) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_szoSafeSetConstraint ν M_i f_i x₀)
    (isBounded_szoSafeSetConstraint ν hM f_i x₀)

/-- Boundedness of `szoSafeSetWithStep ν M f x₀` whenever $\exists i, \; 0 < M_i$. -/
theorem isBounded_szoSafeSetWithStep (ν : ℝ) {M : Fin m → ℝ} (hM : ∃ i, 0 < M i)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Bornology.IsBounded (szoSafeSetWithStep ν M f x₀) := by
  obtain ⟨i, hi⟩ := hM
  exact (isBounded_szoSafeSetConstraint ν hi (f i) x₀).subset (iInter_subset _ i)

/-- Compactness of `szoSafeSetWithStep ν M f x₀` whenever $\exists i, \; 0 < M_i$. -/
theorem isCompact_szoSafeSetWithStep (ν : ℝ) {M : Fin m → ℝ} (hM : ∃ i, 0 < M i)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsCompact (szoSafeSetWithStep ν M f x₀) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_szoSafeSetWithStep ν M f x₀)
    (isBounded_szoSafeSetWithStep ν hM f x₀)

/-- Convergence of the finite-difference safe-ball centers $O^{\nu_k}_i(u_k)$ to the limiting
exact-gradient center $x_c - (4 M_i)^{-1} \nabla f_i(x_c)$ as $u_k \to x_c$ and $\nu_k \to 0^+$. -/
theorem tendsto_szoSafeBallCenter {α : Type*} {l : Filter α}
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {L₀ : ℝ} {L : Fin m → ℝ} {M₀ : ℝ} {M : Fin m → ℝ}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (i : Fin m)
    {u : α → EuclideanSpace ℝ (Fin d)} {x_c : EuclideanSpace ℝ (Fin d)} {ν : α → ℝ}
    (hu : Tendsto u l (𝓝 x_c)) (hν : Tendsto ν l (𝓝 0)) (hν_pos : ∀ᶠ k in l, 0 < ν k) :
    Tendsto (fun k ↦ szoSafeBallCenter (ν k) (M i) (f i) (u k)) l
      (𝓝 (x_c - (4 * M i)⁻¹ • gradient (f i) x_c)) := by
  simp only [szoSafeBallCenter_def]
  exact hu.sub ((tendsto_forwardFDGrad_constraint h i hu hν hν_pos).const_smul (4 * M i)⁻¹)

/-- Convergence of the finite-difference safe-ball radii $r^{\nu_k}_i(u_k)$ to the limiting
exact-gradient radius $\sqrt{-f_i(x_c) / (2 M_i) + \|\nabla f_i(x_c)\|^2 / (16 M_i^2)}$ as
$u_k \to x_c$ and $\nu_k \to 0^+$. -/
theorem tendsto_szoSafeBallRadius {α : Type*} {l : Filter α}
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {L₀ : ℝ} {L : Fin m → ℝ} {M₀ : ℝ} {M : Fin m → ℝ}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (i : Fin m)
    {u : α → EuclideanSpace ℝ (Fin d)} {x_c : EuclideanSpace ℝ (Fin d)} {ν : α → ℝ}
    (hu : Tendsto u l (𝓝 x_c)) (hν : Tendsto ν l (𝓝 0)) (hν_pos : ∀ᶠ k in l, 0 < ν k) :
    Tendsto (fun k ↦ szoSafeBallRadius (ν k) (M i) (f i) (u k)) l
      (𝓝 (√(-f i x_c / (2 * M i) + ‖gradient (f i) x_c‖ ^ 2 / (16 * M i ^ 2)))) := by
  simp only [szoSafeBallRadius_def, szoSafeBallRadiusSq_def]
  have hf_lim : Tendsto (fun k ↦ -f i (u k) / (2 * M i)) l (𝓝 (-f i x_c / (2 * M i))) :=
    (((h.continuous_constraint i).tendsto x_c).comp hu).neg.div_const (2 * M i)
  have hg_lim : Tendsto (fun k ↦ ‖forwardFDGrad (ν k) (f i) (u k)‖ ^ 2 / (16 * M i ^ 2)) l
      (𝓝 (‖gradient (f i) x_c‖ ^ 2 / (16 * M i ^ 2))) :=
    ((tendsto_forwardFDGrad_constraint h i hu hν hν_pos).norm.pow 2).div_const (16 * M i ^ 2)
  exact (Real.continuous_sqrt.tendsto _).comp (hf_lim.add hg_lim)

end RadiiAndSafeSets

/-! ### 3. Local safe-set containment and preservation of strict feasibility -/

section ContainmentAndStrictFeasibility

variable {d m : ℕ} [NeZero d] [NeZero m]
  {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {L₀ : ℝ} {L : Fin m → ℝ} {M₀ : ℝ} {M : Fin m → ℝ}

/-- Quantitative quadratic majorization outside $\mathcal{B}_{l^*(x_0)}(x_0)$: for any
$0 < \nu \le \nu^*(x_0)$ and $x$ with $l^*(x_0) \le \|x - x_0\|$,
$f_i(x) + \frac{M_i}{2} \|x - x_0\|^2 \le F^M_i(x)$. -/
theorem constraint_add_half_smooth_le_szoQuadApprox {x₀ x : EuclideanSpace ℝ (Fin d)} {ν : ℝ}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hν_pos : 0 < ν)
    (hν_le : ν ≤ szoBaseStep d f (maxLipConst L) x₀)
    (hdist : szoLipRadius f (maxLipConst L) x₀ ≤ ‖x - x₀‖) (i : Fin m) :
    f i x + M i / 2 * ‖x - x₀‖ ^ 2 ≤ szoQuadApprox ν (M i) (f i) x₀ x := by
  have hM_nn : 0 ≤ M i := h.constraint_smooth_nonneg i
  have hdesc := (h.hasLipschitzGrad_constraint i).apply_le_add_inner_add_div_norm_sq x₀ x
  have herr_norm := norm_szoGradError_le h hν_pos i x₀
  have hstep_err : √(d : ℝ) * M i / 2 * ν ≤ M i * ‖x - x₀‖ := by
    calc
      √(d : ℝ) * M i / 2 * ν ≤ √(d : ℝ) * M i / 2 * szoBaseStep d f (maxLipConst L) x₀ :=
        mul_le_mul_of_nonneg_left hν_le (by positivity)
      _ = M i * (√(d : ℝ) * szoBaseStep d f (maxLipConst L) x₀ / 2) := by ring
      _ = M i * szoLipRadius f (maxLipConst L) x₀ := by rw [sqrt_mul_szoBaseStep_div_two]
      _ ≤ M i * ‖x - x₀‖ := mul_le_mul_of_nonneg_left hdist hM_nn
  have hinner_split : ⟪gradient (f i) x₀, x - x₀⟫ =
      ⟪forwardFDGrad ν (f i) x₀, x - x₀⟫ + ⟪-szoGradError ν (f i) x₀, x - x₀⟫ := by
    rw [forwardFDGrad_eq_gradient_add_szoGradError, inner_add_left, inner_neg_left]; ring
  have hcs : ⟪-szoGradError ν (f i) x₀, x - x₀⟫ ≤ M i * ‖x - x₀‖ ^ 2 := by
    calc
      ⟪-szoGradError ν (f i) x₀, x - x₀⟫ ≤ ‖-szoGradError ν (f i) x₀‖ * ‖x - x₀‖ :=
        real_inner_le_norm _ _
      _ = ‖szoGradError ν (f i) x₀‖ * ‖x - x₀‖ := by rw [norm_neg]
      _ ≤ (√(d : ℝ) * M i / 2 * ν) * ‖x - x₀‖ :=
        mul_le_mul_of_nonneg_right herr_norm (norm_nonneg _)
      _ ≤ (M i * ‖x - x₀‖) * ‖x - x₀‖ := mul_le_mul_of_nonneg_right hstep_err (norm_nonneg _)
      _ = M i * ‖x - x₀‖ ^ 2 := by ring
  rw [szoQuadApprox_def]; linarith

/-- Degenerate zero-Lipschitz lemma: if `maxLipConst L = 0` under `HasSmoothnessBounds` and $x_0$
is strictly feasible, every $x \in \mathbb{R}^d$ is strictly feasible. -/
theorem isStrictlyFeasible_univ_of_maxLipConst_eq_zero {x₀ : EuclideanSpace ℝ (Fin d)}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx₀ : IsStrictlyFeasible f x₀)
    (hL0 : maxLipConst L = 0) (x : EuclideanSpace ℝ (Fin d)) : IsStrictlyFeasible f x := by
  rw [isStrictlyFeasible_iff]
  intro i
  have hLi_eq : L i = 0 :=
    le_antisymm ((le_maxLipConst L i).trans_eq hL0) (h.constraint_lip_nonneg i)
  have hlip := h.abs_sub_constraint_le i x x₀
  rw [hLi_eq, zero_mul, abs_nonpos_iff, sub_eq_zero] at hlip
  exact hlip ▸ isStrictlyFeasible_iff.mp hx₀ i

/-- **General quadratic safe-set containment:** under `HasSmoothnessBounds`, strict feasibility of
$x_0$, and $0 < \nu \le \nu^*(x_0)$, `szoSafeSetWithStep ν M f x₀ ⊆ szoFeasibleSet f`. -/
theorem szoSafeSetWithStep_subset_szoFeasibleSet {x₀ : EuclideanSpace ℝ (Fin d)} {ν : ℝ}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx₀ : IsStrictlyFeasible f x₀)
    (hν_pos : 0 < ν) (hν_le : ν ≤ szoBaseStep d f (maxLipConst L) x₀) :
    szoSafeSetWithStep ν M f x₀ ⊆ szoFeasibleSet f := by
  intro x hx
  by_cases hball : ‖x - x₀‖ ≤ szoLipRadius f (maxLipConst L) x₀
  · exact closedBall_szoLipRadius_subset_szoFeasibleSet h hx₀.mem_szoFeasibleSet
      (mem_closedBall_iff_norm.mpr hball)
  · rw [mem_szoFeasibleSet_iff]
    intro i
    have hmaj := constraint_add_half_smooth_le_szoQuadApprox h hν_pos hν_le (le_of_not_ge hball) i
    have hnn : 0 ≤ M i / 2 * ‖x - x₀‖ ^ 2 :=
      mul_nonneg (div_nonneg (h.constraint_smooth_nonneg i) zero_le_two) (sq_nonneg _)
    linarith [mem_szoSafeSetWithStep_iff.mp hx i]

/-- **Local safe-set construction containment:** under `HasSmoothnessBounds`, for any strictly
feasible point $x_0$, $\mathcal{S}^\circ(x_0) \subseteq \Omega$. -/
theorem szoBaseSafeSet_subset_szoFeasibleSet {x₀ : EuclideanSpace ℝ (Fin d)}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx₀ : IsStrictlyFeasible f x₀) :
    szoBaseSafeSet L M f x₀ ⊆ szoFeasibleSet f := by
  rcases h.maxLipConst_nonneg.eq_or_lt with hL0 | hLpos
  · exact fun x _ ↦
      (isStrictlyFeasible_univ_of_maxLipConst_eq_zero h hx₀ hL0.symm x).mem_szoFeasibleSet
  · exact szoSafeSetWithStep_subset_szoFeasibleSet h hx₀ (szoBaseStep_pos hx₀ hLpos) le_rfl

/-- Strict-feasibility preservation under positive curvature weights ($M_i > 0$ for all $i$) and
$0 < \nu \le \nu^*(x_k)$. -/
theorem isStrictlyFeasible_of_mem_szoSafeSetWithStep_of_pos
    {x_k x : EuclideanSpace ℝ (Fin d)} {ν : ℝ}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx_k : IsStrictlyFeasible f x_k)
    (hM : ∀ i, 0 < M i) (hν_pos : 0 < ν) (hν_le : ν ≤ szoBaseStep d f (maxLipConst L) x_k)
    (hx : x ∈ szoSafeSetWithStep ν M f x_k) : IsStrictlyFeasible f x := by
  rcases h.maxLipConst_nonneg.eq_or_lt with hL0 | hLpos
  · exact isStrictlyFeasible_univ_of_maxLipConst_eq_zero h hx_k hL0.symm x
  · rw [isStrictlyFeasible_iff]
    intro i
    by_cases hlt : ‖x - x_k‖ < szoLipRadius f (maxLipConst L) x_k
    · have h1 : f i x - f i x_k ≤ L i * ‖x - x_k‖ :=
        (le_abs_self _).trans (h.abs_sub_constraint_le i x x_k)
      have h2 : L i * ‖x - x_k‖ ≤ maxLipConst L * ‖x - x_k‖ :=
        mul_le_mul_of_nonneg_right (le_maxLipConst L i) (norm_nonneg _)
      have h3 : maxLipConst L * ‖x - x_k‖ < maxLipConst L * szoLipRadius f (maxLipConst L) x_k :=
        mul_lt_mul_of_pos_left hlt hLpos
      linarith [mul_szoLipRadius_le_neg f hLpos x_k i]
    · have hdist : szoLipRadius f (maxLipConst L) x_k ≤ ‖x - x_k‖ := le_of_not_gt hlt
      have hnorm_pos : 0 < ‖x - x_k‖ := (szoLipRadius_pos hx_k hLpos).trans_le hdist
      have hmaj := constraint_add_half_smooth_le_szoQuadApprox h hν_pos hν_le hdist i
      have hpos_term : 0 < M i / 2 * ‖x - x_k‖ ^ 2 :=
        mul_pos (div_pos (hM i) two_pos) (sq_pos_of_pos hnorm_pos)
      linarith [mem_szoSafeSetWithStep_iff.mp hx i]

/-- **Strict-feasibility preservation under strict smoothness upper bounds
($M_i > M_{i,\mathrm{inf}}$):** every $x \in \mathcal{S}(x_k; \nu)$ is strictly feasible whenever
$x_k$ is strictly feasible and $0 < \nu \le \nu^*(x_k)$. -/
theorem isStrictlyFeasible_of_mem_szoSafeSetWithStep {x_k x : EuclideanSpace ℝ (Fin d)} {ν : ℝ}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx_k : IsStrictlyFeasible f x_k)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i)
    (hν_pos : 0 < ν) (hν_le : ν ≤ szoBaseStep d f (maxLipConst L) x_k)
    (hx : x ∈ szoSafeSetWithStep ν M f x_k) : IsStrictlyFeasible f x :=
  isStrictlyFeasible_of_mem_szoSafeSetWithStep_of_pos h hx_k
    (fun i ↦ (h.infSmoothConstOn_le hx_k i).1.trans_lt (hM i)) hν_pos hν_le hx

/-- Base-step strict-feasibility preservation: under `HasSmoothnessBounds`, strict feasibility of
$x_0$, and $M_{i,\mathrm{inf}} < M_i$ for all $i$, every $x \in \mathcal{S}^\circ(x_0)$ is strictly
feasible. -/
theorem isStrictlyFeasible_of_mem_szoBaseSafeSet {x₀ x : EuclideanSpace ℝ (Fin d)}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx₀ : IsStrictlyFeasible f x₀)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i)
    (hx : x ∈ szoBaseSafeSet L M f x₀) : IsStrictlyFeasible f x := by
  have hM_pos : ∀ i, 0 < M i := fun i ↦ (h.infSmoothConstOn_le hx₀ i).1.trans_lt (hM i)
  rcases h.maxLipConst_nonneg.eq_or_lt with hL0 | hLpos
  · exact isStrictlyFeasible_univ_of_maxLipConst_eq_zero h hx₀ hL0.symm x
  · exact isStrictlyFeasible_of_mem_szoSafeSetWithStep_of_pos h hx₀ hM_pos
      (szoBaseStep_pos hx₀ hLpos) le_rfl hx

end ContainmentAndStrictFeasibility

/-! ### 4. Comparison with Lipschitz ball safe sets and hypothesis sharpness -/

section LipComparisonAndSharpness

variable {d m : ℕ}

/-- Isotropic Lipschitz upper approximation $F^L_i(x) := f_i(x_0) + L_{\max} \|x - x_0\|$. -/
def szoLipApprox (L_max : ℝ) (f_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f_i x₀ + L_max * ‖x - x₀‖

theorem szoLipApprox_def (L_max : ℝ) (f_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    szoLipApprox L_max f_i x₀ x = f_i x₀ + L_max * ‖x - x₀‖ := rfl

@[simp, grind =] theorem szoLipApprox_self (L_max : ℝ) (f_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : szoLipApprox L_max f_i x₀ x₀ = f_i x₀ := by
  simp [szoLipApprox_def]

/-- Isotropic Lipschitz ball local safe set
$\mathcal{C}(x_0) := \bigcap_{i=1}^m \{x \in \mathbb{R}^d :
\|x - x_0\| \le -f_i(x_0) / L_{\max}\}$. -/
def szoLipSafeSet (L_max : ℝ) (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋂ i, {x | ‖x - x₀‖ ≤ -f i x₀ / L_max}

theorem szoLipSafeSet_def (L_max : ℝ) (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    szoLipSafeSet L_max f x₀ = ⋂ i, {x | ‖x - x₀‖ ≤ -f i x₀ / L_max} := rfl

@[simp, grind =] theorem mem_szoLipSafeSet_iff {L_max : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {x₀ x : EuclideanSpace ℝ (Fin d)} :
    x ∈ szoLipSafeSet L_max f x₀ ↔ ∀ i, ‖x - x₀‖ ≤ -f i x₀ / L_max := by simp [szoLipSafeSet_def]

/-- When $0 < L_{\max}$,
$\mathcal{C}(x_0) = \{x \in \mathbb{R}^d : F^L_i(x) \le 0, \; \forall i\}$. -/
theorem szoLipSafeSet_eq_setOf_szoLipApprox_nonpos {L_max : ℝ} (hL : 0 < L_max)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    szoLipSafeSet L_max f x₀ = {x | ∀ i, szoLipApprox L_max (f i) x₀ x ≤ 0} := by
  ext x
  simp only [mem_szoLipSafeSet_iff, Set.mem_ofPred_eq, szoLipApprox_def]
  refine forall_congr' fun i ↦ ?_
  rw [le_div_iff₀ hL, mul_comm]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For $m \ge 1$, $\mathcal{C}(x_0)$ equals `Metric.closedBall x₀ (szoLipRadius f L_max x₀)`. -/
theorem szoLipSafeSet_eq_closedBall_szoLipRadius [NeZero m] (L_max : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    szoLipSafeSet L_max f x₀ = closedBall x₀ (szoLipRadius f L_max x₀) := by
  ext x; rw [mem_szoLipSafeSet_iff, mem_closedBall_iff_norm, le_szoLipRadius_iff]

/-- In positive dimension with $m \ge 1$, under `HasSmoothnessBounds` and $x_0 \in \Omega$,
$\mathcal{C}(x_0) \subseteq \Omega$. -/
theorem szoLipSafeSet_subset_szoFeasibleSet [NeZero d] [NeZero m]
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {L₀ : ℝ} {L : Fin m → ℝ} {M₀ : ℝ} {M : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx₀ : x₀ ∈ szoFeasibleSet f) :
    szoLipSafeSet (maxLipConst L) f x₀ ⊆ szoFeasibleSet f := by
  rw [szoLipSafeSet_eq_closedBall_szoLipRadius]
  exact closedBall_szoLipRadius_subset_szoFeasibleSet h hx₀

/-- **Pointwise quadratic-vs-Lipschitz model dominance:** for $0 < M_i$, every point $x$ satisfying
$0 < \|x - x_0\| < (L_{\max} - \|\nabla^\nu f_i(x_0)\|) / (2 M_i)$ satisfies
$F^M_i(x) < F^L_i(x)$. -/
theorem szoQuadApprox_lt_szoLipApprox {ν M_i L_max : ℝ} {f_i : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin d)} (hM : 0 < M_i) (hne : 0 < ‖x - x₀‖)
    (hsmall : ‖x - x₀‖ < (L_max - ‖forwardFDGrad ν f_i x₀‖) / (2 * M_i)) :
    szoQuadApprox ν M_i f_i x₀ x < szoLipApprox L_max f_i x₀ x := by
  have h2M : 0 < 2 * M_i := by positivity
  have hmul : ‖x - x₀‖ * (2 * M_i) < L_max - ‖forwardFDGrad ν f_i x₀‖ :=
    (lt_div_iff₀ h2M).mp hsmall
  have hcs := real_inner_le_norm (forwardFDGrad ν f_i x₀) (x - x₀)
  have hlt : (‖forwardFDGrad ν f_i x₀‖ + 2 * M_i * ‖x - x₀‖) * ‖x - x₀‖ < L_max * ‖x - x₀‖ :=
    mul_lt_mul_of_pos_right (by linarith) hne
  rw [szoQuadApprox_def, szoLipApprox_def]; linarith

/-- Small-displacement dominance existence: whenever $0 \le M_i$ and
$\|\nabla^\nu f_i(x_0)\| < L_{\max}$, there exists $r > 0$ such that $F^M_i(x) < F^L_i(x)$ for all
$0 < \|x - x_0\| < r$. -/
theorem exists_pos_szoQuadApprox_lt_szoLipApprox {ν M_i L_max : ℝ}
    {f_i : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hM : 0 ≤ M_i) (hgrad : ‖forwardFDGrad ν f_i x₀‖ < L_max) :
    ∃ r > 0, ∀ x, 0 < ‖x - x₀‖ → ‖x - x₀‖ < r →
      szoQuadApprox ν M_i f_i x₀ x < szoLipApprox L_max f_i x₀ x := by
  have hden : 0 < 2 * M_i + 1 := by positivity
  refine ⟨(L_max - ‖forwardFDGrad ν f_i x₀‖) / (2 * M_i + 1),
    div_pos (sub_pos.mpr hgrad) hden, fun x hne hlt ↦ ?_⟩
  have hmul := (lt_div_iff₀ hden).mp hlt
  have hcs := real_inner_le_norm (forwardFDGrad ν f_i x₀) (x - x₀)
  have hprod : (‖forwardFDGrad ν f_i x₀‖ + 2 * M_i * ‖x - x₀‖) * ‖x - x₀‖ < L_max * ‖x - x₀‖ :=
    mul_lt_mul_of_pos_right (by nlinarith) hne
  rw [szoQuadApprox_def, szoLipApprox_def]; linarith

/-- Weak inclusion $\mathcal{C}(x_0) \subseteq \mathcal{S}(x_0; \nu)$ whenever $x_0 \in \Omega$,
$0 < L_{\max}$, $0 \le M_i$, and $\|\nabla^\nu f_i(x_0)\| + 2 M_i l^*(x_0) \le L_{\max}$ for all
$i$. -/
theorem szoLipSafeSet_subset_szoSafeSetWithStep [NeZero m] {ν L_max : ℝ} {M : Fin m → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ szoFeasibleSet f) (hL : 0 < L_max) (hM : ∀ i, 0 ≤ M i)
    (hslack : ∀ i, ‖forwardFDGrad ν (f i) x₀‖ + 2 * M i * szoLipRadius f L_max x₀ ≤ L_max) :
    szoLipSafeSet L_max f x₀ ⊆ szoSafeSetWithStep ν M f x₀ := by
  intro x hx
  rw [szoLipSafeSet_eq_closedBall_szoLipRadius, mem_closedBall_iff_norm] at hx
  rw [mem_szoSafeSetWithStep_iff]
  intro i
  have hcs := real_inner_le_norm (forwardFDGrad ν (f i) x₀) (x - x₀)
  have h1 : 2 * M i * ‖x - x₀‖ ≤ 2 * M i * szoLipRadius f L_max x₀ :=
    mul_le_mul_of_nonneg_left hx (mul_nonneg zero_le_two (hM i))
  have h2 : (‖forwardFDGrad ν (f i) x₀‖ + 2 * M i * ‖x - x₀‖) * ‖x - x₀‖ ≤ L_max * ‖x - x₀‖ :=
    mul_le_mul_of_nonneg_right (by linarith [hslack i]) (norm_nonneg _)
  have h3 : L_max * ‖x - x₀‖ ≤ L_max * szoLipRadius f L_max x₀ :=
    mul_le_mul_of_nonneg_left hx hL.le
  have h4 := mul_szoLipRadius_le_neg_of_mem_szoFeasibleSet hx₀ hL.le i
  rw [szoQuadApprox_def]; nlinarith

/-- **Strict boundary less-conservativeness ($\mathcal{C}(x_0) \subsetneq \mathcal{S}(x_0; \nu)$):**
in positive dimension with $m \ge 1$, if $x_0$ is strictly feasible, $0 < L_{\max}$, $0 \le M_i$,
and $\|\nabla^\nu f_i(x_0)\| + 2 M_i l^*(x_0) < L_{\max}$ for every $i$, then
$\mathcal{C}(x_0) \subsetneq \mathcal{S}(x_0; \nu)$. -/
theorem szoLipSafeSet_ssubset_szoSafeSetWithStep [NeZero d] [NeZero m] {ν L_max : ℝ}
    {M : Fin m → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : IsStrictlyFeasible f x₀) (hL : 0 < L_max) (hM : ∀ i, 0 ≤ M i)
    (hslack : ∀ i, ‖forwardFDGrad ν (f i) x₀‖ + 2 * M i * szoLipRadius f L_max x₀ < L_max) :
    szoLipSafeSet L_max f x₀ ⊂ szoSafeSetWithStep ν M f x₀ := by
  refine ssubset_iff_subset_ne.mpr
    ⟨szoLipSafeSet_subset_szoSafeSetWithStep hx₀.mem_szoFeasibleSet hL hM fun i ↦ (hslack i).le,
      fun heq ↦ ?_⟩
  have hl_pos : 0 < szoLipRadius f L_max x₀ := szoLipRadius_pos hx₀ hL
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.1 0
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ x₀ + r • e₀
  have hγ_cont : Continuous γ := by fun_prop
  have hopen : IsOpen {r : ℝ | ∀ i, szoQuadApprox ν (M i) (f i) x₀ (γ r) < 0} := by
    have hset : {r : ℝ | ∀ i, szoQuadApprox ν (M i) (f i) x₀ (γ r) < 0} =
        ⋂ i, {r : ℝ | szoQuadApprox ν (M i) (f i) x₀ (γ r) < 0} := by ext r; simp
    rw [hset]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt ((continuous_szoQuadApprox ν (M i) (f i) x₀).comp hγ_cont) continuous_const
  have hl_mem : szoLipRadius f L_max x₀ ∈
      {r : ℝ | ∀ i, szoQuadApprox ν (M i) (f i) x₀ (γ r) < 0} := by
    intro i
    have hnorm : ‖γ (szoLipRadius f L_max x₀) - x₀‖ = szoLipRadius f L_max x₀ := by
      rw [show γ (szoLipRadius f L_max x₀) - x₀ = szoLipRadius f L_max x₀ • e₀ from
        add_sub_cancel_left _ _, norm_smul, Real.norm_of_nonneg hl_pos.le, he₀, mul_one]
    have hcs := real_inner_le_norm (forwardFDGrad ν (f i) x₀) (γ (szoLipRadius f L_max x₀) - x₀)
    have hstrict := mul_lt_mul_of_pos_right (hslack i) hl_pos
    have h4 := mul_szoLipRadius_le_neg f hL x₀ i
    rw [szoQuadApprox_def, hnorm] at *; nlinarith
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen (szoLipRadius f L_max x₀) hl_mem
  have hr'_dist : dist (szoLipRadius f L_max x₀ + δ / 2) (szoLipRadius f L_max x₀) < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]; linarith
  have hr'_in_quad : γ (szoLipRadius f L_max x₀ + δ / 2) ∈ szoSafeSetWithStep ν M f x₀ :=
    mem_szoSafeSetWithStep_iff.mpr fun i ↦ (hball hr'_dist i).le
  have hr'_not_lip : γ (szoLipRadius f L_max x₀ + δ / 2) ∉ szoLipSafeSet L_max f x₀ := by
    rw [szoLipSafeSet_eq_closedBall_szoLipRadius, mem_closedBall_iff_norm,
      show γ (szoLipRadius f L_max x₀ + δ / 2) - x₀ = (szoLipRadius f L_max x₀ + δ / 2) • e₀ from
        add_sub_cancel_left _ _,
      norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
    linarith
  exact hr'_not_lip (heq ▸ hr'_in_quad)

/-- **Exact-gradient boundary less-conservativeness criterion:** under `HasSmoothnessBounds` and
strict feasibility of $x_0$ in positive dimension, if
$\|\nabla f_i(x_0)\| + 3 M_i l^*(x_0) < L_{\max}$ for all $i$, then
$\mathcal{C}(x_0) \subsetneq \mathcal{S}^\circ(x_0)$. -/
theorem szoLipSafeSet_ssubset_szoBaseSafeSet_of_gradient_lt [NeZero d] [NeZero m]
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {L₀ : ℝ} {L : Fin m → ℝ} {M₀ : ℝ} {M : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx₀ : IsStrictlyFeasible f x₀)
    (hslack : ∀ i, ‖gradient (f i) x₀‖ + 3 * M i * szoLipRadius f (maxLipConst L) x₀ <
      maxLipConst L) :
    szoLipSafeSet (maxLipConst L) f x₀ ⊂ szoBaseSafeSet L M f x₀ := by
  have hLpos : 0 < maxLipConst L := by
    have hl_nn := szoLipRadius_nonneg hx₀.mem_szoFeasibleSet h.maxLipConst_nonneg
    have hM_nn := h.constraint_smooth_nonneg 0
    linarith [hslack 0, norm_nonneg (gradient (f 0) x₀),
      mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * M 0) hl_nn]
  refine szoLipSafeSet_ssubset_szoSafeSetWithStep hx₀ hLpos h.constraint_smooth_nonneg fun i ↦ ?_
  have herr := norm_szoGradError_le h (szoBaseStep_pos hx₀ hLpos) i x₀
  rw [show √(d : ℝ) * M i / 2 * szoBaseStep d f (maxLipConst L) x₀ =
      M i * (√(d : ℝ) * szoBaseStep d f (maxLipConst L) x₀ / 2) by ring,
    sqrt_mul_szoBaseStep_div_two] at herr
  have htri : ‖forwardFDGrad (szoBaseStep d f (maxLipConst L) x₀) (f i) x₀‖ ≤
      ‖gradient (f i) x₀‖ + ‖szoGradError (szoBaseStep d f (maxLipConst L) x₀) (f i) x₀‖ := by
    rw [forwardFDGrad_eq_gradient_add_szoGradError]; exact norm_add_le _ _
  linarith [hslack i]

private lemma norm_fin_one (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| :=
  (sq_eq_sq₀ (norm_nonneg v) (abs_nonneg (v 0))).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]

private lemma inner_fin_one (u v : EuclideanSpace ℝ (Fin 1)) : ⟪u, v⟫ = u 0 * v 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm]

private lemma single_zero_fin_one : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp

private lemma affine_fin_one_smooth :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 - 1) ∧
      (∀ x₁ x₂ : EuclideanSpace ℝ (Fin 1), |(x₁ 0 - 1) - (x₂ 0 - 1)| ≤ 1 * ‖x₁ - x₂‖) ∧
      ∀ x₁ x₂ : EuclideanSpace ℝ (Fin 1),
        ‖gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 - 1) x₁ -
          gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 - 1) x₂‖ ≤ 0 * ‖x₁ - x₂‖ := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 - 1) = fun x ↦ ⟪e, x⟫ + (-1) := by
    ext x; rw [inner_fin_one]; simp [e, sub_eq_add_neg]
  have hd : ∀ x : EuclideanSpace ℝ (Fin 1), HasFDerivAt (fun z ↦ ⟪e, z⟫ + (-1)) (innerSL ℝ e) x :=
    fun x ↦ by simpa using ((innerSL ℝ e).hasFDerivAt (x := x)).add_const (-1 : ℝ)
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1), gradient (fun z ↦ ⟪e, z⟫ + (-1)) x = e := fun x ↦ by
    have hg : HasGradientAt (fun z ↦ ⟪e, z⟫ + (-1)) e x := hd x
    exact hg.gradient
  have hcd : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦ ⟪e, z⟫ + (-1)) := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hd x).differentiableAt, ?_⟩
    rw [show fderiv ℝ (fun z ↦ ⟪e, z⟫ + (-1)) = fun _ ↦ innerSL ℝ e from
      funext fun x ↦ (hd x).fderiv]
    exact continuous_const
  refine ⟨heq ▸ hcd, fun x₁ x₂ ↦ ?_, heq ▸ fun x₁ x₂ ↦ by simp [hgrad]⟩
  rw [norm_fin_one, PiLp.sub_apply, one_mul,
    show (x₁ 0 - 1) - (x₂ 0 - 1) = x₁ 0 - x₂ 0 by ring]

/-- **Sharpness of strict Lipschitz slack:** for $f_1(x) = x - 1$ on $\mathbb{R}^1$ with tight
Lipschitz constant $L_1 = 1 = \|\nabla f_1(x_0)\|$ and $M_1 = 1 > 0$, `HasSmoothnessBounds` holds,
yet $\mathcal{C}(x_0) \not\subseteq \mathcal{S}^\circ(x_0)$ for every strictly feasible $x_0$. -/
theorem not_szoLipSafeSet_subset_szoBaseSafeSet_tight_lip :
    HasSmoothnessBounds (fun _ ↦ 0) ![fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 - 1] 0 ![1] 0 ![1] ∧
      ∀ x₀ : EuclideanSpace ℝ (Fin 1), IsStrictlyFeasible ![fun x ↦ x 0 - 1] x₀ →
        ¬ (szoLipSafeSet (maxLipConst ![1]) ![fun x ↦ x 0 - 1] x₀ ⊆
          szoBaseSafeSet ![1] ![1] ![fun x ↦ x 0 - 1] x₀) := by
  set f₁ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := ![fun x ↦ x 0 - 1]
  obtain ⟨hcd, hlip, hgrad0⟩ := affine_fin_one_smooth
  have hsmooth : HasSmoothnessBounds (fun _ ↦ 0) f₁ 0 ![1] 0 ![1] := by
    rw [hasSmoothnessBounds_iff]
    refine ⟨contDiff_const, fun _ _ ↦ by simp, fun _ _ ↦ by simp [gradient_const_eq_zero],
      fun i ↦ ?_⟩
    obtain rfl := Subsingleton.elim i 0
    exact ⟨hcd, hlip, fun x₁ x₂ ↦ (hgrad0 x₁ x₂).trans (by simp)⟩
  refine ⟨hsmooth, fun x₀ hx₀ hsub ↦ ?_⟩
  have hx₀_lt : x₀ 0 < 1 := by simpa [f₁] using isStrictlyFeasible_iff.mp hx₀ 0
  have hLmax : maxLipConst (![1] : Fin 1 → ℝ) = 1 := by rw [maxLipConst_def]; simp
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hb_lip : b ∈ szoLipSafeSet (maxLipConst ![1]) f₁ x₀ := by
    rw [mem_szoLipSafeSet_iff, hLmax]
    intro i; obtain rfl := Subsingleton.elim i 0
    rw [norm_fin_one]
    simp only [PiLp.sub_apply, b, f₁, Matrix.cons_val_zero, div_one]
    rw [abs_of_pos (by linarith)]; linarith
  have hb_safe := mem_szoBaseSafeSet_iff.mp (hsub hb_lip) 0
  have hl : szoLipRadius f₁ 1 x₀ = 1 - x₀ 0 := by
    rw [szoLipRadius_def]; simp [f₁, sub_eq_add_neg, add_comm]
  set ν := szoBaseStep 1 f₁ 1 x₀
  have hν_ne : ν ≠ 0 := by
    rw [show ν = szoBaseStep 1 f₁ 1 x₀ from rfl, szoBaseStep_def, hl]; norm_num; linarith
  have hfd : forwardFDGrad ν (f₁ 0) x₀ 0 = 1 := by
    rw [forwardFDGrad_apply_single]
    simp only [f₁, Matrix.cons_val_zero, PiLp.add_apply, PiLp.smul_apply, single_zero_fin_one,
      smul_eq_mul, mul_one]
    rw [show x₀ 0 + ν - 1 - (x₀ 0 - 1) = ν by ring, div_self hν_ne]
  rw [hLmax, szoQuadApprox_def, inner_fin_one, norm_fin_one, hfd] at hb_safe
  simp only [f₁, Matrix.cons_val_zero, PiLp.sub_apply, b, sq_abs] at hb_safe
  nlinarith [sq_pos_of_pos (sub_pos.mpr hx₀_lt)]

/-- **Sharpness of strict smoothness upper bound ($M_i > M_{i,\mathrm{inf}}$):** for
$f_1(x) = x - 1$ on $\mathbb{R}^1$ with $L_1 = 1$ and $M_1 = 0 = M_{1,\mathrm{inf}}$, $x_0 = 0$ is
strictly feasible, yet $1 \in \mathcal{S}^\circ(0)$ is not strictly feasible. -/
theorem not_isStrictlyFeasible_of_zero_smooth_witness :
    HasSmoothnessBounds (fun _ ↦ 0) ![fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 - 1] 0 ![1] 0 ![0] ∧
      IsStrictlyFeasible ![fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 - 1] 0 ∧
      infSmoothConstOn (szoFeasibleSet ![fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 - 1])
        (![fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 - 1] 0) = 0 ∧
      ∃ x ∈ szoBaseSafeSet ![1] ![0] ![fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 - 1] 0,
        ¬ IsStrictlyFeasible ![fun x ↦ x 0 - 1] x := by
  set f₁ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := ![fun x ↦ x 0 - 1]
  obtain ⟨hcd, hlip, hgrad0⟩ := affine_fin_one_smooth
  have hsmooth : HasSmoothnessBounds (fun _ ↦ 0) f₁ 0 ![1] 0 ![0] := by
    rw [hasSmoothnessBounds_iff]
    refine ⟨contDiff_const, fun _ _ ↦ by simp, fun _ _ ↦ by simp [gradient_const_eq_zero],
      fun i ↦ ?_⟩
    obtain rfl := Subsingleton.elim i 0; exact ⟨hcd, hlip, hgrad0⟩
  have hx₀ : IsStrictlyFeasible f₁ 0 := by
    rw [isStrictlyFeasible_iff]; intro i; obtain rfl := Subsingleton.elim i 0; simp [f₁]
  have hinf : infSmoothConstOn (szoFeasibleSet f₁) (f₁ 0) = 0 :=
    le_antisymm (hsmooth.infSmoothConstOn_le hx₀ 0).2 (hsmooth.infSmoothConstOn_le hx₀ 0).1
  refine ⟨hsmooth, hx₀, hinf, WithLp.toLp 2 ![1], ?_, ?_⟩
  · rw [mem_szoBaseSafeSet_iff]
    intro i; obtain rfl := Subsingleton.elim i 0
    have hLmax : maxLipConst (![1] : Fin 1 → ℝ) = 1 := by rw [maxLipConst_def]; simp
    have hν : szoBaseStep 1 f₁ 1 0 = 2 := by rw [szoBaseStep_def, szoLipRadius_def]; simp [f₁]
    rw [hLmax, hν, szoQuadApprox_def, inner_fin_one, norm_fin_one, forwardFDGrad_apply_single]
    simp [f₁]
  · rw [isStrictlyFeasible_iff]; intro hall; have h0 := hall 0; simp [f₁] at h0

/-- **Sharpness of upper-bounding $L_{i,\mathrm{inf}}$ and $M_{i,\mathrm{inf}}$:** on the convex
quadratic $f_1(x) = x^2 - 1$ ($\Omega = [-1, 1]$, $L_{1,\mathrm{inf}} = M_{1,\mathrm{inf}} = 2$) at
$x_0 = 0$, underestimating either $L_1 = 1 / 100$ or $M_1 = 1 / 10$ violates
$\mathcal{S}^\circ(0) \subseteq \Omega$. -/
theorem not_szoBaseSafeSet_subset_szoFeasibleSet_of_underestimated_constants :
    IsStrictlyFeasible ![fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2 - 1] 0 ∧
      ¬ (szoBaseSafeSet ![1 / 100] ![3] ![fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2 - 1] 0 ⊆
        szoFeasibleSet ![fun x ↦ (x 0) ^ 2 - 1]) ∧
      ¬ (szoBaseSafeSet ![3] ![1 / 10] ![fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2 - 1] 0 ⊆
        szoFeasibleSet ![fun x ↦ (x 0) ^ 2 - 1]) := by
  set f₁ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := ![fun x ↦ (x 0) ^ 2 - 1]
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-2]
  have hy_not_feas : y ∉ szoFeasibleSet f₁ := fun h ↦ by
    have h0 := mem_szoFeasibleSet_iff.mp h 0; simp [f₁, y] at h0
  refine ⟨by rw [isStrictlyFeasible_iff]; intro i; obtain rfl := Subsingleton.elim i 0; simp [f₁],
    fun hsub ↦ hy_not_feas (hsub ?_), fun hsub ↦ hy_not_feas (hsub ?_)⟩
  · rw [mem_szoBaseSafeSet_iff]
    intro i; obtain rfl := Subsingleton.elim i 0
    have hLmax : maxLipConst (![1 / 100] : Fin 1 → ℝ) = 1 / 100 := by rw [maxLipConst_def]; simp
    have hν : szoBaseStep 1 f₁ (1 / 100) 0 = 200 := by
      rw [szoBaseStep_def, szoLipRadius_def]; simp [f₁]; norm_num
    rw [hLmax, hν, szoQuadApprox_def, inner_fin_one, norm_fin_one, forwardFDGrad_apply_single]
    simp [f₁, y]; norm_num
  · rw [mem_szoBaseSafeSet_iff]
    intro i; obtain rfl := Subsingleton.elim i 0
    have hLmax : maxLipConst (![3] : Fin 1 → ℝ) = 3 := by rw [maxLipConst_def]; simp
    have hν : szoBaseStep 1 f₁ 3 0 = 2 / 3 := by
      rw [szoBaseStep_def, szoLipRadius_def]; simp [f₁]; norm_num
    rw [hLmax, hν, szoQuadApprox_def, inner_fin_one, norm_fin_one, forwardFDGrad_apply_single]
    simp [f₁, y]; norm_num

end LipComparisonAndSharpness

/-! ### 5. One-dimensional boundary-conservativeness benchmark -/

section Example1Benchmark

/-- Linear objective $f_0(x) = 3 x^{(1)}$ of the 1D boundary-conservativeness benchmark. -/
def szoExample1Obj (x : EuclideanSpace ℝ (Fin 1)) : ℝ := 3 * x 0

theorem szoExample1Obj_def (x : EuclideanSpace ℝ (Fin 1)) : szoExample1Obj x = 3 * x 0 := rfl

@[simp, grind =] theorem szoExample1Obj_zero : szoExample1Obj 0 = 0 := by simp [szoExample1Obj_def]

/-- Quadratic constraint $f_1(x) = (x^{(1)})^2 - x^{(1)} - \frac{3}{4}$ on $\mathbb{R}^1$. -/
def szoExample1Constraint : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ :=
  ![fun x ↦ (x 0) ^ 2 - x 0 - 3 / 4]

theorem szoExample1Constraint_def :
    szoExample1Constraint = ![fun x ↦ (x 0) ^ 2 - x 0 - 3 / 4] := rfl

@[simp, grind =] theorem szoExample1Constraint_zero (x : EuclideanSpace ℝ (Fin 1)) :
    szoExample1Constraint 0 x = (x 0) ^ 2 - x 0 - 3 / 4 := rfl

/-- Initial strictly feasible point $x_0 = 1.49$ near the upper boundary $1.5$. -/
def szoExample1Init : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![149 / 100]

theorem szoExample1Init_def : szoExample1Init = WithLp.toLp 2 ![149 / 100] := rfl

@[simp, grind =] theorem szoExample1Init_zero : szoExample1Init 0 = 149 / 100 := rfl

/-- Prescribed Lipschitz constant $L_1 = L_{\max} = 3.01$ for the 1D benchmark. -/
def szoExample1Lip : Fin 1 → ℝ := ![301 / 100]

theorem szoExample1Lip_def : szoExample1Lip = ![301 / 100] := rfl

@[simp, grind =] theorem maxLipConst_szoExample1Lip : maxLipConst szoExample1Lip = 301 / 100 := by
  rw [maxLipConst_def, szoExample1Lip_def]; simp

/-- Prescribed smoothness constant $M_1 = 3$ for the 1D benchmark. -/
def szoExample1Smooth : Fin 1 → ℝ := ![3]

theorem szoExample1Smooth_def : szoExample1Smooth = ![3] := rfl

@[simp, grind =] theorem szoExample1Smooth_zero : szoExample1Smooth 0 = 3 := rfl

/-- Exact interval characterization $x \in \Omega \iff x^{(1)} \in [-\frac{1}{2}, \frac{3}{2}]$. -/
theorem mem_szoFeasibleSet_szoExample1Constraint_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ szoFeasibleSet szoExample1Constraint ↔ x 0 ∈ Icc (-1 / 2 : ℝ) (3 / 2) := by
  rw [mem_szoFeasibleSet_iff, mem_Icc]
  have hfac : (x 0) ^ 2 - x 0 - 3 / 4 = (x 0 + 1 / 2) * (x 0 - 3 / 2) := by ring
  constructor
  · intro h
    have h0 := h 0
    rw [szoExample1Constraint_zero, hfac] at h0
    constructor <;> by_contra! hlt <;> nlinarith
  · rintro ⟨hlo, hhi⟩ i
    obtain rfl := Subsingleton.elim i 0
    rw [szoExample1Constraint_zero, hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

/-- Strict feasibility of $x_0 = 1.49$ ($f_1(1.49) = -199 / 10000 < 0$). -/
theorem isStrictlyFeasible_szoExample1Init :
    IsStrictlyFeasible szoExample1Constraint szoExample1Init := by
  rw [isStrictlyFeasible_iff]; intro i; obtain rfl := Subsingleton.elim i 0; norm_num

/-- Exact Lipschitz radius $l^*(x_0) = \frac{199}{30100}$ at $x_0 = 1.49$. -/
theorem szoLipRadius_szoExample1 :
    szoLipRadius szoExample1Constraint (maxLipConst szoExample1Lip) szoExample1Init =
      199 / 30100 := by
  rw [szoLipRadius_def, maxLipConst_szoExample1Lip]; simp; norm_num

/-- Exact base finite-difference step $\nu^*(x_0) = \frac{199}{15050}$ at $x_0 = 1.49$. -/
theorem szoBaseStep_szoExample1 :
    szoBaseStep 1 szoExample1Constraint (maxLipConst szoExample1Lip) szoExample1Init =
      199 / 15050 := by
  rw [szoBaseStep_def, szoLipRadius_szoExample1]; norm_num

/-- Exact forward finite-difference gradient $\nabla^{\nu^*} f_1(1.49) = \frac{14999}{7525}$. -/
theorem forwardFDGrad_szoExample1 :
    forwardFDGrad (szoBaseStep 1 szoExample1Constraint (maxLipConst szoExample1Lip) szoExample1Init)
      (szoExample1Constraint 0) szoExample1Init 0 = 14999 / 7525 := by
  rw [szoBaseStep_szoExample1, forwardFDGrad_apply_single]; simp; norm_num

/-- Exact closed-form interval of $\mathcal{C}(x_0)$ at $x_0 = 1.49$:
$x \in \mathcal{C}(x_0) \iff x^{(1)} \in [\frac{893}{602}, \frac{11262}{7525}]$. -/
theorem mem_szoLipSafeSet_szoExample1_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ szoLipSafeSet (maxLipConst szoExample1Lip) szoExample1Constraint szoExample1Init ↔
      x 0 ∈ Icc (893 / 602 : ℝ) (11262 / 7525) := by
  rw [szoLipSafeSet_eq_closedBall_szoLipRadius, mem_closedBall_iff_norm, norm_fin_one,
    szoLipRadius_szoExample1, PiLp.sub_apply, szoExample1Init_zero, abs_le, mem_Icc]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma szoQuadApprox_szoExample1_eq (x : EuclideanSpace ℝ (Fin 1)) :
    szoQuadApprox
      (szoBaseStep 1 szoExample1Constraint (maxLipConst szoExample1Lip) szoExample1Init)
      (szoExample1Smooth 0) (szoExample1Constraint 0) szoExample1Init x =
      -199 / 10000 + 14999 / 7525 * (x 0 - 149 / 100) + 6 * (x 0 - 149 / 100) ^ 2 := by
  rw [szoQuadApprox_def, inner_fin_one, norm_fin_one, forwardFDGrad_szoExample1,
    szoExample1Smooth_zero]
  simp only [szoExample1Constraint_zero, szoExample1Init_zero, PiLp.sub_apply, sq_abs]; ring

/-- Wide rational inner bound $[1.15, 1.4997] \subseteq \mathcal{S}^\circ(x_0)$ at $x_0 = 1.49$. -/
theorem Icc_subset_szoBaseSafeSet_szoExample1 {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x 0 ∈ Icc (115 / 100 : ℝ) (14997 / 10000)) :
    x ∈ szoBaseSafeSet szoExample1Lip szoExample1Smooth szoExample1Constraint szoExample1Init := by
  rw [mem_Icc] at hx
  rw [mem_szoBaseSafeSet_iff]
  intro i; obtain rfl := Subsingleton.elim i 0
  rw [szoQuadApprox_szoExample1_eq]
  have hprod : (x 0 - 115 / 100) * (x 0 - 14997 / 10000) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  nlinarith

/-- Feasibility $\mathcal{S}^\circ(x_0) \subseteq \Omega$ for the 1D benchmark at $x_0 = 1.49$. -/
theorem szoBaseSafeSet_szoExample1_subset_szoFeasibleSet :
    szoBaseSafeSet szoExample1Lip szoExample1Smooth szoExample1Constraint szoExample1Init ⊆
      szoFeasibleSet szoExample1Constraint := by
  intro x hx
  have hquad := mem_szoBaseSafeSet_iff.mp hx 0
  rw [szoQuadApprox_szoExample1_eq] at hquad
  rw [mem_szoFeasibleSet_szoExample1Constraint_iff, mem_Icc]
  constructor <;> by_contra! hlt <;> nlinarith [sq_nonneg (x 0 - 149 / 100)]

/-- **Strict inclusion $\mathcal{C}(x_0) \subsetneq \mathcal{S}^\circ(x_0)$** for the 1D
boundary-conservativeness benchmark at $x_0 = 1.49$. -/
theorem szoLipSafeSet_ssubset_szoBaseSafeSet_szoExample1 :
    szoLipSafeSet (maxLipConst szoExample1Lip) szoExample1Constraint szoExample1Init ⊂
      szoBaseSafeSet szoExample1Lip szoExample1Smooth szoExample1Constraint szoExample1Init := by
  refine szoLipSafeSet_ssubset_szoSafeSetWithStep isStrictlyFeasible_szoExample1Init ?_ ?_ ?_
  · rw [maxLipConst_szoExample1Lip]; norm_num
  · intro i; obtain rfl := Subsingleton.elim i 0; norm_num
  · intro i; obtain rfl := Subsingleton.elim i 0
    rw [norm_fin_one, forwardFDGrad_szoExample1, szoLipRadius_szoExample1,
      maxLipConst_szoExample1Lip, szoExample1Smooth_zero]
    norm_num

/-- Endpoint rounding check on the 1D benchmark: $1.4998 \notin \mathcal{S}^\circ(1.49)$, while
$1.149 \in \mathcal{S}^\circ(1.49)$. -/
theorem szoBaseSafeSet_szoExample1_endpoint_checks :
    WithLp.toLp 2 ![14998 / 10000] ∉
        szoBaseSafeSet szoExample1Lip szoExample1Smooth szoExample1Constraint szoExample1Init ∧
      WithLp.toLp 2 ![1149 / 1000] ∈
        szoBaseSafeSet szoExample1Lip szoExample1Smooth szoExample1Constraint szoExample1Init := by
  constructor
  · intro hmem
    have h0 := mem_szoBaseSafeSet_iff.mp hmem 0
    rw [szoQuadApprox_szoExample1_eq] at h0; norm_num at h0
  · rw [mem_szoBaseSafeSet_iff]
    intro i; obtain rfl := Subsingleton.elim i 0
    rw [szoQuadApprox_szoExample1_eq]; norm_num

end Example1Benchmark

end Papers.arxiv_2211_02645

end
