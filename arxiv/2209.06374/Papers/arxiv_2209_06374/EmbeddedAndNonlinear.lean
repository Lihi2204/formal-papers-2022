module

public import Papers.arxiv_2209_06374.KoopmanDynamics
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Linear Embedded Semi-Conjugacy (Algorithms 3 and 4) and Nonlinear Conjugacy (Algorithms 4 and 5)

Formalization of Sections 3.2 and 3.3 of William T. Redman, Maria Fonoberova,
Ryan Mohr, Ioannis G. Kevrekidis, and Igor Mezić,
*"Algorithmic (Semi-)Conjugacy via Koopman Operator Theory"* (`arXiv:2209.06374v1`):

1. **Algorithms 3 and 4 and linear embedded semi-conjugacy** (Section 3.2): definitions
   `algo3Step` and `algo4Step` for an arbitrary oracle $g = \nabla f$, the surjective non-injective
   linear projection `semiconj34LinearMap` ($\xi = -x_1 + 2x_2$), smooth and canonical topological
   semi-conjugacies (`isSmoothSemiconj_algo3_algo4`, `isTopologicalSemiconj_algo3_algo4`),
   $k$-step trajectory semi-conjugacy, Koopman eigenvalue inclusion
   (`hasEigenvalue_koopmanOp_algo4_imp_algo3`), the quadratic benchmark $f(x) = x^2$ (closed-form
   iterates, global asymptotic stability of Algorithm 4 at $0$, absence of nontrivial continuous
   Koopman eigenfunctions of Algorithm 4 with $|\lambda| > 1$ contrasting with Algorithm 3's
   linear eigenfunction $5x_1 - 3x_2$ at $\lambda_2 = 2$), the non-convex benchmark
   $f(x) = -\cos(x)$ where Algorithm 3 retains the $\lambda_2 = 2$ growing mode inside
   $\ker(-x_1 + 2x_2)$, and the Section 2.3 fixed-point converse counterexample
   (`erratum_algo3_algo4_fixedPt_converse`).
2. **Algorithms 4 and 5 and nonlinear invertible conjugacy** (Section 3.3): definition `algo5Step`
   ($x^{k+1} = x^k \exp(-\frac{1}{5} g(\log x^k))$) on $(0, \infty)$,
   its restriction `algo5StepPos`, the diffeomorphism and homeomorphism `expPosEquiv` /
   `expPosHomeomorph : ℝ ≃ₜ Set.Ioi (0 : ℝ)` given by $x = \exp(\xi)$ and $\xi = \log(x)$
   (`contDiff_exp`, `contDiffOn_log_Ioi`), exact algebraic and topological conjugacies
   (`isDynamicalConj_algo4_algo5Pos`, `isTopologicalConjugacy_algo4_algo5Pos`,
   `isTopologicallyConjugate_algo4_algo5Pos`), $k$-step trajectory conjugacy, Koopman eigenvalue
   bijection (`hasEigenvalue_koopmanOp_algo4_iff_algo5Pos`), quadratic monomial eigenfunctions
   $x \mapsto (\log x)^k$ with eigenvalues $(3/5)^k$, and global convergence of Algorithm 5 on
   $(0, \infty)$ to $x^* = 1$ for $f(x) = x^2$ (`tendsto_algo5Pos_quad_one`).

## Main declarations

- `algo3Step`, `algo4Step`, `semiconj34LinearMap`, `semiconj34ContinuousLinearMap`,
  `semiconj_semiconj34_algo3_algo4`, `isSmoothSemiconj_algo3_algo4`,
  `isTopologicalSemiconj_algo3_algo4`, `iterate_semiconj34_algo3_algo4`,
  `hasEigenvalue_koopmanOp_algo4_imp_algo3`
- `isKoopmanEigenpair_algo4_quad`, `isKoopmanEigenpair_algo3_quad_decay`,
  `isKoopmanEigenpair_algo3_quad_growth`, `iterate_algo3_quad_eq`,
  `iterate_algo4_quad_eq`, `tendsto_algo4_quad_zero`, `isAsymptoticallyStableOn_algo4_quad`,
  `eq_zero_of_continuous_koopmanEigen_algo4_quad`,
  `iterate_algo3_sin_growing_mode`, `semiconj34_iterate_algo3_sin_growing_mode`,
  `erratum_algo3_algo4_fixedPt_converse`
- `algo5Step`, `algo5StepPos`, `expPosEquiv`, `expPosHomeomorph`, `contDiff_exp`,
  `contDiffOn_log_Ioi`, `algo5Step_exp`, `log_algo5Step`,
  `isDynamicalConj_algo4_algo5Pos`, `isTopologicalConjugacy_algo4_algo5Pos`,
  `isTopologicallyConjugate_algo4_algo5Pos`, `iterate_algo5Step_exp`,
  `hasEigenvalue_koopmanOp_algo4_iff_algo5Pos`, `isKoopmanEigenpair_algo5Pos_quad_pow`,
  `tendsto_algo5Pos_quad_one`

## Source correspondence

- : `algo3Step`
- : `algo4Step`
- : `semiconj34LinearMap`,
  `semiconj_semiconj34_algo3_algo4`, `isSmoothSemiconj_algo3_algo4`,
  `isTopologicalSemiconj_algo3_algo4`
- Quadratic spectrum and stability comparison for Algorithms 3 and 4 (Section 3.2, p. 4):
  `isKoopmanEigenpair_algo4_quad`, `isKoopmanEigenpair_algo3_quad_decay`,
  `isKoopmanEigenpair_algo3_quad_growth`, `iterate_algo3_quad_eq`,
  `iterate_algo4_quad_eq`, `tendsto_algo4_quad_zero`, `isAsymptoticallyStableOn_algo4_quad`,
  `eq_zero_of_continuous_koopmanEigen_algo4_quad`
- Non-convex objective $f(x) = -\cos(x)$ growing mode in $\ker(h)$ (Section 3.2, Fig. 3 right):
  `iterate_algo3_sin_growing_mode`, `semiconj34_iterate_algo3_sin_growing_mode`
- Section 2.3 fixed-point converse counterexample: `erratum_algo3_algo4_fixedPt_converse`
-  and Equation (10) (Section 3.3, p. 5): `algo5Step`, `algo5StepPos`,
  `expPosEquiv`, `expPosHomeomorph`, `contDiff_exp`, `contDiffOn_log_Ioi`, `algo5Step_exp`,
  `log_algo5Step`, `isDynamicalConj_algo4_algo5Pos`, `isTopologicalConjugacy_algo4_algo5Pos`,
  `isTopologicallyConjugate_algo4_algo5Pos`, `hasEigenvalue_koopmanOp_iff_of_conj`,
  `isKoopmanEigenpair_algo5Pos_quad_pow`, `tendsto_algo5Pos_quad_one`

## Formalization Notes

`erratum_algo3_algo4_fixedPt_converse` formalizes the counterexample to the Section 2.3 converse
claim ($h(x^*) \in \mathrm{Fix}(S) \implies x^* \in \mathrm{Fix}(T)$ for general semi-conjugacies):
with $f(x) = x^2$, $h(2, 1) = 0$ is a fixed point of Algorithm 4 while $(2, 1)$ is not a fixed
point of Algorithm 3.
-/

@[expose] public section

open Filter Function Set Topology

namespace Papers.arxiv_2209_06374

/-! ### 1. Linear Embedded Semi-Conjugacy (Algorithms 3 and 4) -/

section Algo3And4

/-- One iteration of Algorithm 3 with gradient oracle $g = \nabla f$:
$(x_1, x_2) \mapsto (3x_1 - 2x_2 + \frac{1}{5} g(-x_1 + 2x_2),\, x_1)$. -/
noncomputable def algo3Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (x : E × E) : E × E :=
  ((3 : ℝ) • x.1 - (2 : ℝ) • x.2 + (1 / 5 : ℝ) • g (-x.1 + (2 : ℝ) • x.2), x.1)

/-- One iteration of Algorithm 4 with gradient oracle $g = \nabla f$:
$\xi \mapsto \xi - \frac{1}{5} g(\xi)$. -/
noncomputable def algo4Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (ξ : E) : E :=
  ξ - (1 / 5 : ℝ) • g ξ

/-- Linear embedded projection from Algorithm 3
states to Algorithm 4 states: $\xi = -x_1 + 2x_2$. -/
def semiconj34LinearMap (E : Type*) [AddCommGroup E] [Module ℝ E] : (E × E) →ₗ[ℝ] E where
  toFun x := -x.1 + (2 : ℝ) • x.2
  map_add' x y := by
    dsimp only [Prod.fst_add, Prod.snd_add]; module
  map_smul' r x := by
    dsimp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]; module

@[simp]
theorem semiconj34LinearMap_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E × E) :
    semiconj34LinearMap E x = -x.1 + (2 : ℝ) • x.2 := rfl

/-- `semiconj34LinearMap E` is surjective onto $E$. -/
theorem surjective_semiconj34LinearMap (E : Type*) [AddCommGroup E] [Module ℝ E] :
    Function.Surjective (semiconj34LinearMap E) := by
  intro ξ
  refine ⟨(-ξ, 0), ?_⟩
  simp

/-- `semiconj34LinearMap E` is not injective whenever $E$ is nontrivial. -/
theorem not_injective_semiconj34LinearMap (E : Type*)
    [AddCommGroup E] [Module ℝ E] [Nontrivial E] :
    ¬ Function.Injective (semiconj34LinearMap E) := by
  intro hinj
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have heq : semiconj34LinearMap E ((2 : ℝ) • e, e) = semiconj34LinearMap E (0, 0) := by
    simp only [semiconj34LinearMap_apply, neg_zero, smul_zero, add_zero]
    module
  have hp := hinj heq
  exact he (congrArg Prod.snd hp)

/-- Continuous linear map on $\mathbb{R} \times \mathbb{R} \to \mathbb{R}$ realizing the
semi-conjugacy between Algorithms 3 and 4. -/
noncomputable def semiconj34ContinuousLinearMap : (ℝ × ℝ) →L[ℝ] ℝ :=
  (semiconj34LinearMap ℝ).toContinuousLinearMap

/-- For every oracle $g : E \to E$, `semiconj34LinearMap E` semi-conjugates `algo3Step g` to
`algo4Step g`. -/
theorem semiconj_semiconj34_algo3_algo4 {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E → E) :
    Function.Semiconj (semiconj34LinearMap E) (algo3Step g) (algo4Step g) := by
  intro x
  dsimp only [semiconj34LinearMap_apply, algo3Step, algo4Step]
  module

/-- Algorithms 3 and 4 are smoothly semi-conjugate on $\mathbb{R} \times \mathbb{R} \to \mathbb{R}$
for every oracle $g : \mathbb{R} \to \mathbb{R}$. -/
theorem isSmoothSemiconj_algo3_algo4 (g : ℝ → ℝ) :
    IsSmoothSemiconj semiconj34ContinuousLinearMap (algo3Step g) (algo4Step g) :=
  ⟨semiconj34ContinuousLinearMap.contDiff, fun x ↦ semiconj_semiconj34_algo3_algo4 g x⟩

/-- Algorithms 3 and 4 satisfy canonical `Dynamics.IsTopologicalSemiconj` via
`semiconj34ContinuousLinearMap` for every oracle $g : \mathbb{R} \to \mathbb{R}$. -/
theorem isTopologicalSemiconj_algo3_algo4 (g : ℝ → ℝ) :
    Dynamics.IsTopologicalSemiconj semiconj34ContinuousLinearMap (algo3Step g) (algo4Step g) :=
  (isSmoothSemiconj_algo3_algo4 g).isTopologicalSemiconj (surjective_semiconj34LinearMap ℝ)

/-- Along any $k \in \mathbb{N}$ iterations, the trajectories of Algorithms 3 and 4 satisfy
$-x_1^k + 2x_2^k = \xi^k$. -/
theorem iterate_semiconj34_algo3_algo4 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (k : ℕ) (x₀ : E × E) :
    semiconj34LinearMap E ((algo3Step g)^[k] x₀) =
      (algo4Step g)^[k] (semiconj34LinearMap E x₀) :=
  (semiconj_semiconj34_algo3_algo4 g).iterate_right k x₀

/-- Every Koopman eigenvalue of Algorithm 4 is a Koopman eigenvalue of Algorithm 3. -/
theorem hasEigenvalue_koopmanOp_algo4_imp_algo3 (𝕜 : Type*) {E : Type*}
    [CommRing 𝕜] [AddCommGroup E] [Module ℝ E] (g : E → E) {lam : 𝕜}
    (hlam : Module.End.HasEigenvalue (koopmanOp 𝕜 (V := 𝕜) (algo4Step g)) lam) :
    Module.End.HasEigenvalue (koopmanOp 𝕜 (V := 𝕜) (algo3Step g)) lam :=
  hasEigenvalue_koopmanOp_of_semiconj (semiconj_semiconj34_algo3_algo4 g)
    (surjective_semiconj34LinearMap E) hlam

/-! #### Quadratic Objective $f(x) = x^2$: Decaying vs. Growing Eigenmodes -/

/-- For $f(x) = x^2$ ($\nabla f(x) = 2x$), the identity observable $\xi \mapsto \xi$ is a Koopman
eigenfunction of Algorithm 4 with decaying eigenvalue $\lambda_1 = \frac{3}{5}$
($|\lambda_1| < 1$). -/
theorem isKoopmanEigenpair_algo4_quad :
    IsKoopmanEigenpair (algo4Step (fun x : ℝ ↦ 2 * x)) (3 / 5 : ℝ) (fun ξ : ℝ ↦ ξ) := by
  refine ⟨fun h ↦ one_ne_zero (congrFun h 1), fun ξ ↦ ?_⟩
  dsimp only [algo4Step, smul_eq_mul]
  ring

/-- Pulled-back Koopman eigenfunction $\psi_1(x_1, x_2) = -x_1 + 2x_2$ of Algorithm 3 for
$f(x) = x^2$ with decaying eigenvalue $\lambda_1 = \frac{3}{5}$. -/
theorem isKoopmanEigenpair_algo3_quad_decay :
    IsKoopmanEigenpair (algo3Step (fun x : ℝ ↦ 2 * x)) (3 / 5 : ℝ)
      (fun x : ℝ × ℝ ↦ -x.1 + 2 * x.2) :=
  isKoopmanEigenpair_algo4_quad.comp_of_semiconj
    (semiconj_semiconj34_algo3_algo4 (fun x : ℝ ↦ 2 * x))
    (surjective_semiconj34LinearMap ℝ)

/-- Second Koopman eigenfunction $\psi_2(x_1, x_2) = 5x_1 - 3x_2$ of Algorithm 3 for
$f(x) = x^2$, corresponding to the exponentially growing mode with eigenvalue $\lambda_2 = 2$
($|\lambda_2| > 1$) absent from Algorithm 4. -/
theorem isKoopmanEigenpair_algo3_quad_growth :
    IsKoopmanEigenpair (algo3Step (fun x : ℝ ↦ 2 * x)) (2 : ℝ)
      (fun x : ℝ × ℝ ↦ 5 * x.1 - 3 * x.2) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · intro h
    have h1 := congrFun h (1, 0)
    norm_num at h1
  · dsimp only [algo3Step, smul_eq_mul]
    ring

/-- Closed-form $k$-step trajectory of Algorithm 3 for $f(x) = x^2$, decomposing into the
decaying mode $(3/5)^k(-x_1^0 + 2x_2^0)$ and the growing mode $2^k(5x_1^0 - 3x_2^0)$. -/
theorem iterate_algo3_quad_eq (k : ℕ) (x₀ : ℝ × ℝ) :
    (algo3Step (fun x : ℝ ↦ 2 * x))^[k] x₀ =
      (((3 : ℝ) * ((3 / 5 : ℝ) ^ k * (-x₀.1 + 2 * x₀.2)) +
          2 * ((2 : ℝ) ^ k * (5 * x₀.1 - 3 * x₀.2))) / 7,
        ((5 : ℝ) * ((3 / 5 : ℝ) ^ k * (-x₀.1 + 2 * x₀.2)) +
          (2 : ℝ) ^ k * (5 * x₀.1 - 3 * x₀.2)) / 7) := by
  have h1 := isKoopmanEigenpair_algo3_quad_decay.iterate_apply k x₀
  have h2 := isKoopmanEigenpair_algo3_quad_growth.iterate_apply k x₀
  ext <;> linarith

/-- Closed-form $k$-step trajectory of Algorithm 4 for $f(x) = x^2$:
$\xi^k = (3/5)^k \xi_0$. -/
theorem iterate_algo4_quad_eq (k : ℕ) (ξ₀ : ℝ) :
    (algo4Step (fun x : ℝ ↦ 2 * x))^[k] ξ₀ = (3 / 5 : ℝ) ^ k * ξ₀ := by
  induction k generalizing ξ₀ with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply, ih]
    dsimp only [algo4Step, smul_eq_mul]
    ring

/-- For $f(x) = x^2$, every trajectory of Algorithm 4 converges to $0$ as $k \to \infty$. -/
theorem tendsto_algo4_quad_zero (ξ₀ : ℝ) :
    Tendsto (fun k ↦ (algo4Step (fun x : ℝ ↦ 2 * x))^[k] ξ₀) atTop (nhds 0) := by
  simp_rw [iterate_algo4_quad_eq]
  have hpow : Tendsto (fun k : ℕ ↦ (3 / 5 : ℝ) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
  simpa only [zero_mul] using hpow.mul_const ξ₀

/-- For $f(x) = x^2$, $0$ is globally asymptotically stable on $\mathbb{R}$ under Algorithm 4. -/
theorem isAsymptoticallyStableOn_algo4_quad :
    IsAsymptoticallyStableOn (algo4Step (fun x : ℝ ↦ 2 * x)) Set.univ 0 := by
  refine ⟨?_, fun ξ₀ _ ↦ tendsto_algo4_quad_zero ξ₀⟩
  dsimp only [Function.IsFixedPt, algo4Step, smul_eq_mul]
  norm_num

/-- Algorithm 4 for $f(x) = x^2$ admits no nontrivial continuous complex Koopman eigenfunction
with eigenvalue $|\lambda| > 1$, contrasting with Algorithm 3's linear continuous eigenfunction
$5x_1 - 3x_2$ at $\lambda_2 = 2$. -/
theorem eq_zero_of_continuous_koopmanEigen_algo4_quad {lam : ℂ} (hlam : 1 < ‖lam‖)
    {φ : ℝ → ℂ} (hcont : Continuous φ)
    (heig : ∀ ξ : ℝ, φ (algo4Step (fun x : ℝ ↦ 2 * x) ξ) = lam * φ ξ) :
    φ = 0 := by
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    norm_num at hlam
  have hinv_norm : ‖lam⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hlam
  have hiter (k : ℕ) (ξ : ℝ) : φ ((3 / 5 : ℝ) ^ k * ξ) = lam ^ k * φ ξ := by
    induction k generalizing ξ with
    | zero => simp
    | succ k ih =>
      have hstep : (3 / 5 : ℝ) ^ (k + 1) * ξ =
          algo4Step (fun x : ℝ ↦ 2 * x) ((3 / 5 : ℝ) ^ k * ξ) := by
        dsimp only [algo4Step, smul_eq_mul]
        ring
      rw [hstep, heig, ih, pow_succ']
      ring
  ext ξ
  have hinv_eq (k : ℕ) : (lam⁻¹) ^ k * φ ((3 / 5 : ℝ) ^ k * ξ) = φ ξ := by
    rw [hiter k ξ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hlam0, one_pow, one_mul]
  have hlim1 : Tendsto (fun k : ℕ ↦ (lam⁻¹) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hinv_norm
  have harg : Tendsto (fun k : ℕ ↦ (3 / 5 : ℝ) ^ k * ξ) atTop (nhds 0) := by
    simpa only [iterate_algo4_quad_eq] using tendsto_algo4_quad_zero ξ
  have hlim2 : Tendsto (fun k : ℕ ↦ φ ((3 / 5 : ℝ) ^ k * ξ)) atTop (nhds (φ 0)) :=
    hcont.continuousAt.tendsto.comp harg
  have hprod : Tendsto (fun k : ℕ ↦ (lam⁻¹) ^ k * φ ((3 / 5 : ℝ) ^ k * ξ)) atTop (nhds 0) := by
    simpa only [zero_mul] using hlim1.mul hlim2
  simp_rw [hinv_eq] at hprod
  exact tendsto_const_nhds_iff.mp hprod

/-! #### Non-Convex Objective $f(x) = -\cos(x)$: Persistence of the Growing Mode in $\ker(h)$ -/

/-- For $f(x) = -\cos(x)$ ($\nabla f(x) = \sin(x)$), Algorithm 3 initialized at $(2c, c)$
evolves purely along the $\lambda_2 = 2$ exponentially growing mode $(2^{k+1} c, 2^k c)$. -/
theorem iterate_algo3_sin_growing_mode (c : ℝ) (k : ℕ) :
    (algo3Step Real.sin)^[k] (2 * c, c) = ((2 : ℝ) ^ (k + 1) * c, (2 : ℝ) ^ k * c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih]
    dsimp only [algo3Step, smul_eq_mul]
    have hzero : -((2 : ℝ) ^ (k + 1) * c) + 2 * ((2 : ℝ) ^ k * c) = 0 := by ring
    rw [hzero, Real.sin_zero]
    ext <;> ring

/-- The exponentially growing trajectory $(2^{k+1} c, 2^k c)$ of Algorithm 3 on $f(x) = -\cos(x)$
lies identically in the kernel of `semiconj34LinearMap ℝ`. -/
theorem semiconj34_iterate_algo3_sin_growing_mode (c : ℝ) (k : ℕ) :
    semiconj34LinearMap ℝ ((algo3Step Real.sin)^[k] (2 * c, c)) = 0 := by
  rw [iterate_algo3_sin_growing_mode, semiconj34LinearMap_apply, smul_eq_mul]
  ring

/-- $\lambda_1 = \frac{3}{5}$ is a Koopman eigenvalue of Algorithm 4 for $f(x) = x^2$. -/
theorem hasEigenvalue_koopmanOp_algo4_quad :
    Module.End.HasEigenvalue (koopmanOp ℝ (V := ℝ) (algo4Step (fun x : ℝ ↦ 2 * x)))
      (3 / 5 : ℝ) :=
  Module.End.hasEigenvalue_of_hasEigenvector
    ((isKoopmanEigenpair_iff_hasEigenvector _ _ _).mp isKoopmanEigenpair_algo4_quad)

/-- $\lambda_1 = \frac{3}{5}$ is a Koopman eigenvalue of Algorithm 3 for $f(x) = x^2$. -/
theorem hasEigenvalue_koopmanOp_algo3_quad_decay :
    Module.End.HasEigenvalue (koopmanOp ℝ (V := ℝ) (algo3Step (fun x : ℝ ↦ 2 * x)))
      (3 / 5 : ℝ) :=
  hasEigenvalue_koopmanOp_algo4_imp_algo3 ℝ _ hasEigenvalue_koopmanOp_algo4_quad

/-- $\lambda_2 = 2$ is a Koopman eigenvalue of Algorithm 3 for $f(x) = x^2$. -/
theorem hasEigenvalue_koopmanOp_algo3_quad_growth :
    Module.End.HasEigenvalue (koopmanOp ℝ (V := ℝ) (algo3Step (fun x : ℝ ↦ 2 * x)))
      (2 : ℝ) :=
  Module.End.hasEigenvalue_of_hasEigenvector
    ((isKoopmanEigenpair_iff_hasEigenvector _ _ _).mp isKoopmanEigenpair_algo3_quad_growth)

/-- Counterexample to the Section 2.3 fixed-point converse remark for non-injective
semi-conjugacies: $h(2, 1) = 0$ is a fixed point of Algorithm 4 for $f(x) = x^2$, while
$(2, 1)$ is not a fixed point of Algorithm 3. -/
theorem erratum_algo3_algo4_fixedPt_converse :
    IsDynamicalSemiconj (semiconj34LinearMap ℝ)
      (algo3Step (fun x : ℝ ↦ 2 * x)) (algo4Step (fun x : ℝ ↦ 2 * x)) ∧
    Function.IsFixedPt (algo4Step (fun x : ℝ ↦ 2 * x))
      (semiconj34LinearMap ℝ (2, 1)) ∧
    ¬ Function.IsFixedPt (algo3Step (fun x : ℝ ↦ 2 * x)) (2, 1) := by
  refine ⟨semiconj_semiconj34_algo3_algo4 _, ?_, ?_⟩
  · dsimp only [Function.IsFixedPt, semiconj34LinearMap_apply, algo4Step, smul_eq_mul]
    norm_num
  · dsimp only [Function.IsFixedPt, algo3Step, smul_eq_mul]
    intro h
    have h1 := congrArg Prod.fst h
    norm_num at h1

end Algo3And4

/-! ### 2. Nonlinear Invertible Conjugacy via $x = \exp(\xi)$ (Algorithms 4 and 5) -/

section Algo4And5

/-- One iteration of Algorithm 5 with gradient oracle $g = \nabla f$:
$x \mapsto x \exp(-\frac{1}{5} g(\log x))$. -/
noncomputable def algo5Step (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * Real.exp (-(1 / 5 : ℝ) * g (Real.log x))

/-- Algorithm 5 preserves strict positivity $(0, \infty) = \mathrm{Set.Ioi}\ (0 : \mathbb{R})$. -/
theorem algo5Step_pos (g : ℝ → ℝ) {x : ℝ} (hx : 0 < x) : 0 < algo5Step g x :=
  mul_pos hx (Real.exp_pos _)

/-- Restriction of Algorithm 5 to the positive half-line $\mathrm{Set.Ioi}\ (0 : \mathbb{R})$. -/
noncomputable def algo5StepPos (g : ℝ → ℝ) (x : Set.Ioi (0 : ℝ)) : Set.Ioi (0 : ℝ) :=
  ⟨algo5Step g x.1, algo5Step_pos g x.2⟩

/-- Smooth bijection $h(\xi) = \exp(\xi)$ between $\mathbb{R}$ and $(0, \infty)$ with inverse
$h^{-1}(x) = \log(x)$. -/
noncomputable def expPosEquiv : ℝ ≃ Set.Ioi (0 : ℝ) where
  toFun ξ := ⟨Real.exp ξ, Real.exp_pos ξ⟩
  invFun x := Real.log x.1
  left_inv ξ := Real.log_exp ξ
  right_inv x := Subtype.ext (Real.exp_log x.2)

@[simp]
theorem expPosEquiv_apply_val (ξ : ℝ) : (expPosEquiv ξ).1 = Real.exp ξ := rfl

@[simp]
theorem expPosEquiv_symm_apply (x : Set.Ioi (0 : ℝ)) : expPosEquiv.symm x = Real.log x.1 := rfl

/-- Homeomorphism $h(\xi) = \exp(\xi)$ between $\mathbb{R}$ and $(0, \infty)$. -/
noncomputable def expPosHomeomorph : ℝ ≃ₜ Set.Ioi (0 : ℝ) where
  toEquiv := expPosEquiv
  continuous_toFun := Real.continuous_exp.subtype_mk _
  continuous_invFun := continuous_iff_continuousAt.mpr fun x ↦
    (Real.continuousAt_log x.2.ne').comp continuous_subtype_val.continuousAt

/-- Smoothness ($C^\infty$) of the forward exponential conjugacy map $\xi \mapsto \exp(\xi)$. -/
theorem contDiff_exp : ContDiff ℝ ⊤ Real.exp :=
  Real.contDiff_exp

/-- Smoothness ($C^\infty$) of the inverse logarithmic conjugacy map $x \mapsto \log(x)$ on
$(0, \infty)$. -/
theorem contDiffOn_log_Ioi : ContDiffOn ℝ ⊤ Real.log (Set.Ioi (0 : ℝ)) :=
  Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx

/-- Exact nonlinear intertwining $T_5(\exp(\xi)) = \exp(T_4(\xi))$ (`Section 3.3`, Eq. (10)). -/
theorem algo5Step_exp (g : ℝ → ℝ) (ξ : ℝ) :
    algo5Step g (Real.exp ξ) = Real.exp (algo4Step g ξ) := by
  dsimp only [algo5Step, algo4Step, smul_eq_mul]
  rw [Real.log_exp, ← Real.exp_add]
  ring_nf

/-- Logarithmic form of the nonlinear conjugacy: $\log(T_5(x)) = T_4(\log x)$ for all $x > 0$. -/
theorem log_algo5Step (g : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    Real.log (algo5Step g x) = algo4Step g (Real.log x) := by
  calc
    Real.log (algo5Step g x) = Real.log (algo5Step g (Real.exp (Real.log x))) := by
      rw [Real.exp_log hx]
    _ = Real.log (Real.exp (algo4Step g (Real.log x))) := by rw [algo5Step_exp]
    _ = algo4Step g (Real.log x) := Real.log_exp _

/-- Algorithms 4 on $\mathbb{R}$ and 5 on $(0, \infty)$ satisfy `IsSmoothConjOn` via
$h(\xi) = \exp(\xi)$ and $h^{-1}(x) = \log(x)$ (`Definition 1`, Section 3.3). -/
theorem isSmoothConjOn_algo4_algo5 (g : ℝ → ℝ) :
    IsSmoothConjOn Real.exp Real.log Set.univ (Set.Ioi (0 : ℝ))
      (algo4Step g) (algo5Step g) :=
  ⟨fun ξ _ ↦ Real.exp_pos ξ, fun _ _ ↦ trivial,
    fun ξ _ ↦ Real.log_exp ξ, fun _ hx ↦ Real.exp_log hx,
    contDiff_exp.contDiffOn, contDiffOn_log_Ioi,
    fun ξ _ ↦ (algo5Step_exp g ξ).symm⟩

/-- Algorithms 4 on $\mathbb{R}$ and 5 on $(0, \infty)$ are conjugate via `expPosEquiv`. -/
theorem isDynamicalConj_algo4_algo5Pos (g : ℝ → ℝ) :
    IsDynamicalConj expPosEquiv (algo4Step g) (algo5StepPos g) := by
  intro ξ
  ext
  exact (algo5Step_exp g ξ).symm

/-- Algorithms 4 on $\mathbb{R}$ and 5 on $(0, \infty)$ satisfy `Homeomorph.IsTopologicalConjugacy`
via `expPosHomeomorph`. -/
theorem isTopologicalConjugacy_algo4_algo5Pos (g : ℝ → ℝ) :
    expPosHomeomorph.IsTopologicalConjugacy (algo4Step g) (algo5StepPos g) :=
  isDynamicalConj_algo4_algo5Pos g

/-- Algorithms 4 on $\mathbb{R}$ and 5 on $(0, \infty)$ satisfy
`Dynamics.IsTopologicallyConjugate`. -/
theorem isTopologicallyConjugate_algo4_algo5Pos (g : ℝ → ℝ) :
    Dynamics.IsTopologicallyConjugate (algo4Step g) (algo5StepPos g) :=
  ⟨expPosHomeomorph, isTopologicalConjugacy_algo4_algo5Pos g⟩

/-- Along any $k \in \mathbb{N}$ iterations, the trajectories of Algorithms 4 and 5 satisfy
$x^k = \exp(\xi^k)$. -/
theorem iterate_algo5Step_exp (g : ℝ → ℝ) (k : ℕ) (ξ₀ : ℝ) :
    (algo5Step g)^[k] (Real.exp ξ₀) = Real.exp ((algo4Step g)^[k] ξ₀) := by
  induction k generalizing ξ₀ with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply, iterate_succ_apply, algo5Step_exp, ih]

/-- Full Koopman eigenvalue equivalence between Algorithm 4 on $\mathbb{R}$ and Algorithm 5 on
$(0, \infty)$ for every oracle $g : \mathbb{R} \to \mathbb{R}$. -/
theorem hasEigenvalue_koopmanOp_algo4_iff_algo5Pos (𝕜 : Type*) [CommRing 𝕜]
    (g : ℝ → ℝ) (lam : 𝕜) :
    Module.End.HasEigenvalue (koopmanOp 𝕜 (V := 𝕜) (algo4Step g)) lam ↔
      Module.End.HasEigenvalue (koopmanOp 𝕜 (V := 𝕜) (algo5StepPos g)) lam :=
  hasEigenvalue_koopmanOp_iff_of_conj (isDynamicalConj_algo4_algo5Pos g) lam

/-- For the quadratic objective $f(x) = x^2$, the logarithmic monomial observables
$\psi_k(x) = (\log x)^k$ ($k \in \mathbb{N}$) are Koopman eigenfunctions of Algorithm 5 on
$(0, \infty)$ with eigenvalues $(3/5)^k$. -/
theorem isKoopmanEigenpair_algo5Pos_quad_pow (k : ℕ) :
    IsKoopmanEigenpair (algo5StepPos (fun t : ℝ ↦ 2 * t)) ((3 / 5 : ℝ) ^ k)
      (fun x : Set.Ioi (0 : ℝ) ↦ (Real.log x.1) ^ k) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · intro hzero
    have hval := congrFun hzero ⟨Real.exp 1, Real.exp_pos 1⟩
    simp at hval
  · dsimp only [algo5StepPos]
    rw [log_algo5Step _ x.2]
    dsimp only [algo4Step, smul_eq_mul]
    ring

/-- Every power $(3/5)^k$ ($k \in \mathbb{N}$) is a Koopman eigenvalue of Algorithm 5 on
$(0, \infty)$ for $f(x) = x^2$. -/
theorem hasEigenvalue_koopmanOp_algo5Pos_quad_pow (k : ℕ) :
    Module.End.HasEigenvalue
      (koopmanOp ℝ (V := ℝ) (algo5StepPos (fun t : ℝ ↦ 2 * t))) ((3 / 5 : ℝ) ^ k) :=
  Module.End.hasEigenvalue_of_hasEigenvector
    ((isKoopmanEigenpair_iff_hasEigenvector _ _ _).mp (isKoopmanEigenpair_algo5Pos_quad_pow k))

/-- For $f(x) = x^2$, every trajectory of Algorithm 5 initialized at $x_0 \in (0, \infty)$
converges to the minimizer $x^* = 1$. -/
theorem tendsto_algo5Pos_quad_one (x₀ : Set.Ioi (0 : ℝ)) :
    Tendsto (fun k ↦ (algo5StepPos (fun t : ℝ ↦ 2 * t))^[k] x₀) atTop (nhds ⟨1, zero_lt_one⟩) := by
  have hstab := (IsAsymptoticallyStableOn.of_isTopologicalConjugacy
    (isTopologicalConjugacy_algo4_algo5Pos (fun t : ℝ ↦ 2 * t))).mp
    isAsymptoticallyStableOn_algo4_quad
  have hmem : x₀ ∈ expPosHomeomorph '' Set.univ :=
    ⟨expPosHomeomorph.symm x₀, trivial, expPosHomeomorph.apply_symm_apply x₀⟩
  have hlim := hstab.2 x₀ hmem
  have hfix : expPosHomeomorph 0 = ⟨1, zero_lt_one⟩ := Subtype.ext Real.exp_zero
  rwa [hfix] at hlim

end Algo4And5

end Papers.arxiv_2209_06374
