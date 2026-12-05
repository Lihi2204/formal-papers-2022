module

public import Papers.arxiv_2209_06374.KoopmanDynamics
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Linear Invertible Algorithmic Conjugacy (Algorithms 1 and 2)

Formalization of Section 3.1 of William T. Redman, Maria Fonoberova, Ryan Mohr, Ioannis G.
Kevrekidis, and
Igor Mezić, *"Algorithmic (Semi-)Conjugacy via Koopman Operator Theory"* (`arXiv:2209.06374v1`):

1. **Algorithms 1 and 2 and their invertible linear conjugacy**: definitions `algo1Step` and
   `algo2Step` parameterized by an oracle $g = \nabla f$, the invertible linear transformation
   `conj12LinearEquiv` ($(\xi_1, \xi_2) = (2x_1 - x_2, -x_1 + x_2)$) and its inverse
   ($(x_1, x_2) = (\xi_1 + \xi_2, \xi_1 + 2\xi_2)$), smooth and topological conjugacy on
   $\mathbb{R}^2$ (`isSmoothConj_algo1_algo2`, `isTopologicalConjugacy_algo1_algo2`,
   `isTopologicallyConjugate_algo1_algo2`), $k$-step trajectory conjugacy, fixed-point
   equivalence, and exact Koopman spectrum equivalence (`hasEigenvalue_koopmanOp_algo1_iff_algo2`).
2. **Global conjugacy for the quadratic objective $f(x) = x^2$**: exact complex eigenvalues
   $\lambda_\pm = \frac{4}{5} \pm \frac{2}{5}i$ ($|\lambda_\pm|^2 = \frac{4}{5} < 1$) of both
   linearized dynamics, explicit Koopman eigenfunctions for both Algorithm 1
   ($\phi_\pm(x_1, x_2) = x_1 - \lambda_\mp x_2$) and Algorithm 2
   ($\psi_\pm(\xi_1, \xi_2) = (\xi_1 + \xi_2) - \lambda_\mp (\xi_1 + 2\xi_2)$), and global
   asymptotic stability of $(0, 0)$ on $\mathbb{R}^2$ (`isAsymptoticallyStableOn_algo1_quad`,
   `isAsymptoticallyStableOn_algo2_quad`).
3. **Local vs. global conjugacy for $f(x) = -\cos(x)$**: infinitely many equilibria $(m\pi, m\pi)$
   for Algorithm 1 and $(m\pi, 0)$ for Algorithm 2 ($m \in \mathbb{Z}$), explicit unbounded
   linear-growth trajectories for both Algorithm 1 and Algorithm 2 ($m \neq 0$) for large initial
   conditions, and local asymptotic stability of $(0, 0)$ in an explicit Lyapunov sublevel basin
   (`isAsymptoticallyStableOn_algo2_sin`, `isAsymptoticallyStableOn_algo1_sin`).

## Main declarations

- `algo1Step`, `algo2Step`, `conj12Map`, `inv12Map`, `conj12LinearEquiv`,
  `conj12ContinuousLinearEquiv`
- `semiconj_conj12_algo1_algo2`, `semiconj_inv12_algo2_algo1`, `isSmoothConj_algo1_algo2`,
  `isTopologicalConjugacy_algo1_algo2`, `isTopologicallyConjugate_algo1_algo2`,
  `iterate_conj12_algo1_algo2`, `isFixedPt_algo2_conj12_iff`,
  `hasEigenvalue_koopmanOp_algo1_iff_algo2`
- `quadEigPlus`, `quadEigMinus`, `normSq_quadEigPlus`, `normSq_quadEigMinus`,
  `algo1QuadComplexLin`, `algo2QuadComplexLin`, `hasEigenvector_algo1QuadComplexLin`,
  `hasEigenvector_algo2QuadComplexLin`, `isKoopmanEigenpair_algo1_quad`,
  `isKoopmanEigenpair_algo2_quad`, `tendsto_algo1_quad_zero`, `tendsto_algo2_quad_zero`,
  `isAsymptoticallyStableOn_algo1_quad`, `isAsymptoticallyStableOn_algo2_quad`
- `isFixedPt_algo1_sin_pi_mul`, `isFixedPt_algo2_sin_pi_mul`,
  `iterate_algo1_sin_linear_growth`, `iterate_algo2_sin_linear_growth`, `sinLyapunov`,
  `tendsto_algo2_sin_zero_of_lyapunov_le`, `tendsto_algo1_sin_zero_of_lyapunov_le`,
  `isAsymptoticallyStableOn_algo2_sin`, `isAsymptoticallyStableOn_algo1_sin`

## Source correspondence

- : `algo1Step`
- : `algo2Step`
- : `conj12Map`, `inv12Map`, `conj12LinearEquiv`,
  `semiconj_conj12_algo1_algo2`, `isSmoothConj_algo1_algo2`, `isTopologicalConjugacy_algo1_algo2`,
  `isTopologicallyConjugate_algo1_algo2`
- Quadratic global conjugacy analysis (Section 3.1, p. 4): `hasEigenvector_algo1QuadComplexLin`,
  `hasEigenvector_algo2QuadComplexLin`, `isKoopmanEigenpair_algo1_quad`,
  `isKoopmanEigenpair_algo2_quad`, `tendsto_algo1_quad_zero`, `tendsto_algo2_quad_zero`,
  `isAsymptoticallyStableOn_algo1_quad`, `isAsymptoticallyStableOn_algo2_quad`
- Cosine multi-attractor / local conjugacy analysis (Section 3.1, p. 4):
  `isFixedPt_algo1_sin_pi_mul`, `isFixedPt_algo2_sin_pi_mul`, `iterate_algo1_sin_linear_growth`,
  `iterate_algo2_sin_linear_growth`, `tendsto_algo2_sin_zero_of_lyapunov_le`,
  `tendsto_algo1_sin_zero_of_lyapunov_le`, `isAsymptoticallyStableOn_algo2_sin`,
  `isAsymptoticallyStableOn_algo1_sin`

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter Function Set Topology

namespace Papers.arxiv_2209_06374

/-! ### 1. Algorithms 1 and 2 and Linear Invertible Conjugacy -/

section Algo1And2

/-- One iteration of Algorithm 1 with gradient oracle $g = \nabla f$:
$(x_1, x_2) \mapsto (2x_1 - x_2 - \frac{1}{10} g(2x_1 - x_2),\, x_1)$. -/
noncomputable def algo1Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (x : E × E) : E × E :=
  ((2 : ℝ) • x.1 - x.2 - (1 / 10 : ℝ) • g ((2 : ℝ) • x.1 - x.2), x.1)

/-- One iteration of Algorithm 2 with gradient oracle $g = \nabla f$:
$(\xi_1, \xi_2) \mapsto (\xi_1 - \xi_2 - \frac{1}{5} g(\xi_1),\, \xi_2 + \frac{1}{10} g(\xi_1))$. -/
noncomputable def algo2Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (ξ : E × E) : E × E :=
  (ξ.1 - ξ.2 - (1 / 5 : ℝ) • g ξ.1, ξ.2 + (1 / 10 : ℝ) • g ξ.1)

/-- Linear coordinate transformation from Algorithm 1
states to Algorithm 2 states: $(\xi_1, \xi_2) = (2x_1 - x_2,\, -x_1 + x_2)$. -/
def conj12Map {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E × E) : E × E :=
  ((2 : ℝ) • x.1 - x.2, -x.1 + x.2)

/-- Inverse linear transformation from Algorithm 2 states to Algorithm 1 states:
$(x_1, x_2) = (\xi_1 + \xi_2,\, \xi_1 + 2\xi_2)$. -/
def inv12Map {E : Type*} [AddCommGroup E] [Module ℝ E] (ξ : E × E) : E × E :=
  (ξ.1 + ξ.2, ξ.1 + (2 : ℝ) • ξ.2)

/-- Bundled $\mathbb{R}$-linear equivalence between the state spaces of Algorithms 1 and 2. -/
def conj12LinearEquiv (E : Type*) [AddCommGroup E] [Module ℝ E] : (E × E) ≃ₗ[ℝ] (E × E) where
  toFun := conj12Map
  invFun := inv12Map
  left_inv x := by
    ext <;> dsimp only [conj12Map, inv12Map] <;> module
  right_inv ξ := by
    ext <;> dsimp only [conj12Map, inv12Map] <;> module
  map_add' x y := by
    ext <;> dsimp only [conj12Map, Prod.fst_add, Prod.snd_add] <;> module
  map_smul' r x := by
    ext <;> dsimp only [conj12Map, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply] <;> module

@[simp]
theorem conj12LinearEquiv_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E × E) :
    conj12LinearEquiv E x = conj12Map x := rfl

@[simp]
theorem conj12LinearEquiv_symm_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (ξ : E × E) :
    (conj12LinearEquiv E).symm ξ = inv12Map ξ := rfl

/-- Continuous linear equivalence on $\mathbb{R} \times \mathbb{R}$ realizing the conjugacy
between Algorithms 1 and 2. -/
noncomputable def conj12ContinuousLinearEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  (conj12LinearEquiv ℝ).toContinuousLinearEquiv

/-- For every oracle $g : E \to E$, `conj12Map` intertwines `algo1Step g` and `algo2Step g`. -/
theorem semiconj_conj12_algo1_algo2 {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E → E) :
    Function.Semiconj conj12Map (algo1Step g) (algo2Step g) := by
  intro x
  ext <;> dsimp only [conj12Map, algo1Step, algo2Step] <;> module

/-- For every oracle $g : E \to E$, `inv12Map` intertwines `algo2Step g` and `algo1Step g`. -/
theorem semiconj_inv12_algo2_algo1 {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E → E) :
    Function.Semiconj inv12Map (algo2Step g) (algo1Step g) := by
  intro ξ
  have h := semiconj_conj12_algo1_algo2 g (inv12Map ξ)
  have hinv : conj12Map (inv12Map ξ) = ξ := (conj12LinearEquiv E).apply_symm_apply ξ
  rw [hinv] at h
  calc
    inv12Map (algo2Step g ξ) = inv12Map (conj12Map (algo1Step g (inv12Map ξ))) :=
      congrArg inv12Map h.symm
    _ = algo1Step g (inv12Map ξ) := (conj12LinearEquiv E).symm_apply_apply _

/-- Algorithms 1 and 2 are smoothly conjugate on $\mathbb{R} \times \mathbb{R}$ for every
oracle $g : \mathbb{R} \to \mathbb{R}$. -/
theorem isSmoothConj_algo1_algo2 (g : ℝ → ℝ) :
    IsSmoothConj conj12ContinuousLinearEquiv.toHomeomorph.toEquiv (algo1Step g) (algo2Step g) :=
  ⟨conj12ContinuousLinearEquiv.contDiff, conj12ContinuousLinearEquiv.symm.contDiff,
    fun x ↦ semiconj_conj12_algo1_algo2 g x⟩

/-- `conj12ContinuousLinearEquiv.toHomeomorph` is a topological conjugacy between
`algo1Step g` and `algo2Step g` for every oracle $g : \mathbb{R} \to \mathbb{R}$. -/
theorem isTopologicalConjugacy_algo1_algo2 (g : ℝ → ℝ) :
    conj12ContinuousLinearEquiv.toHomeomorph.IsTopologicalConjugacy
      (algo1Step g) (algo2Step g) :=
  (isSmoothConj_algo1_algo2 g).isTopologicalConjugacy

/-- Algorithms 1 and 2 are topologically conjugate on $\mathbb{R} \times \mathbb{R}$ for every
oracle $g : \mathbb{R} \to \mathbb{R}$. -/
theorem isTopologicallyConjugate_algo1_algo2 (g : ℝ → ℝ) :
    Dynamics.IsTopologicallyConjugate (algo1Step g) (algo2Step g) :=
  (isSmoothConj_algo1_algo2 g).isTopologicallyConjugate

/-- Along any $k \in \mathbb{N}$ iterations, the trajectories of Algorithms 1 and 2 remain
related by `conj12Map`. -/
theorem iterate_conj12_algo1_algo2 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (k : ℕ) (x₀ : E × E) :
    conj12Map ((algo1Step g)^[k] x₀) = (algo2Step g)^[k] (conj12Map x₀) :=
  (semiconj_conj12_algo1_algo2 g).iterate_right k x₀

/-- Fixed-point equivalence between Algorithms 1 and 2 under `conj12Map`. -/
theorem isFixedPt_algo2_conj12_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (xStar : E × E) :
    Function.IsFixedPt (algo2Step g) (conj12Map xStar) ↔
      Function.IsFixedPt (algo1Step g) xStar :=
  IsDynamicalConj.isFixedPt_map_iff (h := (conj12LinearEquiv E).toEquiv)
    (semiconj_conj12_algo1_algo2 g) xStar

/-- Koopman eigenvalue equivalence between Algorithms 1 and 2 for every oracle $g : E \to E$. -/
theorem hasEigenvalue_koopmanOp_algo1_iff_algo2 (𝕜 : Type*) {E : Type*}
    [CommRing 𝕜] [AddCommGroup E] [Module ℝ E] (g : E → E) (lam : 𝕜) :
    Module.End.HasEigenvalue (koopmanOp 𝕜 (V := 𝕜) (algo1Step g)) lam ↔
      Module.End.HasEigenvalue (koopmanOp 𝕜 (V := 𝕜) (algo2Step g)) lam :=
  hasEigenvalue_koopmanOp_iff_of_conj (h := (conj12LinearEquiv E).toEquiv)
    (semiconj_conj12_algo1_algo2 g) lam

end Algo1And2

/-! ### 2. Quadratic Objective $f(x) = x^2$: Complex Spectrum and Global Convergence -/

section QuadraticCase

/-- For $f(t) = t^2$, $\nabla f(x) = 2x$, so `algo1Step (deriv (fun t ↦ t ^ 2))` equals
`algo1Step (fun x ↦ 2 * x)`. -/
theorem algo1Step_deriv_sq :
    algo1Step (deriv (fun t : ℝ ↦ t ^ 2)) = algo1Step (fun x : ℝ ↦ 2 * x) := by
  ext x <;> dsimp [algo1Step]; simp

/-- For $f(t) = t^2$, $\nabla f(x) = 2x$, so `algo2Step (deriv (fun t ↦ t ^ 2))` equals
`algo2Step (fun x ↦ 2 * x)`. -/
theorem algo2Step_deriv_sq :
    algo2Step (deriv (fun t : ℝ ↦ t ^ 2)) = algo2Step (fun x : ℝ ↦ 2 * x) := by
  ext ξ <;> dsimp [algo2Step] <;> simp

/-- First complex eigenvalue $\lambda_+ = \frac{4}{5} + \frac{2}{5}i$ of Algorithms 1 and 2 for
$f(x) = x^2$. -/
noncomputable def quadEigPlus : ℂ := (4 / 5 : ℂ) + (2 / 5 : ℂ) * Complex.I

/-- Second complex eigenvalue $\lambda_- = \frac{4}{5} - \frac{2}{5}i$ of Algorithms 1 and 2 for
$f(x) = x^2$. -/
noncomputable def quadEigMinus : ℂ := (4 / 5 : ℂ) - (2 / 5 : ℂ) * Complex.I

theorem normSq_quadEigPlus : Complex.normSq quadEigPlus = 4 / 5 := by
  simp [quadEigPlus, Complex.normSq_apply]
  norm_num

theorem normSq_quadEigMinus : Complex.normSq quadEigMinus = 4 / 5 := by
  simp [quadEigMinus, Complex.normSq_apply]
  norm_num

theorem norm_quadEigPlus_lt_one : ‖quadEigPlus‖ < 1 := by
  rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, normSq_quadEigPlus]
  norm_num

theorem norm_quadEigMinus_lt_one : ‖quadEigMinus‖ < 1 := by
  rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, normSq_quadEigMinus]
  norm_num

/-- Complexified linear dynamics of Algorithm 1 for $f(x) = x^2$ ($\nabla f(x) = 2x$). -/
noncomputable def algo1QuadComplexLin : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) where
  toFun z := ((8 / 5 : ℂ) * z.1 - (4 / 5 : ℂ) * z.2, z.1)
  map_add' z w := by
    ext
    · simp; ring
    · simp
  map_smul' c z := by
    ext
    · simp; ring
    · simp

/-- Complexified linear dynamics of Algorithm 2 for $f(x) = x^2$ ($\nabla f(x) = 2x$). -/
noncomputable def algo2QuadComplexLin : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) where
  toFun ζ := ((3 / 5 : ℂ) * ζ.1 - ζ.2, (1 / 5 : ℂ) * ζ.1 + ζ.2)
  map_add' ζ η := by ext <;> simp <;> ring
  map_smul' c ζ := by ext <;> simp <;> ring

/-- Explicit eigenvector $(\lambda_\pm, 1)$ of `algo1QuadComplexLin` for $\lambda_\pm$. -/
theorem hasEigenvector_algo1QuadComplexLin (b : Bool) :
    Module.End.HasEigenvector algo1QuadComplexLin
      (if b then quadEigPlus else quadEigMinus)
      (if b then quadEigPlus else quadEigMinus, 1) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  refine ⟨?_, by simp⟩
  cases b <;> ext <;>
    dsimp [algo1QuadComplexLin, quadEigPlus, quadEigMinus] <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    ring

/-- Explicit eigenvector $(2\lambda_\pm - 1, -\lambda_\pm + 1)$ of `algo2QuadComplexLin` for
$\lambda_\pm$. -/
theorem hasEigenvector_algo2QuadComplexLin (b : Bool) :
    Module.End.HasEigenvector algo2QuadComplexLin
      (if b then quadEigPlus else quadEigMinus)
      (2 * (if b then quadEigPlus else quadEigMinus) - 1,
        -(if b then quadEigPlus else quadEigMinus) + 1) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  refine ⟨?_, ?_⟩
  · cases b <;> ext <;>
      dsimp [algo2QuadComplexLin, quadEigPlus, quadEigMinus] <;>
      ring_nf <;>
      simp [Complex.I_sq] <;>
      ring
  · intro h
    have h2 := congrArg Prod.snd h
    cases b <;> dsimp [quadEigPlus, quadEigMinus] at h2
    · have him := congrArg Complex.im h2
      norm_num at him
    · have him := congrArg Complex.im h2
      norm_num at him

/-- Explicit linear Koopman eigenfunctions $\phi_\pm(x_1, x_2) = x_1 - \lambda_\mp x_2$ of
Algorithm 1 for $f(x) = x^2$ with eigenvalues $\lambda_\pm$. -/
theorem isKoopmanEigenpair_algo1_quad (b : Bool) :
    IsKoopmanEigenpair (algo1Step (fun x : ℝ ↦ 2 * x))
      (if b then quadEigPlus else quadEigMinus)
      (fun x : ℝ × ℝ ↦ (x.1 : ℂ) - (if b then quadEigMinus else quadEigPlus) * (x.2 : ℂ)) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · intro hzero
    have h1 := congrFun hzero (1, 0)
    simp at h1
  · cases b <;>
      dsimp [algo1Step, quadEigPlus, quadEigMinus] <;>
      push_cast <;>
      ring_nf <;>
      simp [Complex.I_sq] <;>
      ring

/-- Explicit Koopman eigenfunctions of Algorithm 2 for $f(x) = x^2$ with eigenvalues
$\lambda_\pm$, pulled back from Algorithm 1 along `inv12Map`. -/
theorem isKoopmanEigenpair_algo2_quad (b : Bool) :
    IsKoopmanEigenpair (algo2Step (fun x : ℝ ↦ 2 * x))
      (if b then quadEigPlus else quadEigMinus)
      (fun ξ : ℝ × ℝ ↦ ((ξ.1 : ℂ) + (ξ.2 : ℂ)) -
        (if b then quadEigMinus else quadEigPlus) * ((ξ.1 : ℂ) + 2 * (ξ.2 : ℂ))) := by
  have heig := (isKoopmanEigenpair_algo1_quad b).comp_of_semiconj
    (semiconj_inv12_algo2_algo1 (fun x : ℝ ↦ 2 * x)) (conj12LinearEquiv ℝ).symm.surjective
  have hφ : (fun ξ : ℝ × ℝ ↦ ((ξ.1 : ℂ) + (ξ.2 : ℂ)) -
      (if b then quadEigMinus else quadEigPlus) * ((ξ.1 : ℂ) + 2 * (ξ.2 : ℂ))) =
      (fun x : ℝ × ℝ ↦ (x.1 : ℂ) - (if b then quadEigMinus else quadEigPlus) * (x.2 : ℂ)) ∘
        inv12Map := by
    ext ξ; dsimp only [Function.comp_apply, inv12Map, smul_eq_mul]; push_cast; ring
  rwa [hφ]

/-- Global asymptotic convergence to $(0, 0)$ of Algorithm 1 for $f(x) = x^2$ from every initial
condition $x_0 \in \mathbb{R}^2$. -/
theorem tendsto_algo1_quad_zero (x₀ : ℝ × ℝ) :
    Tendsto (fun k ↦ (algo1Step (fun x : ℝ ↦ 2 * x))^[k] x₀) atTop (nhds (0, 0)) := by
  have heigP : IsKoopmanEigenpair (algo1Step (fun x : ℝ ↦ 2 * x)) quadEigPlus
      (fun x : ℝ × ℝ ↦ (x.1 : ℂ) - quadEigMinus * (x.2 : ℂ)) :=
    isKoopmanEigenpair_algo1_quad true
  have heigM : IsKoopmanEigenpair (algo1Step (fun x : ℝ ↦ 2 * x)) quadEigMinus
      (fun x : ℝ × ℝ ↦ (x.1 : ℂ) - quadEigPlus * (x.2 : ℂ)) :=
    isKoopmanEigenpair_algo1_quad false
  let cP : ℂ := (x₀.1 : ℂ) - quadEigMinus * (x₀.2 : ℂ)
  let cM : ℂ := (x₀.1 : ℂ) - quadEigPlus * (x₀.2 : ℂ)
  have hP : Tendsto (fun k ↦ quadEigPlus ^ k * cP) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one norm_quadEigPlus_lt_one).mul_const cP
  have hM : Tendsto (fun k ↦ quadEigMinus ^ k * cM) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one norm_quadEigMinus_lt_one).mul_const cM
  have hdiff : quadEigPlus - quadEigMinus ≠ 0 := by
    simp [quadEigPlus, quadEigMinus]
  have hx2C : Tendsto (fun k ↦ (((algo1Step (fun x : ℝ ↦ 2 * x))^[k] x₀).2 : ℂ))
      atTop (nhds 0) := by
    have hform : ∀ k : ℕ, (((algo1Step (fun x : ℝ ↦ 2 * x))^[k] x₀).2 : ℂ) =
        (quadEigPlus ^ k * cP - quadEigMinus ^ k * cM) / (quadEigPlus - quadEigMinus) := by
      intro k
      have hkP := heigP.iterate_apply k x₀
      have hkM := heigM.iterate_apply k x₀
      rw [← hkP, ← hkM]
      field_simp [hdiff]
      ring
    simp_rw [hform]
    simpa using (hP.sub hM).div_const (quadEigPlus - quadEigMinus)
  have hx1C : Tendsto (fun k ↦ (((algo1Step (fun x : ℝ ↦ 2 * x))^[k] x₀).1 : ℂ))
      atTop (nhds 0) := by
    have hform : ∀ k : ℕ, (((algo1Step (fun x : ℝ ↦ 2 * x))^[k] x₀).1 : ℂ) =
        quadEigPlus ^ k * cP + quadEigMinus * (((algo1Step (fun x : ℝ ↦ 2 * x))^[k] x₀).2 : ℂ) := by
      intro k
      have hkP := heigP.iterate_apply k x₀
      rw [← hkP]
      ring
    simp_rw [hform]
    simpa using hP.add (hx2C.const_mul quadEigMinus)
  have hx1 : Tendsto (fun k ↦ ((algo1Step (fun x : ℝ ↦ 2 * x))^[k] x₀).1) atTop (nhds 0) := by
    simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp hx1C
  have hx2 : Tendsto (fun k ↦ ((algo1Step (fun x : ℝ ↦ 2 * x))^[k] x₀).2) atTop (nhds 0) := by
    simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp hx2C
  exact Tendsto.prodMk_nhds hx1 hx2

/-- Global asymptotic convergence to $(0, 0)$ of Algorithm 2 for $f(x) = x^2$ from every initial
condition $\xi_0 \in \mathbb{R}^2$, deduced via `conj12ContinuousLinearEquiv`. -/
theorem tendsto_algo2_quad_zero (ξ₀ : ℝ × ℝ) :
    Tendsto (fun k ↦ (algo2Step (fun x : ℝ ↦ 2 * x))^[k] ξ₀) atTop (nhds (0, 0)) := by
  have h1 := tendsto_algo1_quad_zero (inv12Map ξ₀)
  have hmap : ∀ k : ℕ,
      (algo2Step (fun x : ℝ ↦ 2 * x))^[k] ξ₀ =
        conj12ContinuousLinearEquiv ((algo1Step (fun x : ℝ ↦ 2 * x))^[k] (inv12Map ξ₀)) := by
    intro k
    have hinv : conj12Map (inv12Map ξ₀) = ξ₀ := (conj12LinearEquiv ℝ).apply_symm_apply ξ₀
    change (algo2Step (fun x : ℝ ↦ 2 * x))^[k] ξ₀ =
      conj12Map ((algo1Step (fun x : ℝ ↦ 2 * x))^[k] (inv12Map ξ₀))
    rw [iterate_conj12_algo1_algo2, hinv]
  simp_rw [hmap]
  have h0 : conj12ContinuousLinearEquiv (0, 0) = (0, 0) := map_zero _
  rw [← h0]
  exact conj12ContinuousLinearEquiv.continuous.continuousAt.tendsto.comp h1

/-- Both $\lambda_+$ and $\lambda_-$ are complex Koopman eigenvalues of Algorithm 1 for
$f(x) = x^2$. -/
theorem hasEigenvalue_koopmanOp_algo1_quad (b : Bool) :
    Module.End.HasEigenvalue (koopmanOp ℂ (V := ℂ) (algo1Step (fun x : ℝ ↦ 2 * x)))
      (if b then quadEigPlus else quadEigMinus) :=
  Module.End.hasEigenvalue_of_hasEigenvector
    ((isKoopmanEigenpair_iff_hasEigenvector _ _ _).mp (isKoopmanEigenpair_algo1_quad b))

/-- Both $\lambda_+$ and $\lambda_-$ are complex Koopman eigenvalues of Algorithm 2 for
$f(x) = x^2$. -/
theorem hasEigenvalue_koopmanOp_algo2_quad (b : Bool) :
    Module.End.HasEigenvalue (koopmanOp ℂ (V := ℂ) (algo2Step (fun x : ℝ ↦ 2 * x)))
      (if b then quadEigPlus else quadEigMinus) :=
  (hasEigenvalue_koopmanOp_algo1_iff_algo2 ℂ (fun x : ℝ ↦ 2 * x) _).mp
    (hasEigenvalue_koopmanOp_algo1_quad b)

/-- $(0, 0)$ is the unique fixed point of Algorithm 1 for $f(x) = x^2$. -/
theorem isFixedPt_algo1_quad_iff (x : ℝ × ℝ) :
    Function.IsFixedPt (algo1Step (fun t : ℝ ↦ 2 * t)) x ↔ x = (0, 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; dsimp [Function.IsFixedPt, algo1Step]; ext <;> norm_num⟩
  have h1 : (2 : ℝ) * x.1 - x.2 - (1 / 5 : ℝ) * (2 * x.1 - x.2) = x.1 := by
    have := congrArg Prod.fst h
    dsimp [algo1Step, smul_eq_mul] at this
    linarith
  have h2 : x.1 = x.2 := congrArg Prod.snd h
  ext <;> linarith

/-- $(0, 0)$ is the unique fixed point of Algorithm 2 for $f(x) = x^2$. -/
theorem isFixedPt_algo2_quad_iff (ξ : ℝ × ℝ) :
    Function.IsFixedPt (algo2Step (fun t : ℝ ↦ 2 * t)) ξ ↔ ξ = (0, 0) := by
  have h := isFixedPt_algo2_conj12_iff (fun t : ℝ ↦ 2 * t) (inv12Map ξ)
  have hinv : conj12Map (inv12Map ξ) = ξ := (conj12LinearEquiv ℝ).apply_symm_apply ξ
  rw [hinv, isFixedPt_algo1_quad_iff] at h
  refine ⟨fun hξ ↦ ?_, fun hξ ↦ ?_⟩
  · have hi := h.mp hξ
    rw [← hinv, hi]
    ext <;> dsimp [conj12Map] <;> norm_num
  · subst hξ
    dsimp [Function.IsFixedPt, algo2Step]
    ext <;> norm_num

/-- Global asymptotic stability of $(0, 0)$ on $\mathbb{R}^2$ for Algorithm 1 on $f(x) = x^2$. -/
theorem isAsymptoticallyStableOn_algo1_quad :
    IsAsymptoticallyStableOn (algo1Step (fun x : ℝ ↦ 2 * x)) Set.univ (0, 0) :=
  ⟨(isFixedPt_algo1_quad_iff (0, 0)).mpr rfl,
    fun x₀ _ ↦ tendsto_algo1_quad_zero x₀⟩

/-- Global asymptotic stability of $(0, 0)$ on $\mathbb{R}^2$ for Algorithm 2 on $f(x) = x^2$. -/
theorem isAsymptoticallyStableOn_algo2_quad :
    IsAsymptoticallyStableOn (algo2Step (fun x : ℝ ↦ 2 * x)) Set.univ (0, 0) := by
  have h := (IsAsymptoticallyStableOn.of_isTopologicalConjugacy
    (isTopologicalConjugacy_algo1_algo2 (fun x : ℝ ↦ 2 * x))
    (M := Set.univ) (xStar := (0, 0))).mp isAsymptoticallyStableOn_algo1_quad
  rwa [Set.image_univ_of_surjective conj12ContinuousLinearEquiv.toHomeomorph.surjective,
    show conj12ContinuousLinearEquiv.toHomeomorph (0, 0) = (0, 0) from
      map_zero conj12ContinuousLinearEquiv] at h

end QuadraticCase

/-! ### 3. Cosine Objective $f(x) = -\cos(x)$: Multiple Attractors and Local Conjugacy -/

section CosineCase

/-- For $f(t) = -\cos(t)$, $\nabla f(x) = \sin(x)$, so `algo1Step (deriv (fun t ↦ -Real.cos t))`
equals `algo1Step Real.sin`. -/
theorem algo1Step_deriv_neg_cos :
    algo1Step (deriv (fun t : ℝ ↦ -Real.cos t)) = algo1Step Real.sin := by
  ext x <;> dsimp [algo1Step]; simp

/-- For $f(t) = -\cos(t)$, $\nabla f(x) = \sin(x)$, so `algo2Step (deriv (fun t ↦ -Real.cos t))`
equals `algo2Step Real.sin`. -/
theorem algo2Step_deriv_neg_cos :
    algo2Step (deriv (fun t : ℝ ↦ -Real.cos t)) = algo2Step Real.sin := by
  ext ξ <;> dsimp [algo2Step] <;> simp

/-- Every point $(m\pi, m\pi)$ ($m \in \mathbb{Z}$) is an equilibrium of Algorithm 1 for
$f(x) = -\cos(x)$. -/
theorem isFixedPt_algo1_sin_pi_mul (m : ℤ) :
    Function.IsFixedPt (algo1Step Real.sin) ((m : ℝ) * Real.pi, (m : ℝ) * Real.pi) := by
  dsimp only [Function.IsFixedPt, algo1Step, smul_eq_mul]
  have harg : 2 * ((m : ℝ) * Real.pi) - (m : ℝ) * Real.pi = (m : ℝ) * Real.pi := by ring
  rw [harg, Real.sin_int_mul_pi]
  ext <;> ring

/-- Every point $(m\pi, 0)$ ($m \in \mathbb{Z}$) is an equilibrium of Algorithm 2 for
$f(x) = -\cos(x)$, deduced from `isFixedPt_algo1_sin_pi_mul` via `conj12Map`. -/
theorem isFixedPt_algo2_sin_pi_mul (m : ℤ) :
    Function.IsFixedPt (algo2Step Real.sin) ((m : ℝ) * Real.pi, 0) := by
  have hpt : conj12Map ((m : ℝ) * Real.pi, (m : ℝ) * Real.pi) = ((m : ℝ) * Real.pi, 0) := by
    ext <;> dsimp only [conj12Map] <;> module
  rw [← hpt, isFixedPt_algo2_conj12_iff]
  exact isFixedPt_algo1_sin_pi_mul m

/-- Exact unbounded linear-growth trajectories of Algorithm 1 for $f(x) = -\cos(x)$: starting from
$(2\pi(n + m), 2\pi n)$ ($m, n \in \mathbb{Z}$), iterate $k$ equals
$(2\pi(n + (k + 1)m), 2\pi(n + km))$. For $m \neq 0$, the iterates diverge linearly. -/
theorem iterate_algo1_sin_linear_growth (m n : ℤ) (k : ℕ) :
    (algo1Step Real.sin)^[k]
        (2 * Real.pi * ((n : ℝ) + (m : ℝ)), 2 * Real.pi * (n : ℝ)) =
      (2 * Real.pi * ((n : ℝ) + ((k : ℝ) + 1) * (m : ℝ)),
        2 * Real.pi * ((n : ℝ) + (k : ℝ) * (m : ℝ))) := by
  induction k with
  | zero =>
    ext <;> dsimp <;> ring
  | succ k ih =>
    rw [iterate_succ_apply', ih]
    dsimp only [algo1Step, smul_eq_mul]
    have harg : 2 * (2 * Real.pi * ((n : ℝ) + ((k : ℝ) + 1) * (m : ℝ))) -
        2 * Real.pi * ((n : ℝ) + (k : ℝ) * (m : ℝ)) =
        ((2 * n + 2 * (k : ℤ) * m + 4 * m : ℤ) : ℝ) * Real.pi := by
      push_cast
      ring
    rw [harg, Real.sin_int_mul_pi]
    ext <;> dsimp <;> push_cast <;> ring

/-- Exact unbounded linear-growth trajectories of Algorithm 2 for $f(x) = -\cos(x)$: starting
from $(2\pi(n + 2m), -2\pi m)$ ($m, n \in \mathbb{Z}$), iterate $k$ equals
$(2\pi(n + (k + 2)m), -2\pi m)$, deduced from `iterate_algo1_sin_linear_growth`. -/
theorem iterate_algo2_sin_linear_growth (m n : ℤ) (k : ℕ) :
    (algo2Step Real.sin)^[k]
        (2 * Real.pi * ((n : ℝ) + 2 * (m : ℝ)), -(2 * Real.pi * (m : ℝ))) =
      (2 * Real.pi * ((n : ℝ) + ((k : ℝ) + 2) * (m : ℝ)), -(2 * Real.pi * (m : ℝ))) := by
  have h0 : conj12Map (2 * Real.pi * ((n : ℝ) + (m : ℝ)), 2 * Real.pi * (n : ℝ)) =
      (2 * Real.pi * ((n : ℝ) + 2 * (m : ℝ)), -(2 * Real.pi * (m : ℝ))) := by
    ext <;> dsimp only [conj12Map, smul_eq_mul] <;> ring
  have hk : conj12Map (2 * Real.pi * ((n : ℝ) + ((k : ℝ) + 1) * (m : ℝ)),
      2 * Real.pi * ((n : ℝ) + (k : ℝ) * (m : ℝ))) =
      (2 * Real.pi * ((n : ℝ) + ((k : ℝ) + 2) * (m : ℝ)), -(2 * Real.pi * (m : ℝ))) := by
    ext <;> dsimp only [conj12Map, smul_eq_mul] <;> ring
  rw [← h0, ← iterate_conj12_algo1_algo2, iterate_algo1_sin_linear_growth, hk]

/-- Quadratic Lyapunov function $W(\xi_1, \xi_2) = \xi_1^2 + 2\xi_1 \xi_2 + 10\xi_2^2$ on
Algorithm 2's state space. -/
def sinLyapunov (ξ : ℝ × ℝ) : ℝ :=
  ξ.1 ^ 2 + 2 * ξ.1 * ξ.2 + 10 * ξ.2 ^ 2

theorem sinLyapunov_nonneg (ξ : ℝ × ℝ) : 0 ≤ sinLyapunov ξ := by
  have h : sinLyapunov ξ = (ξ.1 + ξ.2) ^ 2 + 9 * ξ.2 ^ 2 := by
    dsimp [sinLyapunov]; ring
  rw [h]
  positivity

theorem sinLyapunov_eq_zero_iff (ξ : ℝ × ℝ) : sinLyapunov ξ = 0 ↔ ξ = (0, 0) := by
  have h : sinLyapunov ξ = (ξ.1 + ξ.2) ^ 2 + 9 * ξ.2 ^ 2 := by
    dsimp [sinLyapunov]; ring
  rw [h]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have h2 : ξ.2 = 0 := by nlinarith [sq_nonneg (ξ.1 + ξ.2)]
  have h1 : ξ.1 = 0 := by nlinarith [sq_nonneg (ξ.1 + ξ.2)]
  exact Prod.ext h1 h2

theorem sq_fst_le_sinLyapunov (ξ : ℝ × ℝ) : ξ.1 ^ 2 ≤ (10 / 9 : ℝ) * sinLyapunov ξ := by
  dsimp [sinLyapunov]
  nlinarith [sq_nonneg (ξ.1 + 10 * ξ.2)]

theorem norm_sq_le_sinLyapunov (ξ : ℝ × ℝ) : ξ.1 ^ 2 + ξ.2 ^ 2 ≤ 2 * sinLyapunov ξ := by
  dsimp [sinLyapunov]
  nlinarith [sq_nonneg (ξ.1 + 2 * ξ.2)]

private lemma sin_mul_bounds_of_abs_le_one {u : ℝ} (hu : |u| ≤ 1) :
    (5 / 6 : ℝ) * u ^ 2 ≤ u * Real.sin u ∧ u * Real.sin u ≤ u ^ 2 := by
  rcases le_total 0 u with hu0 | hu0
  · have hu1 : u ≤ 1 := (abs_of_nonneg hu0) ▸ hu
    rcases eq_or_lt_of_le hu0 with hzero | hpos
    · rw [← hzero]; simp
    · have hgt := Real.sin_gt_sub_cube hpos
      have hle := Real.sin_le hpos.le
      have hcub : u ^ 3 ≤ u := by nlinarith [sq_nonneg u]
      refine ⟨?_, ?_⟩ <;> nlinarith
  · have hu1 : -1 ≤ u := by linarith [(abs_of_nonpos hu0) ▸ hu]
    rcases eq_or_lt_of_le hu0 with hzero | hneg
    · rw [hzero]; simp
    · have hp : 0 < -u := neg_pos.mpr hneg
      have hgt := Real.sin_gt_sub_cube hp
      have hle := Real.sin_le hp.le
      rw [Real.sin_neg] at hgt hle
      have hcub : (-u) ^ 3 ≤ -u := by nlinarith [sq_nonneg u]
      refine ⟨?_, ?_⟩ <;> nlinarith

/-- One-step contraction $W(\mathrm{algo2Step}\ \sin\ \xi) \le \frac{199}{200} W(\xi)$ whenever
$|\xi_1| \le 1$. -/
theorem sinLyapunov_algo2Step_le {ξ : ℝ × ℝ} (hξ : |ξ.1| ≤ 1) :
    sinLyapunov (algo2Step Real.sin ξ) ≤ (199 / 200 : ℝ) * sinLyapunov ξ := by
  obtain ⟨hlow, _⟩ := sin_mul_bounds_of_abs_le_one hξ
  have hsin_sq : Real.sin ξ.1 ^ 2 ≤ ξ.1 ^ 2 := by
    have habs := Real.abs_sin_le_abs (x := ξ.1)
    nlinarith [abs_nonneg (Real.sin ξ.1), abs_nonneg ξ.1, sq_abs (Real.sin ξ.1), sq_abs ξ.1]
  have hcross : |ξ.2 * (36 * Real.sin ξ.1 - 39 * ξ.1)| ≤ 9 * |ξ.2| * |ξ.1| := by
    rcases le_total 0 ξ.1 with h0 | h0
    · rcases eq_or_lt_of_le h0 with hzero | hp
      · rw [← hzero]; simp
      · have hpos : 0 ≤ 36 * Real.sin ξ.1 - 30 * ξ.1 := by nlinarith
        have hup : 36 * Real.sin ξ.1 - 39 * ξ.1 ≤ 0 := by
          have := Real.sin_le h0
          nlinarith
        have hlo : -(9 * ξ.1) ≤ 36 * Real.sin ξ.1 - 39 * ξ.1 := by linarith
        rw [abs_mul, abs_of_nonpos hup, abs_of_nonneg h0]
        nlinarith [abs_nonneg ξ.2]
    · rcases eq_or_lt_of_le h0 with hzero | hn
      · rw [hzero]; simp
      · have hup : 0 ≤ 36 * Real.sin ξ.1 - 39 * ξ.1 := by
          have := Real.sin_le (neg_nonneg.mpr h0)
          rw [Real.sin_neg] at this
          nlinarith
        have hhi : 36 * Real.sin ξ.1 - 39 * ξ.1 ≤ -(9 * ξ.1) := by nlinarith
        rw [abs_mul, abs_of_nonneg hup, abs_of_nonpos h0]
        nlinarith [abs_nonneg ξ.2]
  have hrem : -(39 / 20 : ℝ) * ξ.1 * ξ.2 + (9 / 5 : ℝ) * ξ.2 * Real.sin ξ.1 ≤
      (9 / 20 : ℝ) * |ξ.2| * |ξ.1| := by
    have heq : -(39 / 20 : ℝ) * ξ.1 * ξ.2 + (9 / 5 : ℝ) * ξ.2 * Real.sin ξ.1 =
        (1 / 20 : ℝ) * (ξ.2 * (36 * Real.sin ξ.1 - 39 * ξ.1)) := by ring
    rw [heq]
    have hle := le_abs_self (ξ.2 * (36 * Real.sin ξ.1 - 39 * ξ.1))
    linarith
  have hamgm : (9 / 20 : ℝ) * |ξ.2| * |ξ.1| ≤
      (37 / 600 : ℝ) * ξ.1 ^ 2 + (19 / 20 : ℝ) * ξ.2 ^ 2 := by
    nlinarith [sq_nonneg (|ξ.1| - (135 / 37 : ℝ) * |ξ.2|), sq_abs ξ.1, sq_abs ξ.2]
  dsimp only [sinLyapunov, algo2Step, smul_eq_mul]
  nlinarith

/-- Local exponential convergence to $(0, 0)$ of Algorithm 2 for $f(x) = -\cos(x)$ on the
invariant basin $\{\xi \in \mathbb{R}^2 \mid W(\xi) \le \frac{9}{10}\}$. -/
theorem tendsto_algo2_sin_zero_of_lyapunov_le {ξ₀ : ℝ × ℝ} (hξ₀ : sinLyapunov ξ₀ ≤ 9 / 10) :
    Tendsto (fun k ↦ (algo2Step Real.sin)^[k] ξ₀) atTop (nhds (0, 0)) := by
  have hbound : ∀ k : ℕ, sinLyapunov ((algo2Step Real.sin)^[k] ξ₀) ≤
      (199 / 200 : ℝ) ^ k * sinLyapunov ξ₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply']
      have hk_le : sinLyapunov ((algo2Step Real.sin)^[k] ξ₀) ≤ 9 / 10 := by
        have hpow : (199 / 200 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith [sinLyapunov_nonneg ξ₀]
      have hfst_sq : (((algo2Step Real.sin)^[k] ξ₀).1) ^ 2 ≤ 1 := by
        have h1 := sq_fst_le_sinLyapunov ((algo2Step Real.sin)^[k] ξ₀)
        linarith
      have hfst_abs : |((algo2Step Real.sin)^[k] ξ₀).1| ≤ 1 := by
        rw [← sq_le_one_iff_abs_le_one]
        exact hfst_sq
      calc
        sinLyapunov (algo2Step Real.sin ((algo2Step Real.sin)^[k] ξ₀))
          ≤ (199 / 200 : ℝ) * sinLyapunov ((algo2Step Real.sin)^[k] ξ₀) :=
            sinLyapunov_algo2Step_le hfst_abs
        _ ≤ (199 / 200 : ℝ) * ((199 / 200 : ℝ) ^ k * sinLyapunov ξ₀) := by nlinarith
        _ = (199 / 200 : ℝ) ^ (k + 1) * sinLyapunov ξ₀ := by rw [pow_succ']; ring
  have hgeom : Tendsto (fun k : ℕ ↦ (199 / 200 : ℝ) ^ k * sinLyapunov ξ₀) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (by norm_num : ‖(199 / 200 : ℝ)‖ < 1)).mul_const (sinLyapunov ξ₀)
  have hW0 : Tendsto (fun k ↦ sinLyapunov ((algo2Step Real.sin)^[k] ξ₀)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
      (fun _ ↦ sinLyapunov_nonneg _) hbound
  have h2W0 : Tendsto (fun k ↦ 2 * sinLyapunov ((algo2Step Real.sin)^[k] ξ₀)) atTop (nhds 0) := by
    simpa using hW0.const_mul 2
  have hx1 : Tendsto (fun k ↦ ((algo2Step Real.sin)^[k] ξ₀).1) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (Real.continuous_sqrt.tendsto 0).comp h2W0)
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have hnorm := norm_sq_le_sinLyapunov ((algo2Step Real.sin)^[k] ξ₀)
    nlinarith [sq_nonneg (((algo2Step Real.sin)^[k] ξ₀).2)]
  have hx2 : Tendsto (fun k ↦ ((algo2Step Real.sin)^[k] ξ₀).2) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (Real.continuous_sqrt.tendsto 0).comp h2W0)
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have hnorm := norm_sq_le_sinLyapunov ((algo2Step Real.sin)^[k] ξ₀)
    nlinarith [sq_nonneg (((algo2Step Real.sin)^[k] ξ₀).1)]
  exact Tendsto.prodMk_nhds hx1 hx2

/-- Local exponential convergence to $(0, 0)$ of Algorithm 1 for $f(x) = -\cos(x)$ whenever
$W(2x_1^0 - x_2^0, -x_1^0 + x_2^0) \le \frac{9}{10}$. -/
theorem tendsto_algo1_sin_zero_of_lyapunov_le {x₀ : ℝ × ℝ}
    (hx₀ : sinLyapunov (conj12Map x₀) ≤ 9 / 10) :
    Tendsto (fun k ↦ (algo1Step Real.sin)^[k] x₀) atTop (nhds (0, 0)) := by
  have h2 := tendsto_algo2_sin_zero_of_lyapunov_le hx₀
  have hmap : ∀ k : ℕ,
      (algo1Step Real.sin)^[k] x₀ =
        conj12ContinuousLinearEquiv.symm ((algo2Step Real.sin)^[k] (conj12Map x₀)) := by
    intro k
    have hinv : inv12Map (conj12Map ((algo1Step Real.sin)^[k] x₀)) =
        (algo1Step Real.sin)^[k] x₀ := (conj12LinearEquiv ℝ).symm_apply_apply _
    change (algo1Step Real.sin)^[k] x₀ =
      inv12Map ((algo2Step Real.sin)^[k] (conj12Map x₀))
    rw [← iterate_conj12_algo1_algo2, hinv]
  simp_rw [hmap]
  have h0 : conj12ContinuousLinearEquiv.symm (0, 0) = (0, 0) := map_zero _
  rw [← h0]
  exact conj12ContinuousLinearEquiv.symm.continuous.continuousAt.tendsto.comp h2

/-- Local asymptotic stability of $(0, 0)$ for Algorithm 2 applied to $f(x) = -\cos(x)$ on the
Lyapunov sublevel basin $\{\xi \in \mathbb{R}^2 \mid W(\xi) \le \frac{9}{10}\}$. -/
theorem isAsymptoticallyStableOn_algo2_sin :
    IsAsymptoticallyStableOn (algo2Step Real.sin)
      {ξ : ℝ × ℝ | sinLyapunov ξ ≤ 9 / 10} (0, 0) :=
  ⟨by simpa only [Int.cast_zero, zero_mul] using isFixedPt_algo2_sin_pi_mul 0,
    fun _ hξ₀ ↦ tendsto_algo2_sin_zero_of_lyapunov_le hξ₀⟩

/-- Local asymptotic stability of $(0, 0)$ for Algorithm 1 applied to $f(x) = -\cos(x)$ on the
transformed Lyapunov sublevel basin. -/
theorem isAsymptoticallyStableOn_algo1_sin :
    IsAsymptoticallyStableOn (algo1Step Real.sin)
      {x : ℝ × ℝ | sinLyapunov (conj12Map x) ≤ 9 / 10} (0, 0) := by
  have h := (IsAsymptoticallyStableOn.of_isTopologicalConjugacy
    (isTopologicalConjugacy_algo1_algo2 Real.sin)
    (M := {x : ℝ × ℝ | sinLyapunov (conj12Map x) ≤ 9 / 10}) (xStar := (0, 0))).mpr
  have himg : conj12ContinuousLinearEquiv.toHomeomorph ''
      {x : ℝ × ℝ | sinLyapunov (conj12Map x) ≤ 9 / 10} =
      {ξ : ℝ × ℝ | sinLyapunov ξ ≤ 9 / 10} := by
    ext ξ; simp only [mem_image, mem_ofPred_eq]
    refine ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hξ ↦
      ⟨conj12ContinuousLinearEquiv.toHomeomorph.symm ξ, ?_,
        conj12ContinuousLinearEquiv.toHomeomorph.apply_symm_apply ξ⟩⟩
    rwa [show conj12Map (conj12ContinuousLinearEquiv.toHomeomorph.symm ξ) = ξ from
      conj12ContinuousLinearEquiv.toHomeomorph.apply_symm_apply ξ]
  rw [himg, show conj12ContinuousLinearEquiv.toHomeomorph (0, 0) = (0, 0) from
    map_zero conj12ContinuousLinearEquiv] at h
  exact h isAsymptoticallyStableOn_algo2_sin

end CosineCase

end Papers.arxiv_2209_06374
