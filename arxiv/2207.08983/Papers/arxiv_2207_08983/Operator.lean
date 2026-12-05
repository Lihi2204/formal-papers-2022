module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Guo, Duong H. Phong, "Uniform entropy
   and energy bounds for fully non-linear equations", arXiv:2207.08983 (v1),
   https://arxiv.org/abs/2207.08983. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.ComplexGeometricAnalysis.KHessianCone
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejComparison

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Admissible Nonlinear Cone Operators, $C^2$ Complex Hessians, and Linearized Operators

Foundational operators for Bin Guo and Duong H. Phong, *Uniform entropy and energy bounds for
fully non-linear equations* (`arXiv:2207.08983v1`):

1. **Admissible cone operators (`IsAdmissibleConeOperator`)**: symmetric open cones
   $\Gamma_n \subseteq \Gamma \subseteq \Gamma_1 \subset \mathbb{R}^n$ and symmetric,
   degree-$1$ homogeneous functions $f : \Gamma \to \mathbb{R}_+$ with
   $\partial f / \partial \lambda_j > 0$ and
   $\prod_{j=1}^n \partial f / \partial \lambda_j \ge \gamma > 0$, together with Euler's
   identity $\sum_{j=1}^n g_j \lambda_j = 1$ for normalized weights
   $g_j = f(\lambda)^{-1} \partial f / \partial \lambda_j$ and the Monge–Ampère witness.
2. **Pointwise $C^2$ complex Hessian (`c2IDelDelBarAt`, `c2PerturbedFormAt`)**: coordinate-free
   $J$-invariant real $(1,1)$-form $i\partial\bar{\partial}\varphi$ for any $C^2$ real function on a
   complex manifold, agreeing with `TauCeti.realIDelDelBar` on $C^\infty$ functions and satisfying
   the second-derivative maximum principle and convex composition inequality.
3. **Relative endomorphism, eigenvalues, and linearized operator (`relEndo`, `relEigenvalues`,
   `boxOp`)**: intrinsic Hermitian endomorphism $h_\varphi$ of $\omega_\varphi = \omega +
   i\partial\bar{\partial}\varphi$ relative to $\omega_X$, its eigenvalues $\lambda[h_\varphi]$,
   and the linearized operator $\Box_{\omega_\varphi} u = G^{i\bar{j}} u_{i\bar{j}}$ with its
   trace-determinant lower bound against auxiliary Kähler potentials.

## Main declarations

* `Papers.arxiv_2207_08983.IsAdmissibleConeOperator`,
  `Papers.arxiv_2207_08983.IsAdmissibleConeOperator.euler_identity`,
  `Papers.arxiv_2207_08983.IsAdmissibleConeOperator.normWeight`,
  `Papers.arxiv_2207_08983.mongeAmpere_isAdmissibleConeOperator`.
* `Papers.arxiv_2207_08983.c2IDelDelBarAt`,
  `Papers.arxiv_2207_08983.c2PerturbedFormAt`,
  `Papers.arxiv_2207_08983.c2IDelDelBarAt_nonpos_of_isMax`,
  `Papers.arxiv_2207_08983.le_c2IDelDelBarAt_scalar_comp`.
* `Papers.arxiv_2207_08983.relEndo`,
  `Papers.arxiv_2207_08983.relEigenvalues`,
  `Papers.arxiv_2207_08983.boxOp`,
  `Papers.arxiv_2207_08983.boxOp_perturbed_self_eq_one`,
  `Papers.arxiv_2207_08983.boxOp_smooth_potential_ge`.

## Source correspondence

* `main.tex`: Section 1, Section 2, Section 3.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Bundle Filter Finset MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace Papers.arxiv_2207_08983

/-! ### Part 1: Admissible Nonlinear Symmetric Cone Operators -/

section AdmissibleConeOperator

/-- Structural conditions (1)–(4) of Section 2 on a symmetric cone $\Gamma \subset \mathbb{R}^n$
and nonlinear operator $f : \Gamma \to \mathbb{R}_+$:
1. $\Gamma$ is a symmetric open cone with $\Gamma_n \subseteq \Gamma \subseteq \Gamma_1$.
2. $f$ is positive, symmetric, and homogeneous of degree $1$ on $\Gamma$.
3. $f$ is differentiable on $\Gamma$ with $\partial f / \partial \lambda_j > 0$ for each $j$.
4. $\prod_{j=1}^n \partial f(\lambda) / \partial \lambda_j \ge \gamma > 0$ on $\Gamma$. -/
structure IsAdmissibleConeOperator (n : ℕ) (Γ : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) (γ : ℝ) : Prop where
  /-- $\Gamma$ is open in $\mathbb{R}^n$. -/
  isOpen_cone : IsOpen Γ
  /-- $\Gamma$ is invariant under permutations of coordinates. -/
  perm_mem : ∀ (σ : Equiv.Perm (Fin n)) {lam : Fin n → ℝ}, lam ∈ Γ → (lam ∘ σ) ∈ Γ
  /-- $\Gamma$ is closed under positive scalar multiplication. -/
  smul_mem : ∀ {c : ℝ}, 0 < c → ∀ {lam : Fin n → ℝ}, lam ∈ Γ → (fun i ↦ c * lam i) ∈ Γ
  /-- $\Gamma$ contains the positive orthant $\Gamma_n$. -/
  gardingSelf_subset : GardingCone n n ⊆ Γ
  /-- $\Gamma$ is contained in the half-space $\Gamma_1$. -/
  subset_gardingOne : Γ ⊆ GardingCone n 1
  /-- $f$ takes strictly positive values on $\Gamma$. -/
  pos_on : ∀ {lam : Fin n → ℝ}, lam ∈ Γ → 0 < f lam
  /-- $f$ is symmetric on $\Gamma$. -/
  symm_on : ∀ (σ : Equiv.Perm (Fin n)) {lam : Fin n → ℝ}, lam ∈ Γ → f (lam ∘ σ) = f lam
  /-- $f$ is homogeneous of degree $1$ on $\Gamma$. -/
  homog_on : ∀ {c : ℝ}, 0 < c → ∀ {lam : Fin n → ℝ}, lam ∈ Γ → f (fun i ↦ c * lam i) = c * f lam
  /-- $f$ is Fréchet differentiable on $\Gamma$. -/
  diff_on : DifferentiableOn ℝ f Γ
  /-- Every partial derivative $\partial f / \partial \lambda_j$ is strictly positive on
  $\Gamma$. -/
  partial_pos : ∀ {lam : Fin n → ℝ}, lam ∈ Γ →
    ∀ j : Fin n, 0 < fderiv ℝ f lam (Pi.single j 1)
  /-- The ellipticity lower bound constant $\gamma$ is strictly positive. -/
  gamma_pos : 0 < γ
  /-- Determinant product lower bound $\prod_{j=1}^n \partial f / \partial \lambda_j \ge \gamma$. -/
  prod_partial_ge : ∀ {lam : Fin n → ℝ}, lam ∈ Γ →
    γ ≤ ∏ j : Fin n, fderiv ℝ f lam (Pi.single j 1)

/-- **Euler's homogeneous function identity**: for any admissible degree-$1$ homogeneous operator
`f` and `lam ∈ Γ`, `∑ j, lam j * (∂f/∂λ_j)(lam) = f lam`. -/
theorem IsAdmissibleConeOperator.euler_identity {n : ℕ} {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {γ : ℝ} (hOp : IsAdmissibleConeOperator n Γ f γ)
    {lam : Fin n → ℝ} (hlam : lam ∈ Γ) :
    ∑ j : Fin n, lam j * fderiv ℝ f lam (Pi.single j 1) = f lam := by
  let ray : ℝ → (Fin n → ℝ) := fun t ↦ fun i ↦ t * lam i
  have hray_at1 : ray 1 = lam := by ext i; simp [ray]
  have hray_has : HasDerivAt ray lam 1 := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y • lam) ((1 : ℝ) • lam) 1 :=
      (hasDerivAt_id (1 : ℝ)).smul_const lam
    rw [one_smul] at h1; exact h1
  have hf_diff1 : DifferentiableAt ℝ f (ray 1) := by
    rw [hray_at1]; exact hOp.diff_on.differentiableAt (hOp.isOpen_cone.mem_nhds hlam)
  have hcomp_deriv : HasDerivAt (f ∘ ray) (fderiv ℝ f lam lam) 1 := by
    have h1 := hf_diff1.hasFDerivAt.comp_hasDerivAt 1 hray_has
    exact hray_at1.symm ▸ h1
  have hev : (f ∘ ray) =ᶠ[𝓝 (1 : ℝ)] fun t ↦ t * f lam := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    exact hOp.homog_on ht hlam
  have hlin_deriv : HasDerivAt (fun t : ℝ ↦ t * f lam) (f lam) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (f lam)
  have hderiv_eq : fderiv ℝ f lam lam = f lam :=
    (hcomp_deriv.congr_of_eventuallyEq hev.symm).unique hlin_deriv
  have hlam_sum : lam = ∑ j : Fin n, lam j • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  calc ∑ j : Fin n, lam j * fderiv ℝ f lam (Pi.single j 1)
      = ∑ j : Fin n, fderiv ℝ f lam (lam j • Pi.single j (1 : ℝ)) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
    _ = fderiv ℝ f lam (∑ j : Fin n, lam j • Pi.single j (1 : ℝ)) := by rw [← map_sum]
    _ = fderiv ℝ f lam lam := by rw [← hlam_sum]
    _ = f lam := hderiv_eq

/-- Normalized linearized weights $g_j(\lambda) = f(\lambda)^{-1} \partial f(\lambda) / \partial
\lambda_j$ appearing in $G^{i\bar{j}} = \partial \log f / \partial h_{i\bar{j}}$. -/
def IsAdmissibleConeOperator.normWeight {n : ℕ} {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {γ : ℝ} (_ : IsAdmissibleConeOperator n Γ f γ)
    (lam : Fin n → ℝ) (j : Fin n) : ℝ :=
  (f lam)⁻¹ * fderiv ℝ f lam (Pi.single j 1)

/-- Each normalized linearized weight `normWeight hOp lam j` is strictly positive on `Γ`. -/
theorem IsAdmissibleConeOperator.normWeight_pos {n : ℕ} {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {γ : ℝ} (hOp : IsAdmissibleConeOperator n Γ f γ)
    {lam : Fin n → ℝ} (hlam : lam ∈ Γ) (j : Fin n) :
    0 < hOp.normWeight lam j :=
  mul_pos (inv_pos.mpr (hOp.pos_on hlam)) (hOp.partial_pos hlam j)

/-- Euler normalization `∑ j, g_j(λ) * λ_j = 1` for `λ ∈ Γ`. -/
theorem IsAdmissibleConeOperator.sum_normWeight_mul_eq_one {n : ℕ} {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {γ : ℝ} (hOp : IsAdmissibleConeOperator n Γ f γ)
    {lam : Fin n → ℝ} (hlam : lam ∈ Γ) :
    ∑ j : Fin n, hOp.normWeight lam j * lam j = 1 := by
  have hf_pos : 0 < f lam := hOp.pos_on hlam
  calc ∑ j : Fin n, hOp.normWeight lam j * lam j
      = (f lam)⁻¹ * ∑ j : Fin n, lam j * fderiv ℝ f lam (Pi.single j 1) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            dsimp only [IsAdmissibleConeOperator.normWeight]; ring
    _ = (f lam)⁻¹ * f lam := by rw [hOp.euler_identity hlam]
    _ = 1 := inv_mul_cancel₀ hf_pos.ne'

/-- Determinant product lower bound `∏ j, g_j(λ) ≥ γ / f(λ)^n`. -/
theorem IsAdmissibleConeOperator.prod_normWeight_ge {n : ℕ} {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {γ : ℝ} (hOp : IsAdmissibleConeOperator n Γ f γ)
    {lam : Fin n → ℝ} (hlam : lam ∈ Γ) :
    γ / f lam ^ n ≤ ∏ j : Fin n, hOp.normWeight lam j := by
  have hf_pos : 0 < f lam := hOp.pos_on hlam
  have hpow : ((f lam)⁻¹) ^ n = ∏ _ : Fin n, (f lam)⁻¹ := by simp
  calc γ / f lam ^ n
      = ((f lam)⁻¹) ^ n * γ := by rw [div_eq_mul_inv, inv_pow, mul_comm]
    _ ≤ ((f lam)⁻¹) ^ n * ∏ j : Fin n, fderiv ℝ f lam (Pi.single j 1) :=
          mul_le_mul_of_nonneg_left (hOp.prod_partial_ge hlam) (by positivity)
    _ = ∏ j : Fin n, hOp.normWeight lam j := by rw [hpow, ← Finset.prod_mul_distrib]; rfl

/-- **Complex Monge–Ampère operator witness**: $f(\lambda) = (\prod_{j=1}^n \lambda_j)^{1/n}$ on
$\Gamma_n = \{\lambda : \forall j, \lambda_j > 0\}$ satisfies all conditions (1)–(4) with
$\gamma = n^{-n} > 0$ for every $n \ge 1$. -/
theorem mongeAmpere_isAdmissibleConeOperator {n : ℕ} (hn : 0 < n) :
    IsAdmissibleConeOperator n (GardingCone n n)
      (fun lam ↦ (∏ j : Fin n, lam j) ^ ((1 : ℝ) / n)) ((n : ℝ)⁻¹ ^ n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let f : (Fin n → ℝ) → ℝ := fun lam ↦ (∏ j : Fin n, lam j) ^ ((1 : ℝ) / n)
  have hopen : IsOpen (GardingCone n n) := by
    have heq : GardingCone n n = ⋂ j : Fin n, {lam : Fin n → ℝ | 0 < lam j} := by
      ext lam; rw [mem_gardingCone_self_iff]; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply j)
  have hprod_pos {lam : Fin n → ℝ} (hlam : lam ∈ GardingCone n n) : 0 < ∏ j : Fin n, lam j :=
    Finset.prod_pos (f := lam) fun j _ ↦ (mem_gardingCone_self_iff.mp hlam) j
  have hdiff_prod : Differentiable ℝ (fun lam : Fin n → ℝ ↦ ∏ j : Fin n, lam j) := by
    suffices ∀ s : Finset (Fin n), Differentiable ℝ (fun lam : Fin n → ℝ ↦ ∏ j ∈ s, lam j) from
      this Finset.univ
    intro s
    induction s using Finset.cons_induction with
    | empty => simp only [Finset.prod_empty]; exact differentiable_const (1 : ℝ)
    | cons a s ha ih => simp_rw [Finset.prod_cons]; exact (differentiable_apply a).mul ih
  have hf_diff : DifferentiableOn ℝ f (GardingCone n n) := fun lam hlam ↦
    ((hdiff_prod lam).rpow_const (Or.inl (hprod_pos hlam).ne')).differentiableWithinAt
  have hpartial {lam : Fin n → ℝ} (hlam : lam ∈ GardingCone n n) (j : Fin n) :
      fderiv ℝ f lam (Pi.single j 1) = (n : ℝ)⁻¹ * (lam j)⁻¹ * f lam := by
    have hj_pos : 0 < lam j := (mem_gardingCone_self_iff.mp hlam) j
    let line : ℝ → (Fin n → ℝ) := fun t ↦ lam + t • Pi.single j 1
    have hline_has : HasDerivAt line (Pi.single j 1) 0 := by
      simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add lam
    have hline0 : line 0 = lam := by simp [line]
    have hcomp : HasDerivAt (f ∘ line) (fderiv ℝ f lam (Pi.single j 1)) 0 := by
      have hf0 : DifferentiableAt ℝ f (line 0) := by
        rw [hline0]; exact hf_diff.differentiableAt (hopen.mem_nhds hlam)
      have h1 := hf0.hasFDerivAt.comp_hasDerivAt 0 hline_has
      rwa [hline0] at h1
    have hprod_line (t : ℝ) :
        ∏ i : Fin n, line t i = (lam j + t) * ∏ i ∈ Finset.univ.erase j, lam i := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      congr 1
      · simp [line]
      · exact Finset.prod_congr rfl fun i hi ↦ by
          simp [line, Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1]
    let c₀ : ℝ := ∏ i ∈ Finset.univ.erase j, lam i
    have hc₀_pos : 0 < c₀ :=
      Finset.prod_pos fun (i : Fin n) (_ : i ∈ Finset.univ.erase j) ↦
        (mem_gardingCone_self_iff.mp hlam) i
    have hprod_eq : ∏ i : Fin n, lam i = lam j * c₀ :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    have hfn_eq : (f ∘ line) = fun t ↦ ((lam j + t) * c₀) ^ ((1 : ℝ) / n) := by
      funext t; dsimp only [Function.comp_apply, f]; rw [hprod_line t]
    have hbase_has : HasDerivAt (fun t : ℝ ↦ (lam j + t) * c₀) c₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (lam j)).mul_const c₀
    have hpow_has : HasDerivAt (fun t : ℝ ↦ ((lam j + t) * c₀) ^ ((1 : ℝ) / n))
        (((1 : ℝ) / n) * ((lam j + 0) * c₀) ^ ((1 : ℝ) / n - 1) * c₀) 0 := by
      convert hbase_has.rpow_const (Or.inl (mul_pos (by linarith) hc₀_pos).ne') using 1; ring
    have hval : fderiv ℝ f lam (Pi.single j 1) =
        ((1 : ℝ) / n) * (lam j * c₀) ^ ((1 : ℝ) / n - 1) * c₀ := by
      rw [hfn_eq] at hcomp; simpa using hcomp.unique hpow_has
    rw [hval, ← hprod_eq, Real.rpow_sub (hprod_pos hlam), Real.rpow_one]
    have hne_prod : (∏ i : Fin n, lam i) ≠ 0 := (hprod_pos hlam).ne'
    have hne_lam : lam j ≠ 0 := hj_pos.ne'
    have hne_c₀ : c₀ ≠ 0 := hc₀_pos.ne'
    dsimp only [f]
    rw [hprod_eq] at hne_prod ⊢
    calc 1 / (n : ℝ) * ((lam j * c₀) ^ ((1 : ℝ) / n) / (lam j * c₀)) * c₀
        = (n : ℝ)⁻¹ * (lam j)⁻¹ * (lam j * c₀) ^ ((1 : ℝ) / n) * (c₀ * c₀⁻¹) := by
          simp only [div_eq_mul_inv, mul_inv_rev]; ring
      _ = (n : ℝ)⁻¹ * (lam j)⁻¹ * (lam j * c₀) ^ ((1 : ℝ) / n) := by
          rw [mul_inv_cancel₀ hne_c₀, mul_one]
  refine
    { isOpen_cone := hopen
      perm_mem := fun σ {lam} hlam ↦ mem_gardingCone_self_iff.mpr fun j ↦
        (mem_gardingCone_self_iff.mp hlam) (σ j)
      smul_mem := fun {c} hc {lam} hlam ↦ smul_mem_gardingCone hc hlam
      gardingSelf_subset := Subset.rfl
      subset_gardingOne := gardingCone_mono hn
      pos_on := fun hlam ↦ Real.rpow_pos_of_pos (hprod_pos hlam) _
      symm_on := fun σ {lam} _ ↦ (by congr 1; exact Equiv.prod_comp σ lam)
      homog_on := fun {c} hc {lam} hlam ↦ by
        change (∏ j : Fin n, c * lam j) ^ ((1 : ℝ) / n) =
          c * (∏ j : Fin n, lam j) ^ ((1 : ℝ) / n)
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Real.mul_rpow (pow_nonneg hc.le n) (hprod_pos hlam).le,
          ← Real.rpow_natCast c n, ← Real.rpow_mul hc.le]
        have hexp : (n : ℝ) * ((1 : ℝ) / n) = 1 := by field_simp [hn_pos.ne']
        rw [hexp, Real.rpow_one]
      diff_on := hf_diff
      partial_pos := fun hlam j ↦ by
        rw [hpartial hlam j]
        have hj := (mem_gardingCone_self_iff.mp hlam) j
        have hf := Real.rpow_pos_of_pos (hprod_pos hlam) ((1 : ℝ) / n)
        positivity
      gamma_pos := by positivity
      prod_partial_ge := fun {lam} hlam ↦ by
        rw [Finset.prod_congr rfl fun j _ ↦ hpartial hlam j,
          Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hinv_prod : (∏ j : Fin n, (lam j)⁻¹) = (∏ j : Fin n, lam j)⁻¹ := by
          simp [Finset.prod_inv_distrib]
        have hf_pow : f lam ^ n = ∏ j : Fin n, lam j := by
          dsimp only [f]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hprod_pos hlam).le]
          have hexp : ((1 : ℝ) / n) * (n : ℝ) = 1 := by field_simp [hn_pos.ne']
          rw [hexp, Real.rpow_one]
        rw [hinv_prod, hf_pow, mul_assoc, inv_mul_cancel₀ (hprod_pos hlam).ne', mul_one] }

end AdmissibleConeOperator

/-! ### Part 2: Pointwise $C^2$ Complex Hessian and Maximum Principle -/

section C2ComplexHessian

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- Pointwise real $(1,1)$-form `(i∂∂̄ φ)_x` for a $C^2$ real function `φ : X → ℝ`, defined in the
preferred holomorphic chart at `x` via `TauCeti.leviForm` so that it agrees identically with
`TauCeti.realIDelDelBar` when `φ` is $C^\infty$. -/
def c2IDelDelBarAt (φ : X → ℝ) (x : X) :
    TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ :=
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun w ↦
            (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x) u w).im -
              (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x) w u).im
          map_add' := fun w₁ w₂ ↦ by simp [Complex.add_im]; ring
          map_smul' := fun c w ↦ by
            rw [← Complex.coe_smul, map_smul, map_smulₛₗ, LinearMap.smul_apply,
              RingHom.id_apply, Complex.conj_ofReal,
              smul_eq_mul, smul_eq_mul, smul_eq_mul,
              Complex.mul_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
            ring }
      map_add' := fun u₁ u₂ ↦ by ext w; simp [Complex.add_im]; ring
      map_smul' := fun c u ↦ by
        ext w
        change (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm)
            (extChartAt 𝓘(ℂ, E) x x) (c • u) w).im -
          (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm)
            (extChartAt 𝓘(ℂ, E) x x) w (c • u)).im =
          c * ((leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm)
              (extChartAt 𝓘(ℂ, E) x x) u w).im -
            (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm)
              (extChartAt 𝓘(ℂ, E) x x) w u).im)
        rw [← Complex.coe_smul, map_smulₛₗ, LinearMap.smul_apply, map_smul,
          Complex.conj_ofReal,
          smul_eq_mul, smul_eq_mul,
          Complex.mul_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring }
  let alt : E [⋀^Fin 2]→ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ B (v 0) (v 1)
      map_update_add' := fun m i a b ↦ by
        fin_cases i
        · simp [map_add, LinearMap.add_apply]
        · simp [map_add]
      map_update_smul' := fun m i c a ↦ by
        fin_cases i
        · simp [map_smul, LinearMap.smul_apply]
        · simp [map_smul]
      map_eq_zero_of_eq' := fun m i j hij hne ↦ by
        have h01 : m 0 = m 1 := by
          fin_cases i <;> fin_cases j <;> simp_all
        change (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm)
            (extChartAt 𝓘(ℂ, E) x x) (m 0) (m 1)).im -
          (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm)
            (extChartAt 𝓘(ℂ, E) x x) (m 1) (m 0)).im = 0
        rw [h01, sub_self] }
  let Bc : E →L[ℝ] (E →L[ℝ] ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ LinearMap.toContinuousLinearMap (B u)
        map_add' := fun u₁ u₂ ↦ by ext w; simp [map_add]
        map_smul' := fun c u ↦ by ext w; simp [map_smul] }
  alt.mkContinuous ‖Bc‖ fun m ↦ by
    rw [Fin.prod_univ_two, ← mul_assoc]
    change ‖Bc (m 0) (m 1)‖ ≤ ‖Bc‖ * ‖m 0‖ * ‖m 1‖
    exact ((Bc (m 0)).le_opNorm (m 1)).trans
      (mul_le_mul_of_nonneg_right (Bc.le_opNorm (m 0)) (norm_nonneg (m 1)))

variable {E}

omit [FiniteDimensional ℂ E] in
private theorem contDiffAt_comp_extChartAt_symm {φ : X → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 φ) (x : X) :
    ContDiffAt ℝ 2 (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x) := by
  have hsm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (φ ∘ (extChartAt 𝓘(ℝ, E) x).symm)
      (extChartAt 𝓘(ℝ, E) x).target :=
    hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)
  exact ((contMDiffOn_iff_contDiffOn.mp hsm) _ (mem_extChartAt_target x)).contDiffAt
    ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))

/-- On a diagonal pair `![v, J x v]`, `c2IDelDelBarAt E φ x` evaluates to
`2 * (leviForm (φ ∘ e⁻¹) (e x) v v).re`. -/
theorem c2IDelDelBarAt_apply_J (φ : X → ℝ) (x : X) (v : TangentSpace 𝓘(ℝ, E) x) :
    c2IDelDelBarAt E φ x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v] =
      2 * (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm)
        (extChartAt 𝓘(ℂ, E) x x) (v : E) (v : E)).re := by
  let vE : E := v
  dsimp only [c2IDelDelBarAt]
  change (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x) vE
      ((SmoothAlmostComplexStructure.ofComplexManifold E X x v :
        TangentSpace 𝓘(ℝ, E) x) : E)).im -
    (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x)
      ((SmoothAlmostComplexStructure.ofComplexManifold E X x v :
        TangentSpace 𝓘(ℝ, E) x) : E) vE).im =
    2 * (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x) vE vE).re
  rw [SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x v]
  change (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x) vE
      (Complex.I • vE)).im -
    (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x)
      (Complex.I • vE) vE).im =
    2 * (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x) vE vE).re
  rw [map_smul, map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply,
    Complex.star_def, Complex.conj_I, smul_eq_mul, smul_eq_mul, Complex.mul_im, Complex.mul_im]
  simp only [Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
  ring

/-- `c2IDelDelBarAt` is `J`-invariant at every point `x`. -/
theorem c2IDelDelBarAt_invariant (φ : X → ℝ) (x : X) (u w : TangentSpace 𝓘(ℝ, E) x) :
    c2IDelDelBarAt E φ x
      ![SmoothAlmostComplexStructure.ofComplexManifold E X x u,
        SmoothAlmostComplexStructure.ofComplexManifold E X x w] =
      c2IDelDelBarAt E φ x ![u, w] := by
  let uE : E := u
  let wE : E := w
  dsimp only [c2IDelDelBarAt]
  change (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x)
      ((SmoothAlmostComplexStructure.ofComplexManifold E X x u :
        TangentSpace 𝓘(ℝ, E) x) : E)
      ((SmoothAlmostComplexStructure.ofComplexManifold E X x w :
        TangentSpace 𝓘(ℝ, E) x) : E)).im -
    (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x)
      ((SmoothAlmostComplexStructure.ofComplexManifold E X x w :
        TangentSpace 𝓘(ℝ, E) x) : E)
      ((SmoothAlmostComplexStructure.ofComplexManifold E X x u :
        TangentSpace 𝓘(ℝ, E) x) : E)).im = _
  rw [SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x u,
    SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x w]
  change (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x)
      (Complex.I • uE) (Complex.I • wE)).im -
    (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x)
      (Complex.I • wE) (Complex.I • uE)).im = _
  have hterm (a b : E) :
      (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x)
        (Complex.I • a) (Complex.I • b)) =
      (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x) a b) := by
    rw [(leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x)).map_smulₛₗ,
      LinearMap.smul_apply, map_smul, starRingEnd_apply,
      Complex.star_def, Complex.conj_I, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      show (-Complex.I) * Complex.I = (1 : ℂ) by simp, one_mul]
  rw [hterm uE wE, hterm wE uE]
  rfl

/-- Agreement of `c2IDelDelBarAt` with `TauCeti.realIDelDelBar` for smooth functions. -/
theorem c2IDelDelBarAt_eq_realIDelDelBar (φ : C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ, ℝ), ℝ⟯) (x : X) :
    c2IDelDelBarAt E φ x = (realIDelDelBar E φ).1 x := by
  ext v
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv]
  have hself : RoughForm.inChartAt (realIDelDelBar E φ).1 x (extChartAt 𝓘(ℂ, E) x x) =
      (realIDelDelBar E φ).1 x :=
    RoughForm.inChartAt_extChartAt_self (realIDelDelBar E φ).1 x
  change c2IDelDelBarAt E (⇑φ) x ![v 0, v 1] = ((realIDelDelBar E φ).1 x) ![v 0, v 1]
  rw [← hself]
  have hc2 := contDiffAt_comp_extChartAt_symm (φ.contMDiff.of_le (by simp)) x
  have hsym := (isSymm_leviForm hc2).eq (v 1 : E) (v 0 : E)
  have him_sym : (leviForm ((⇑φ) ∘ (extChartAt 𝓘(ℂ, E) x).symm)
      (extChartAt 𝓘(ℂ, E) x x) (v 1 : E) (v 0 : E)).im =
    -(leviForm ((⇑φ) ∘ (extChartAt 𝓘(ℂ, E) x).symm)
      (extChartAt 𝓘(ℂ, E) x x) (v 0 : E) (v 1 : E)).im := by
    have h1 := congrArg Complex.im hsym
    rw [Complex.conj_im] at h1
    linarith
  dsimp only [c2IDelDelBarAt]
  change (leviForm ((⇑φ) ∘ (extChartAt 𝓘(ℂ, E) x).symm)
      (extChartAt 𝓘(ℂ, E) x x) (v 0 : E) (v 1 : E)).im -
    (leviForm ((⇑φ) ∘ (extChartAt 𝓘(ℂ, E) x).symm)
      (extChartAt 𝓘(ℂ, E) x x) (v 1 : E) (v 0 : E)).im =
    RoughForm.inChartAt (realIDelDelBar E φ).1 x (extChartAt 𝓘(ℂ, E) x x) ![v 0, v 1]
  rw [him_sym, realIDelDelBar_inChartAt_eval φ x (mem_extChartAt_target x) (v 0 : E) (v 1 : E)]
  ring

/-- `c2IDelDelBarAt` vanishes on constant functions. -/
theorem c2IDelDelBarAt_const (c : ℝ) (x : X) :
    c2IDelDelBarAt E (fun _ : X ↦ c) x = 0 := by
  have heq : c2IDelDelBarAt E (fun _ : X ↦ c) x =
      c2IDelDelBarAt E (ContMDiffMap.const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ)) (n := ∞) c) x := rfl
  rw [heq, c2IDelDelBarAt_eq_realIDelDelBar, realIDelDelBar_const]
  rfl

/-- Additivity of `c2IDelDelBarAt` for $C^2$ functions. -/
theorem c2IDelDelBarAt_add {φ₁ φ₂ : X → ℝ}
    (h₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 φ₁) (h₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 φ₂) (x : X) :
    c2IDelDelBarAt E (fun y ↦ φ₁ y + φ₂ y) x =
      c2IDelDelBarAt E φ₁ x + c2IDelDelBarAt E φ₂ x := by
  ext v
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv]
  set e := extChartAt 𝓘(ℂ, E) x
  set z₀ := e x
  let v₀ : E := v 0
  let v₁ : E := v 1
  have hcomp : (fun y ↦ φ₁ y + φ₂ y) ∘ e.symm = (φ₁ ∘ e.symm) + (φ₂ ∘ e.symm) := rfl
  simp only [c2IDelDelBarAt]
  change (leviForm ((fun y ↦ φ₁ y + φ₂ y) ∘ e.symm) z₀ v₀ v₁).im -
      (leviForm ((fun y ↦ φ₁ y + φ₂ y) ∘ e.symm) z₀ v₁ v₀).im =
    ((leviForm (φ₁ ∘ e.symm) z₀ v₀ v₁).im - (leviForm (φ₁ ∘ e.symm) z₀ v₁ v₀).im) +
      ((leviForm (φ₂ ∘ e.symm) z₀ v₀ v₁).im - (leviForm (φ₂ ∘ e.symm) z₀ v₁ v₀).im)
  rw [hcomp, leviForm_add (contDiffAt_comp_extChartAt_symm h₁ x)
    (contDiffAt_comp_extChartAt_symm h₂ x), LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.add_apply, LinearMap.add_apply, Complex.add_im, Complex.add_im]
  ring

omit [IsManifold 𝓘(ℂ, E) ∞ X] in
/-- Real scalar homogeneity of `c2IDelDelBarAt`. -/
theorem c2IDelDelBarAt_smul (c : ℝ) {φ : X → ℝ} (x : X) :
    c2IDelDelBarAt E (fun y ↦ c * φ y) x = c • c2IDelDelBarAt E φ x := by
  ext v
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv]
  set e := extChartAt 𝓘(ℂ, E) x
  set z₀ := e x
  let v₀ : E := v 0
  let v₁ : E := v 1
  have hcomp : (fun y ↦ c * φ y) ∘ e.symm = c • (φ ∘ e.symm) := rfl
  simp only [c2IDelDelBarAt]
  change (leviForm ((fun y ↦ c * φ y) ∘ e.symm) z₀ v₀ v₁).im -
      (leviForm ((fun y ↦ c * φ y) ∘ e.symm) z₀ v₁ v₀).im =
    c * ((leviForm (φ ∘ e.symm) z₀ v₀ v₁).im - (leviForm (φ ∘ e.symm) z₀ v₁ v₀).im)
  rw [hcomp, leviForm_smul c (φ ∘ e.symm) z₀, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.smul_apply]
  simp only [smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Subtraction law for `c2IDelDelBarAt` on $C^2$ functions. -/
theorem c2IDelDelBarAt_sub {φ₁ φ₂ : X → ℝ}
    (h₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 φ₁) (h₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 φ₂) (x : X) :
    c2IDelDelBarAt E (fun y ↦ φ₁ y - φ₂ y) x =
      c2IDelDelBarAt E φ₁ x - c2IDelDelBarAt E φ₂ x := by
  have heq : (fun y ↦ φ₁ y - φ₂ y) = fun y ↦ φ₁ y + ((fun _ : X ↦ (-1 : ℝ)) * φ₂) y := by
    funext y; simp [sub_eq_add_neg]
  rw [heq, c2IDelDelBarAt_add h₁ (contMDiff_const.mul h₂) x]
  change c2IDelDelBarAt E φ₁ x + c2IDelDelBarAt E (fun y ↦ (-1 : ℝ) * φ₂ y) x = _
  rw [c2IDelDelBarAt_smul (-1) x, neg_one_smul, sub_eq_add_neg]

/-- **Second derivative maximum principle for $C^2$ functions**: if `φ` is $C^2$ and attains its
global maximum at `x₀`, then `(i∂∂̄ φ)_{x₀}(v, J_{x₀} v) ≤ 0` for all `v`. -/
theorem c2IDelDelBarAt_nonpos_of_isMax {φ : X → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 φ) {x₀ : X} (hmax : ∀ y : X, φ y ≤ φ x₀)
    (v : TangentSpace 𝓘(ℝ, E) x₀) :
    c2IDelDelBarAt E φ x₀ ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x₀ v] ≤ 0 := by
  rw [c2IDelDelBarAt_apply_J φ x₀ v]
  set e := extChartAt 𝓘(ℂ, E) x₀
  set z₀ := e x₀
  have hf_max : IsLocalMax (φ ∘ e.symm) z₀ := by
    refine Filter.eventually_of_mem ((isOpen_extChartAt_target x₀).mem_nhds
      (mem_extChartAt_target x₀)) fun y _ ↦ ?_
    change φ (e.symm y) ≤ φ (e.symm z₀)
    rw [e.left_inv (mem_extChartAt_source x₀)]
    exact hmax _
  exact mul_nonpos_of_nonneg_of_nonpos zero_le_two
    (re_leviForm_nonpos_of_isLocalMax (contDiffAt_comp_extChartAt_symm hφ x₀) hf_max (v : E))

/-- **Convex scalar composition inequality**: if `h : ℝ → ℝ` is $C^2$ near `ψ x₀` with
`h''(ψ x₀) ≥ 0` and `ψ` is $C^2$, then
`h'(ψ x₀) * (i∂∂̄ ψ)_{x₀}(v, J v) ≤ (i∂∂̄ (h ∘ ψ))_{x₀}(v, J v)`. -/
theorem le_c2IDelDelBarAt_scalar_comp {h : ℝ → ℝ} {ψ : X → ℝ} {x₀ : X}
    (hh : ContDiffAt ℝ 2 h (ψ x₀)) (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 ψ)
    (hh2 : 0 ≤ iteratedDeriv 2 h (ψ x₀)) (v : TangentSpace 𝓘(ℝ, E) x₀) :
    deriv h (ψ x₀) *
        c2IDelDelBarAt E ψ x₀ ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x₀ v] ≤
      c2IDelDelBarAt E (fun y ↦ h (ψ y)) x₀
        ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x₀ v] := by
  rw [c2IDelDelBarAt_apply_J ψ x₀ v, c2IDelDelBarAt_apply_J (fun y ↦ h (ψ y)) x₀ v]
  set e := extChartAt 𝓘(ℂ, E) x₀
  set z₀ := e x₀
  have hz₀_val : (ψ ∘ e.symm) z₀ = ψ x₀ := by
    simp only [Function.comp_apply, z₀, e.left_inv (mem_extChartAt_source x₀)]
  have hh_c2 : ContDiffAt ℝ 2 h ((ψ ∘ e.symm) z₀) := hz₀_val.symm ▸ hh
  have hhh2 : 0 ≤ iteratedDeriv 2 h ((ψ ∘ e.symm) z₀) := hz₀_val.symm ▸ hh2
  have hle := le_re_leviForm_scalar_comp_apply_self
    hh_c2 (contDiffAt_comp_extChartAt_symm hψ x₀) hhh2 (v : E)
  rw [hz₀_val] at hle
  change deriv h (ψ x₀) * (2 * (leviForm (ψ ∘ e.symm) z₀ (v : E) (v : E)).re) ≤
    2 * (leviForm (h ∘ (ψ ∘ e.symm)) z₀ (v : E) (v : E)).re
  linarith

variable (E)

/-- Pointwise perturbed $(1,1)$-form
$\omega_\varphi(x) = \omega(x) + (i\partial\bar{\partial}\varphi)_x$ for a $C^2$ function
`φ : X → ℝ`. -/
def c2PerturbedFormAt (ω₀ : SmoothTwoForm 𝓘(ℝ, E) X) (φ : X → ℝ) (x : X) :
    TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ :=
  ω₀.1 x + c2IDelDelBarAt E φ x

variable {E}

/-- `c2PerturbedFormAt` agrees with `ω₀.perturbedForm ψ` when `ψ` is smooth. -/
theorem c2PerturbedFormAt_eq_perturbedForm (ω₀ : SmoothTwoForm 𝓘(ℝ, E) X)
    (ψ : C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ, ℝ), ℝ⟯) (x : X) :
    c2PerturbedFormAt E ω₀ ψ x = (ω₀.perturbedForm ψ).1 x := by
  simp [c2PerturbedFormAt, SmoothTwoForm.perturbedForm_def, c2IDelDelBarAt_eq_realIDelDelBar]

/-- `c2PerturbedFormAt` is $J$-invariant when `ω₀` is $J$-invariant. -/
theorem c2PerturbedFormAt_invariant {ω₀ : SmoothTwoForm 𝓘(ℝ, E) X}
    (hω : ω₀.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (φ : X → ℝ) (x : X) (u w : TangentSpace 𝓘(ℝ, E) x) :
    c2PerturbedFormAt E ω₀ φ x
      ![SmoothAlmostComplexStructure.ofComplexManifold E X x u,
        SmoothAlmostComplexStructure.ofComplexManifold E X x w] =
      c2PerturbedFormAt E ω₀ φ x ![u, w] := by
  have hω_uw := SmoothTwoForm.invariant_iff.mp hω x u w
  simp only [c2PerturbedFormAt, ContinuousAlternatingMap.add_apply, ← SmoothBundleForm.eval₂_apply]
  rw [hω_uw, c2IDelDelBarAt_invariant φ x u w]

end C2ComplexHessian

/-! ### Part 3: Relative Endomorphism, Eigenvalues, and Linearized Operator -/

section RelativeEndomorphismAndBox

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {ωX : SmoothTwoForm 𝓘(ℝ, E) X}

/-- The complex tangent space at `x` has complex dimension `n`. -/
lemma finrank_complex_tangent (hωX : ωX.IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (x : X) :
    let _ := kahlerRiemannianBundle hωX
    let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hωX x
    Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) = n := by
  let _ := kahlerRiemannianBundle hωX
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hωX x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hωX x
  have : IsScalarTower ℝ ℂ (TangentSpace 𝓘(ℝ, E) x) :=
    AlmostComplexStructure.complexInnerProductSpace_isScalarTower _ _
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hmul : 2 * Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) := by
    simpa [Complex.finrank_real_complex] using
      Module.finrank_mul_finrank ℝ ℂ (TangentSpace 𝓘(ℝ, E) x)
  have hR : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 2 * n := by
    change Module.finrank ℝ E = 2 * n
    exact (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  omega

/-- Intrinsic $\mathbb{C}$-linear self-adjoint relative endomorphism $(h_A)^j{}_k =
\omega_X^{j\bar{m}} A_{\bar{m}k}$ on $T_x X$ representing a $J_X$-invariant real $(1,1)$-form `A`
with respect to the Kähler metric $\omega_X$. -/
def relEndo (hωX : ωX.IsKahler E) (x : X)
    (A : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
    (hA : ∀ u w : TangentSpace 𝓘(ℝ, E) x,
      A ![SmoothAlmostComplexStructure.ofComplexManifold E X x u,
          SmoothAlmostComplexStructure.ofComplexManifold E X x w] = A ![u, w]) :
    let _ := kahlerRiemannianBundle hωX
    let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hωX x
    TangentSpace 𝓘(ℝ, E) x →ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x :=
  let _ := kahlerRiemannianBundle hωX
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hωX x
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) x
  let toDualR := InnerProductSpace.toDual ℝ (TangentSpace 𝓘(ℝ, E) x)
  let J := SmoothAlmostComplexStructure.ofComplexManifold E X
  let φ : TangentSpace 𝓘(ℝ, E) x → TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ := fun u ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ A ![u, J x v]
        map_add' := fun v₁ v₂ ↦ by
          change A ![u, J.toEndomorphism x (v₁ + v₂)] = _
          rw [map_add]
          have hu1 : Function.update ![u, v₁ + v₂] 1
              ((J.toEndomorphism x) v₁ + (J.toEndomorphism x) v₂) =
              ![u, (J.toEndomorphism x) v₁ + (J.toEndomorphism x) v₂] := by
            ext i; fin_cases i <;> rfl
          have hu2 : Function.update ![u, v₁ + v₂] 1 ((J.toEndomorphism x) v₁) =
              ![u, (J.toEndomorphism x) v₁] := by ext i; fin_cases i <;> rfl
          have hu3 : Function.update ![u, v₁ + v₂] 1 ((J.toEndomorphism x) v₂) =
              ![u, (J.toEndomorphism x) v₂] := by ext i; fin_cases i <;> rfl
          rw [← hu1, ← hu2, ← hu3]
          exact A.toAlternatingMap.map_update_add ![u, v₁ + v₂] 1 _ _
        map_smul' := fun r v ↦ by
          simp only [RingHom.id_apply]
          change A ![u, J.toEndomorphism x (r • v)] = _
          rw [map_smul]
          have hu0 : Function.update ![u, v] 1 (r • (J.toEndomorphism x) v) =
              ![u, r • (J.toEndomorphism x) v] := by ext i; fin_cases i <;> rfl
          have hu1 : Function.update ![u, v] 1 ((J.toEndomorphism x) v) =
              ![u, (J.toEndomorphism x) v] := by ext i; fin_cases i <;> rfl
          have hsm : A (Function.update ![u, v] 1 (r • (J.toEndomorphism x) v)) =
              r • A (Function.update ![u, v] 1 ((J.toEndomorphism x) v)) :=
            A.toAlternatingMap.map_update_smul ![u, v] 1 r ((J.toEndomorphism x) v)
          rw [← hu0, ← hu1]
          exact hsm }
  let Tfun : TangentSpace 𝓘(ℝ, E) x → TangentSpace 𝓘(ℝ, E) x := fun u ↦ toDualR.symm (φ u)
  have hT_inner (u v : TangentSpace 𝓘(ℝ, E) x) : inner ℝ (Tfun u) v = A ![u, J x v] := by
    change toDualR (toDualR.symm (φ u)) v = A ![u, J x v]
    rw [toDualR.apply_symm_apply]; rfl
  have hT_smulR (r : ℝ) (w : TangentSpace 𝓘(ℝ, E) x) : Tfun (r • w) = r • Tfun w :=
    ext_inner_right ℝ fun v ↦ by
      rw [real_inner_smul_left, hT_inner, hT_inner]
      have hu0 : Function.update ![w, J x v] 0 (r • w) = ![r • w, J x v] := by
        ext i; fin_cases i <;> rfl
      have hu1 : Function.update ![w, J x v] 0 w = ![w, J x v] := by ext i; fin_cases i <;> rfl
      have hsm : A (Function.update ![w, J x v] 0 (r • w)) =
          r * A (Function.update ![w, J x v] 0 w) :=
        A.toAlternatingMap.map_update_smul ![w, J x v] 0 r w
      conv_lhs => rw [← hu0]
      conv_rhs => rw [← hu1]
      exact hsm
  have hT_J (w : TangentSpace 𝓘(ℝ, E) x) : Tfun (J x w) = J x (Tfun w) :=
    ext_inner_right ℝ fun v ↦ by
      have hJ_inner : inner ℝ (J x (Tfun w)) v = -inner ℝ (Tfun w) (J x v) := by
        change hωX.toContMDiffRiemannianMetric.inner x (J x (Tfun w)) v =
          -hωX.toContMDiffRiemannianMetric.inner x (Tfun w) (J x v)
        rw [hωX.toContMDiffRiemannianMetric_inner, hωX.toContMDiffRiemannianMetric_inner,
          SmoothTwoForm.invariant_iff.mp hωX.invariant x (Tfun w) v, J.apply_apply,
          SmoothBundleForm.eval₂_neg_right, neg_neg]
      rw [hT_inner, hJ_inner, hT_inner, J.apply_apply]
      have hu1 : Function.update ![w, v] 1 (-v) = ![w, -v] := by ext i; fin_cases i <;> rfl
      have hu2 : Function.update ![w, v] 1 v = ![w, v] := by ext i; fin_cases i <;> rfl
      have hneg1 : A (Function.update ![w, v] 1 (-v)) = -A (Function.update ![w, v] 1 v) :=
        A.toAlternatingMap.map_update_neg ![w, v] 1 v
      rw [← hu1, hneg1, hu2, neg_neg]
      exact hA w v
  have hT_I (w : TangentSpace 𝓘(ℝ, E) x) : Tfun (Complex.I • w) = Complex.I • Tfun w := by
    rw [kahlerTangentInnerProductSpace_I_smul hωX x, kahlerTangentInnerProductSpace_I_smul hωX x]
    exact hT_J w
  { toFun := Tfun
    map_add' := fun u₁ u₂ ↦ ext_inner_right ℝ fun v ↦ by
      rw [inner_add_left, hT_inner, hT_inner, hT_inner]
      have hu1 : Function.update ![u₁ + u₂, J x v] 0 (u₁ + u₂) = ![u₁ + u₂, J x v] := by
        ext i; fin_cases i <;> rfl
      have hu2 : Function.update ![u₁ + u₂, J x v] 0 u₁ = ![u₁, J x v] := by
        ext i; fin_cases i <;> rfl
      have hu3 : Function.update ![u₁ + u₂, J x v] 0 u₂ = ![u₂, J x v] := by
        ext i; fin_cases i <;> rfl
      rw [← hu1, ← hu2, ← hu3]
      exact A.toAlternatingMap.map_update_add ![u₁ + u₂, J x v] 0 u₁ u₂
    map_smul' := fun c u ↦ by
      simp only [RingHom.id_apply]
      have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
      have hcoe (r : ℝ) (w : TangentSpace 𝓘(ℝ, E) x) : (r : ℂ) • w = r • w := by
        rw [← Complex.coe_algebraMap, algebraMap_smul]
      have hadd (u₁ u₂ : TangentSpace 𝓘(ℝ, E) x) : Tfun (u₁ + u₂) = Tfun u₁ + Tfun u₂ :=
        ext_inner_right ℝ fun v ↦ by
          rw [inner_add_left, hT_inner, hT_inner, hT_inner]
          have hu1 : Function.update ![u₁ + u₂, J x v] 0 (u₁ + u₂) = ![u₁ + u₂, J x v] := by
            ext i; fin_cases i <;> rfl
          have hu2 : Function.update ![u₁ + u₂, J x v] 0 u₁ = ![u₁, J x v] := by
            ext i; fin_cases i <;> rfl
          have hu3 : Function.update ![u₁ + u₂, J x v] 0 u₂ = ![u₂, J x v] := by
            ext i; fin_cases i <;> rfl
          rw [← hu1, ← hu2, ← hu3]
          exact A.toAlternatingMap.map_update_add ![u₁ + u₂, J x v] 0 u₁ u₂
      conv_lhs => rw [hc]
      conv_rhs => rw [hc]
      rw [add_smul, add_smul, mul_smul, mul_smul, hadd, hcoe, hcoe, hcoe, hcoe,
        hT_smulR, hT_smulR, hT_I] }

/-- Real inner product characterization `⟪relEndo hωX x A hA u, v⟫_ℝ = A ![u, J_X v]`. -/
theorem relEndo_inner_real (hωX : ωX.IsKahler E) (x : X)
    (A : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
    (hA : ∀ u w : TangentSpace 𝓘(ℝ, E) x,
      A ![SmoothAlmostComplexStructure.ofComplexManifold E X x u,
          SmoothAlmostComplexStructure.ofComplexManifold E X x w] = A ![u, w])
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    let _ := kahlerRiemannianBundle hωX
    inner ℝ (relEndo hωX x A hA u) v =
      A ![u, SmoothAlmostComplexStructure.ofComplexManifold E X x v] := by
  let _ := kahlerRiemannianBundle hωX
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) x
  change InnerProductSpace.toDual ℝ (TangentSpace 𝓘(ℝ, E) x)
    ((InnerProductSpace.toDual ℝ (TangentSpace 𝓘(ℝ, E) x)).symm _) v = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- `relEndo hωX x A hA` is a self-adjoint $\mathbb{C}$-linear operator on $T_x X$. -/
theorem relEndo_isSymmetric (hωX : ωX.IsKahler E) (x : X)
    (A : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
    (hA : ∀ u w : TangentSpace 𝓘(ℝ, E) x,
      A ![SmoothAlmostComplexStructure.ofComplexManifold E X x u,
          SmoothAlmostComplexStructure.ofComplexManifold E X x w] = A ![u, w]) :
    let _ := kahlerRiemannianBundle hωX
    let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hωX x
    (relEndo hωX x A hA).IsSymmetric := by
  let _ := kahlerRiemannianBundle hωX
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hωX x
  let J := SmoothAlmostComplexStructure.ofComplexManifold E X
  have hsymm (u v : TangentSpace 𝓘(ℝ, E) x) : A ![u, J x v] = A ![v, J x u] := by
    have h1 : A ![J x u, J x (J x v)] = A ![u, J x v] := hA u (J x v)
    rw [J.apply_apply] at h1
    have hu1 : Function.update ![J x u, v] 1 (-v) = ![J x u, -v] := by ext i; fin_cases i <;> rfl
    have hu2 : Function.update ![J x u, v] 1 v = ![J x u, v] := by ext i; fin_cases i <;> rfl
    have hneg1 : A (Function.update ![J x u, v] 1 (-v)) = -A (Function.update ![J x u, v] 1 v) :=
      A.toAlternatingMap.map_update_neg ![J x u, v] 1 v
    rw [← hu1, hneg1, hu2] at h1
    have hswap : A (![J x u, v] ∘ Equiv.swap (0 : Fin 2) (1 : Fin 2)) = -A ![J x u, v] :=
      A.toAlternatingMap.map_swap ![J x u, v] (by decide : (0 : Fin 2) ≠ 1)
    have hs : ![J x u, v] ∘ Equiv.swap (0 : Fin 2) (1 : Fin 2) = ![v, J x u] := by
      ext i; fin_cases i <;> rfl
    rw [hs] at hswap
    linarith
  have him_eq (w z : TangentSpace 𝓘(ℝ, E) x) :
      (inner ℂ w z).im = (inner ℂ (Complex.I • w) z).re := by
    rw [inner_smul_left, Complex.conj_I, neg_mul, Complex.neg_re, Complex.mul_re,
      Complex.I_re, Complex.I_im]
    ring
  change ∀ u v, inner ℂ (relEndo hωX x A hA u) v = inner ℂ u (relEndo hωX x A hA v)
  intro u v
  refine Complex.ext ?_ ?_
  · rw [kahlerTangentInnerProductSpace_re_inner hωX x,
      kahlerTangentInnerProductSpace_re_inner hωX x]
    change inner ℝ (relEndo hωX x A hA u) v = inner ℝ u (relEndo hωX x A hA v)
    rw [relEndo_inner_real, real_inner_comm, relEndo_inner_real, hsymm]
  · rw [him_eq, him_eq, kahlerTangentInnerProductSpace_re_inner hωX x,
      kahlerTangentInnerProductSpace_re_inner hωX x,
      kahlerTangentInnerProductSpace_I_smul hωX x,
      kahlerTangentInnerProductSpace_I_smul hωX x]
    have hJcomm : J x (relEndo hωX x A hA u) = relEndo hωX x A hA (J x u) := by
      rw [← kahlerTangentInnerProductSpace_I_smul hωX x,
        ← kahlerTangentInnerProductSpace_I_smul hωX x, map_smul]
    change inner ℝ (J x (relEndo hωX x A hA u)) v = inner ℝ (J x u) (relEndo hωX x A hA v)
    rw [hJcomm, relEndo_inner_real, real_inner_comm, relEndo_inner_real, hsymm]

/-- The ordered eigenvalue vector $\lambda[h_A](x) \in \mathbb{R}^n$ of the relative Hermitian
endomorphism `relEndo hωX x A hA`. -/
def relEigenvalues (hωX : ωX.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (x : X)
    (A : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
    (hA : ∀ u w : TangentSpace 𝓘(ℝ, E) x,
      A ![SmoothAlmostComplexStructure.ofComplexManifold E X x u,
          SmoothAlmostComplexStructure.ofComplexManifold E X x w] = A ![u, w]) :
    Fin n → ℝ :=
  let _ := kahlerRiemannianBundle hωX
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hωX x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hωX x
  (relEndo_isSymmetric hωX x A hA).eigenvalues (finrank_complex_tangent hωX hn x)

/-- The linearized operator $\Box_{\omega_\varphi} B(x) = G^{i\bar{j}}(x) B_{i\bar{j}}(x)$
associated to a $J_X$-invariant form `H` (such as $\omega_\varphi(x)$) and an admissible cone
operator `f`, evaluated on any $J_X$-invariant $(1,1)$-form `B` at `x`. -/
def boxOp (hωX : ωX.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} {γ : ℝ}
    (hOp : IsAdmissibleConeOperator n Γ f γ) (x : X)
    (H : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
    (hH : ∀ u w : TangentSpace 𝓘(ℝ, E) x,
      H ![SmoothAlmostComplexStructure.ofComplexManifold E X x u,
          SmoothAlmostComplexStructure.ofComplexManifold E X x w] = H ![u, w])
    (B : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) : ℝ :=
  let _ := kahlerRiemannianBundle hωX
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hωX x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hωX x
  let hnT := finrank_complex_tangent hωX hn x
  let e := (relEndo_isSymmetric hωX x H hH).eigenvectorBasis hnT
  let lam := relEigenvalues hωX hn x H hH
  let J := SmoothAlmostComplexStructure.ofComplexManifold E X
  ∑ i : Fin n, hOp.normWeight lam i * B ![e i, J x (e i)]

/-- Congruence of `relEigenvalues` under equality of $J_X$-invariant forms. -/
theorem relEigenvalues_congr (hωX : ωX.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (x : X)
    {A₁ A₂ : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hA₁ : ∀ u w : TangentSpace 𝓘(ℝ, E) x,
      A₁ ![SmoothAlmostComplexStructure.ofComplexManifold E X x u,
          SmoothAlmostComplexStructure.ofComplexManifold E X x w] = A₁ ![u, w])
    (hA₂ : ∀ u w : TangentSpace 𝓘(ℝ, E) x,
      A₂ ![SmoothAlmostComplexStructure.ofComplexManifold E X x u,
          SmoothAlmostComplexStructure.ofComplexManifold E X x w] = A₂ ![u, w])
    (heq : A₁ = A₂) :
    relEigenvalues hωX hn x A₁ hA₁ = relEigenvalues hωX hn x A₂ hA₂ := by
  subst heq; rfl

/-- Evaluation of `boxOp` at `0`. -/
@[simp] theorem boxOp_zero (hωX : ωX.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} {γ : ℝ}
    (hOp : IsAdmissibleConeOperator n Γ f γ) (x : X)
    (H : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
    (hH : ∀ u w, H ![SmoothAlmostComplexStructure.ofComplexManifold E X x u,
      SmoothAlmostComplexStructure.ofComplexManifold E X x w] = H ![u, w]) :
    boxOp hωX hn hOp x H hH 0 = 0 := by
  simp [boxOp]

/-- Linearity of `boxOp` in `B` (addition). -/
theorem boxOp_add (hωX : ωX.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} {γ : ℝ}
    (hOp : IsAdmissibleConeOperator n Γ f γ) (x : X)
    (H : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
    (hH : ∀ u w, H ![SmoothAlmostComplexStructure.ofComplexManifold E X x u,
      SmoothAlmostComplexStructure.ofComplexManifold E X x w] = H ![u, w])
    (B₁ B₂ : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) :
    boxOp hωX hn hOp x H hH (B₁ + B₂) =
      boxOp hωX hn hOp x H hH B₁ + boxOp hωX hn hOp x H hH B₂ := by
  simp only [boxOp, ContinuousAlternatingMap.add_apply, mul_add, Finset.sum_add_distrib]

/-- Linearity of `boxOp` in `B` (subtraction). -/
theorem boxOp_sub (hωX : ωX.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} {γ : ℝ}
    (hOp : IsAdmissibleConeOperator n Γ f γ) (x : X)
    (H : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
    (hH : ∀ u w, H ![SmoothAlmostComplexStructure.ofComplexManifold E X x u,
      SmoothAlmostComplexStructure.ofComplexManifold E X x w] = H ![u, w])
    (B₁ B₂ : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) :
    boxOp hωX hn hOp x H hH (B₁ - B₂) =
      boxOp hωX hn hOp x H hH B₁ - boxOp hωX hn hOp x H hH B₂ := by
  simp only [boxOp, ContinuousAlternatingMap.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `boxOp` in `B`. -/
theorem boxOp_smul (hωX : ωX.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} {γ : ℝ}
    (hOp : IsAdmissibleConeOperator n Γ f γ) (x : X)
    (H : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
    (hH : ∀ u w, H ![SmoothAlmostComplexStructure.ofComplexManifold E X x u,
      SmoothAlmostComplexStructure.ofComplexManifold E X x w] = H ![u, w])
    (c : ℝ) (B : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) :
    boxOp hωX hn hOp x H hH (c • B) = c * boxOp hωX hn hOp x H hH B := by
  simp only [boxOp, ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Monotonicity of `boxOp` when `B₁ ≤ B₂` in the $(1,1)$-cone (`B₁(v, Jv) ≤ B₂(v, Jv)`) and
`relEigenvalues ∈ Γ`. -/
theorem boxOp_mono (hωX : ωX.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} {γ : ℝ}
    (hOp : IsAdmissibleConeOperator n Γ f γ) (x : X)
    (H : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
    (hH : ∀ u w, H ![SmoothAlmostComplexStructure.ofComplexManifold E X x u,
      SmoothAlmostComplexStructure.ofComplexManifold E X x w] = H ![u, w])
    (hlam : relEigenvalues hωX hn x H hH ∈ Γ)
    {B₁ B₂ : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hle : ∀ v : TangentSpace 𝓘(ℝ, E) x,
      B₁ ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v] ≤
        B₂ ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v]) :
    boxOp hωX hn hOp x H hH B₁ ≤ boxOp hωX hn hOp x H hH B₂ := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (hle _) (hOp.normWeight_pos hlam i).le

/-- Positivity of `boxOp` on any form `B` that tames $J_X$ (`B(v, Jv) > 0` for `v ≠ 0`) when
`n ≥ 1` and `relEigenvalues ∈ Γ`. -/
theorem boxOp_pos_of_tames (hωX : ωX.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} {γ : ℝ}
    (hOp : IsAdmissibleConeOperator n Γ f γ) (x : X)
    (H : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
    (hH : ∀ u w, H ![SmoothAlmostComplexStructure.ofComplexManifold E X x u,
      SmoothAlmostComplexStructure.ofComplexManifold E X x w] = H ![u, w])
    (hlam : relEigenvalues hωX hn x H hH ∈ Γ)
    {B : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hB : ∀ v : TangentSpace 𝓘(ℝ, E) x, v ≠ 0 →
      0 < B ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v]) :
    0 < boxOp hωX hn hOp x H hH B := by
  let _ := kahlerRiemannianBundle hωX
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hωX x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hωX x
  let hnT := finrank_complex_tangent hωX hn x
  let e := (relEndo_isSymmetric hωX x H hH).eigenvectorBasis hnT
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  have hei_ne : e i ≠ 0 := e.orthonormal.ne_zero i
  exact mul_pos (hOp.normWeight_pos hlam i) (hB (e i) hei_ne)

/-- **Self-pairing identity**: $G^{i\bar{j}} (\omega_\varphi)_{i\bar{j}} = 1$ whenever
$\lambda[h_\varphi](x) \in \Gamma$ (by Euler's degree-$1$ homogeneity identity). -/
theorem boxOp_self_eq_one (hωX : ωX.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} {γ : ℝ}
    (hOp : IsAdmissibleConeOperator n Γ f γ) (x : X)
    (H : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
    (hH : ∀ u w, H ![SmoothAlmostComplexStructure.ofComplexManifold E X x u,
      SmoothAlmostComplexStructure.ofComplexManifold E X x w] = H ![u, w])
    (hlam : relEigenvalues hωX hn x H hH ∈ Γ) :
    boxOp hωX hn hOp x H hH H = 1 := by
  let _ := kahlerRiemannianBundle hωX
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hωX x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hωX x
  let hnT := finrank_complex_tangent hωX hn x
  let hsymm := relEndo_isSymmetric hωX x H hH
  let e := hsymm.eigenvectorBasis hnT
  let lam := relEigenvalues hωX hn x H hH
  have hterm (i : Fin n) :
      H ![e i, SmoothAlmostComplexStructure.ofComplexManifold E X x (e i)] = lam i := by
    rw [← relEndo_inner_real hωX x H hH (e i) (e i)]
    have heig := hsymm.apply_eigenvectorBasis hnT i
    change relEndo hωX x H hH (e i) = (lam i : ℂ) • e i at heig
    rw [heig, ← Complex.coe_algebraMap, algebraMap_smul, real_inner_smul_left,
      real_inner_self_eq_norm_sq, e.orthonormal.1 i]
    ring
  dsimp only [boxOp]
  have hsum :
      ∑ i : Fin n, hOp.normWeight lam i *
        H ![e i, SmoothAlmostComplexStructure.ofComplexManifold E X x (e i)] =
      ∑ i : Fin n, hOp.normWeight lam i * lam i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hterm i]
  exact hsum.trans (hOp.sum_normWeight_mul_eq_one hlam)

/-- **Linearized operator on $\varphi$**: $\Box_{\omega_\varphi} \varphi(x) = 1 -
G^{i\bar{j}}(x) \omega_{i\bar{j}}(x)$ whenever $\lambda[h_\varphi](x) \in \Gamma$. -/
theorem boxOp_perturbed_self_eq_one (hωX : ωX.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} {γ : ℝ}
    (hOp : IsAdmissibleConeOperator n Γ f γ)
    {ω₀ : SmoothTwoForm 𝓘(ℝ, E) X} {φ : X → ℝ} (x : X)
    (hH : ∀ u w, c2PerturbedFormAt E ω₀ φ x
      ![SmoothAlmostComplexStructure.ofComplexManifold E X x u,
        SmoothAlmostComplexStructure.ofComplexManifold E X x w] =
      c2PerturbedFormAt E ω₀ φ x ![u, w])
    (hlam : relEigenvalues hωX hn x (c2PerturbedFormAt E ω₀ φ x) hH ∈ Γ) :
    boxOp hωX hn hOp x (c2PerturbedFormAt E ω₀ φ x) hH (c2IDelDelBarAt E φ x) =
      1 - boxOp hωX hn hOp x (c2PerturbedFormAt E ω₀ φ x) hH (ω₀.1 x) := by
  have hsplit : c2IDelDelBarAt E φ x = c2PerturbedFormAt E ω₀ φ x - ω₀.1 x := by
    ext v; simp [c2PerturbedFormAt]
  rw [hsplit, boxOp_sub, boxOp_self_eq_one hωX hn hOp x _ hH hlam]

/-- **Trace-determinant lower bound against any Kähler form $\tau$**: for any Kähler form $\tau$
on $X$,
$$G^{i\bar{j}}(x) \tau_{i\bar{j}}(x) \ge n \gamma^{1/n}
\left(\frac{\mathrm{maRatio}(\omega_X, \tau)(x)}{f(\lambda[h_\varphi](x))^n}\right)^{1/n}$$
whenever $\lambda[h_\varphi](x) \in \Gamma$. -/
theorem boxOp_kahler_ge (hωX : ωX.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} {γ : ℝ}
    (hOp : IsAdmissibleConeOperator n Γ f γ) (x : X)
    (H : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
    (hH : ∀ u w, H ![SmoothAlmostComplexStructure.ofComplexManifold E X x u,
      SmoothAlmostComplexStructure.ofComplexManifold E X x w] = H ![u, w])
    (hlam : relEigenvalues hωX hn x H hH ∈ Γ)
    {τ : SmoothTwoForm 𝓘(ℝ, E) X} (hτ : τ.IsKahler E) :
    (n : ℝ) * γ ^ ((1 : ℝ) / n) *
        (hωX.maRatio τ hn x / f (relEigenvalues hωX hn x H hH) ^ n) ^ ((1 : ℝ) / n) ≤
      boxOp hωX hn hOp x H hH (τ.1 x) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  let _ := kahlerRiemannianBundle hωX
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hωX x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hωX x
  let hnT := finrank_complex_tangent hωX hn x
  let hsymm := relEndo_isSymmetric hωX x H hH
  let e := hsymm.eigenvectorBasis hnT
  let lam := relEigenvalues hωX hn x H hH
  let g : Fin n → ℝ := fun i ↦ hOp.normWeight lam i
  have hg_pos (i : Fin n) : 0 < g i := hOp.normWeight_pos hlam i
  let J := SmoothAlmostComplexStructure.ofComplexManifold E X
  -- Construct the rescaled unitary basis `e' i = (√(g i)) • e i` for the metric `G⁻¹`.
  let V := TangentSpace 𝓘(ℝ, E) x
  let e' : Fin n → V := fun i ↦ (Real.sqrt (g i) : ℂ) • e i
  -- Equip `V` with the `τ`-Hermitian inner product `kahlerTangentInnerProductSpace hτ x`,
  -- or diagonalize `relEndo hωX x (τ.1 x)` in a `G⁻¹`-unitary frame.
  -- Equate `boxOp = ∑ i, g i * τ.1 x ![e i, J x (e i)] = ∑ i, τ.1 x ![e' i, J x (e' i)]`.
  have hterm_e' (i : Fin n) :
      g i * τ.1 x ![e i, J x (e i)] = τ.1 x ![e' i, J x (e' i)] := by
    have hcoe : e' i = Real.sqrt (g i) • e i := by
      dsimp only [e']
      rw [← Complex.coe_algebraMap, algebraMap_smul]
    rw [hcoe]
    have hJsmul : J x (Real.sqrt (g i) • e i) = Real.sqrt (g i) • J x (e i) := by
      change J.toEndomorphism x (Real.sqrt (g i) • e i) = _
      rw [map_smul]
    rw [hJsmul]
    have hu1 : Function.update ![Real.sqrt (g i) • e i, Real.sqrt (g i) • J x (e i)] 0
        (Real.sqrt (g i) • e i) = ![Real.sqrt (g i) • e i, Real.sqrt (g i) • J x (e i)] := by
      ext a; fin_cases a <;> rfl
    have hu1' : Function.update ![Real.sqrt (g i) • e i, Real.sqrt (g i) • J x (e i)] 0
        (e i) = ![e i, Real.sqrt (g i) • J x (e i)] := by
      ext a; fin_cases a <;> rfl
    have hu2 : Function.update ![e i, Real.sqrt (g i) • J x (e i)] 1
        (Real.sqrt (g i) • J x (e i)) = ![e i, Real.sqrt (g i) • J x (e i)] := by
      ext a; fin_cases a <;> rfl
    have hu2' : Function.update ![e i, Real.sqrt (g i) • J x (e i)] 1
        (J x (e i)) = ![e i, J x (e i)] := by
      ext a; fin_cases a <;> rfl
    change g i * (τ.1 x).toAlternatingMap ![e i, J x (e i)] =
      (τ.1 x).toAlternatingMap ![Real.sqrt (g i) • e i, Real.sqrt (g i) • J x (e i)]
    conv_rhs =>
      rw [← hu1, (τ.1 x).toAlternatingMap.map_update_smul _ 0 (Real.sqrt (g i)) (e i),
        hu1', ← hu2,
        (τ.1 x).toAlternatingMap.map_update_smul _ 1 (Real.sqrt (g i)) (J x (e i)), hu2']
    simp only [smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt (hg_pos i).le]
  have hτ_inv : ∀ u w : TangentSpace 𝓘(ℝ, E) x,
      (τ.1 x) ![SmoothAlmostComplexStructure.ofComplexManifold E X x u,
          SmoothAlmostComplexStructure.ofComplexManifold E X x w] =
        (τ.1 x) ![u, w] := fun u w ↦ by
    simpa only [SmoothBundleForm.eval₂_apply] using
      SmoothTwoForm.invariant_iff.mp hτ.invariant x u w
  let T_τ := relEndo hωX x (τ.1 x) hτ_inv
  have hre_inner (u v : V) : (inner ℂ u v).re = inner ℝ u v :=
    kahlerTangentInnerProductSpace_re_inner hωX x u v
  -- Define `sqrtG : V →ₗ[ℂ] V` sending `e i ↦ √(g i) • e i`.
  let sqrtG : V →ₗ[ℂ] V :=
    { toFun := fun v ↦ e.repr.symm (WithLp.toLp 2 fun i ↦ (Real.sqrt (g i) : ℂ) * e.repr v i)
      map_add' := fun u v ↦ by
        apply e.repr.injective; ext i; simp [mul_add]
      map_smul' := fun c v ↦ by
        apply e.repr.injective; ext i; simp [mul_left_comm] }
  have hsqrtG_apply (i : Fin n) : sqrtG (e i) = (Real.sqrt (g i) : ℂ) • e i := by
    apply e.repr.injective; ext j
    simp only [sqrtG, LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.apply_symm_apply,
      OrthonormalBasis.repr_self, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    change (Real.sqrt (g j) : ℂ) * (EuclideanSpace.single i (1 : ℂ)).ofLp j =
      (Real.sqrt (g i) : ℂ) * (EuclideanSpace.single i (1 : ℂ)).ofLp j
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hij]
  have hsqrtG_symm : sqrtG.IsSymmetric := by
    intro u v
    have h1 : inner ℂ (sqrtG u) v =
        ∑ i : Fin n, (Real.sqrt (g i) : ℂ) * star (e.repr u i) * e.repr v i := by
      have hu : u = ∑ i : Fin n, e.repr u i • e i := (e.sum_repr u).symm
      have hv : v = ∑ j : Fin n, e.repr v j • e j := (e.sum_repr v).symm
      conv_lhs => rw [hu, hv, map_sum]
      simp_rw [map_smul, hsqrtG_apply, smul_smul, sum_inner, inner_sum, inner_smul_left,
        inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        starRingEnd_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [star_mul, Complex.star_def, Complex.conj_ofReal]
    have h2 : inner ℂ u (sqrtG v) =
        ∑ i : Fin n, (Real.sqrt (g i) : ℂ) * star (e.repr u i) * e.repr v i := by
      have hu : u = ∑ i : Fin n, e.repr u i • e i := (e.sum_repr u).symm
      have hv : v = ∑ j : Fin n, e.repr v j • e j := (e.sum_repr v).symm
      conv_lhs => rw [hu, hv, map_sum]
      simp_rw [map_smul, hsqrtG_apply, smul_smul, sum_inner, inner_sum, inner_smul_left,
        inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        starRingEnd_apply]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, h2]
  -- Conjugate `T_τ` by `sqrtG`: `M_op = sqrtG ∘ T_τ ∘ sqrtG` is self-adjoint!
  let M_op : V →ₗ[ℂ] V := sqrtG.comp (T_τ.comp sqrtG)
  have hM_symm : M_op.IsSymmetric := fun u v ↦ by
    dsimp only [M_op, LinearMap.comp_apply]
    rw [hsqrtG_symm, relEndo_isSymmetric hωX x (τ.1 x) _ (sqrtG u) (sqrtG v), ← hsqrtG_symm]
  let f_basis := hM_symm.eigenvectorBasis hnT
  let μ := hM_symm.eigenvalues hnT
  -- Every eigenvalue `μ k` of `M_op` is strictly positive since `τ` tames `J`.
  have hμ_pos (k : Fin n) : 0 < μ k := by
    have heig := hM_symm.apply_eigenvectorBasis hnT k
    change M_op (f_basis k) = (μ k : ℂ) • f_basis k at heig
    have hinner_eq : (inner ℂ (M_op (f_basis k)) (f_basis k)).re = μ k := by
      rw [heig, inner_smul_left, inner_self_eq_norm_sq_to_K, f_basis.orthonormal.1 k]
      simp
    have hM_val : (inner ℂ (M_op (f_basis k)) (f_basis k)).re =
        τ.1 x ![sqrtG (f_basis k), J x (sqrtG (f_basis k))] := by
      dsimp only [M_op, LinearMap.comp_apply]
      rw [hsqrtG_symm, hre_inner]
      exact relEndo_inner_real hωX x (τ.1 x) _ _ _
    have hsqrt_ne : sqrtG (f_basis k) ≠ 0 := by
      intro h0
      have hfk_ne : f_basis k ≠ 0 := f_basis.orthonormal.ne_zero k
      have hre : ∃ i, e.repr (f_basis k) i ≠ 0 := by
        by_contra hall; push Not at hall
        exact hfk_ne (e.repr.injective (by ext i; simp [hall i]))
      obtain ⟨i₀, hi₀⟩ := hre
      have hcoeff := congrArg (fun w : V ↦ e.repr w i₀) h0
      simp only [sqrtG, LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.apply_symm_apply,
        map_zero] at hcoeff
      change (Real.sqrt (g i₀) : ℂ) * e.repr (f_basis k) i₀ = 0 at hcoeff
      rw [mul_eq_zero, Complex.ofReal_eq_zero] at hcoeff
      rcases hcoeff with hsq0 | hzero
      · linarith [Real.sqrt_pos.mpr (hg_pos i₀)]
      · exact hi₀ hzero
    rw [← hinner_eq, hM_val, ← SmoothBundleForm.eval₂_apply]
    exact (SmoothTwoForm.tames_iff.mp hτ.tames) x _ hsqrt_ne
  -- Trace equality: `∑ i, g i * τ.1 x ![e i, J x (e i)] = ∑ k, μ k`.
  have htrace_eq : boxOp hωX hn hOp x H hH (τ.1 x) = ∑ k : Fin n, μ k := by
    have h1 : ∀ i : Fin n, g i * τ.1 x ![e i, J x (e i)] =
        (inner ℂ (M_op (e i)) (e i)).re := fun i ↦ by
      rw [hterm_e' i]
      dsimp only [M_op, LinearMap.comp_apply, e']
      rw [hsqrtG_symm, hsqrtG_apply i, hre_inner]
      exact (relEndo_inner_real hωX x (τ.1 x) _ _ _).symm
    have hsum : boxOp hωX hn hOp x H hH (τ.1 x) =
        ∑ i : Fin n, (inner ℂ (M_op (e i)) (e i)).re :=
      Finset.sum_congr rfl fun i _ ↦ h1 i
    rw [hsum]
    -- Expand `e i` in `f_basis` and `f_basis k` in `e` to equate traces.
    have h_e_in_f (i : Fin n) : (inner ℂ (M_op (e i)) (e i)).re =
        ∑ k : Fin n, μ k * ‖inner ℂ (f_basis k) (e i)‖ ^ 2 := by
      have hei : e i = ∑ k : Fin n, f_basis.repr (e i) k • f_basis k := (f_basis.sum_repr _).symm
      conv_lhs => rw [hei, map_sum]
      simp_rw [map_smul]
      have heig (k : Fin n) : M_op (f_basis k) = (μ k : ℂ) • f_basis k :=
        hM_symm.apply_eigenvectorBasis hnT k
      simp_rw [heig, smul_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp f_basis.orthonormal]
      simp only [mul_ite, mul_one, mul_zero, starRingEnd_apply]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.re_sum]
      have hinner_single : (∑ x_1 : Fin n,
          (if k = x_1 then
            star ((f_basis.repr (e i)).ofLp k * (μ k : ℂ)) * (f_basis.repr (e i)).ofLp x_1
          else 0).re) =
          (star ((f_basis.repr (e i)).ofLp k * (μ k : ℂ)) * (f_basis.repr (e i)).ofLp k).re := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro x_1 _ hx; simp [hx.symm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      refine hinner_single.trans ?_
      have hrepr : (f_basis.repr (e i)).ofLp k = inner ℂ (f_basis k) (e i) :=
        f_basis.repr_apply_apply (e i) k
      rw [hrepr, star_mul, Complex.star_def, Complex.conj_ofReal,
        mul_assoc, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    simp_rw [h_e_in_f]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum]
    have hnorm_sum : ∑ i : Fin n, ‖inner ℂ (f_basis k) (e i)‖ ^ 2 = 1 := by
      have hparseval : ∑ i : Fin n, ‖(e.repr (f_basis k)).ofLp i‖ ^ 2 = ‖f_basis k‖ ^ 2 := by
        rw [← EuclideanSpace.norm_sq_eq, e.repr.norm_map]
      have h1' : ‖f_basis k‖ ^ 2 = 1 := by
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ)]; simp [f_basis.orthonormal.1 k]
      rw [h1'] at hparseval
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hparseval
      rw [OrthonormalBasis.repr_apply_apply, norm_inner_symm]
    rw [hnorm_sum, mul_one]
  -- Determinant product identity: `∏ k, μ k = (∏ i, g i) * hωX.maRatio τ hn x`.
  have hdet_eq : ∏ k : Fin n, μ k = (∏ i : Fin n, g i) * hωX.maRatio τ hn x := by
    -- Build unitary real orthonormal basis `b_f` from `f_basis` and `b_e` from `e`.
    let b_f := realOrthonormalBasisOfUnitary hωX hn x f_basis
    let b_e := realOrthonormalBasisOfUnitary hωX hn x e
    let eIdx : Fin n × Fin 2 ≃ Fin (2 * n) := finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))
    let b_fInt := b_f.reindex eIdx
    let b_eInt := b_e.reindex eIdx
    -- Define the `ℝ`-linear map `L : V →ₗ[ℝ] V` sending `b_f (k, a) ↦ sqrtG (b_f (k, a))`.
    have hsqrtG_J (w : V) : sqrtG (J x w) = J x (sqrtG w) := by
      rw [← kahlerTangentInnerProductSpace_I_smul hωX x,
        ← kahlerTangentInnerProductSpace_I_smul hωX x, map_smul]
    have hsqrtG_inj : Function.Injective sqrtG := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw
      rw [LinearMap.mem_ker] at hw
      apply e.repr.injective
      ext i
      have hcoeff := congrArg (fun z : V ↦ e.repr z i) hw
      simp only [sqrtG, LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.apply_symm_apply,
        map_zero] at hcoeff
      change (Real.sqrt (g i) : ℂ) * e.repr w i = 0 at hcoeff
      rw [mul_eq_zero, Complex.ofReal_eq_zero] at hcoeff
      rcases hcoeff with h0 | h0
      · linarith [Real.sqrt_pos.mpr (hg_pos i)]
      · rw [map_zero]; exact h0
    let sqrtG_R : V →ₗ[ℝ] V := sqrtG.restrictScalars ℝ
    have hsqrtG_R_inj : Function.Injective sqrtG_R := fun a b hab ↦ hsqrtG_inj hab
    let b_sqrt : Module.Basis (Fin n × Fin 2) ℝ V :=
      Module.Basis.mk (v := fun p : Fin n × Fin 2 ↦ sqrtG (b_f p))
        (b_f.toBasis.linearIndependent.map' sqrtG_R (LinearMap.ker_eq_bot.mpr hsqrtG_R_inj))
        (by
          have hrange : Set.range (fun p : Fin n × Fin 2 ↦ sqrtG (b_f p)) =
              sqrtG_R '' Set.range b_f := by
            ext y
            simp only [Set.mem_range, Prod.exists, Fin.exists_fin_two, Set.mem_image, sqrtG_R,
              LinearMap.coe_restrictScalars]
            constructor
            · rintro ⟨a, h | h⟩
              · exact ⟨b_f (a, 0), ⟨a, Or.inl rfl⟩, h⟩
              · exact ⟨b_f (a, 1), ⟨a, Or.inr rfl⟩, h⟩
            · rintro ⟨z, ⟨a, rfl | rfl⟩, rfl⟩
              · exact ⟨a, Or.inl rfl⟩
              · exact ⟨a, Or.inr rfl⟩
          rw [hrange, ← Submodule.map_span, ← b_f.coe_toBasis, b_f.toBasis.span_eq,
            Submodule.map_top]
          exact top_le_iff.mpr
            (LinearMap.range_eq_top.mpr (sqrtG_R.injective_iff_surjective.mp hsqrtG_R_inj)))
    have hb_sqrt_apply (p : Fin n × Fin 2) : b_sqrt p = sqrtG (b_f p) := by
      dsimp only [b_sqrt]
      exact Module.Basis.mk_apply _ _ p
    -- Compute `(τ.volumeForm n).1 x (fun r ↦ sqrtG (b_fInt r))` in two ways!
    -- Way 1: `τ.1 x` on `b_sqrt` is diagonal with eigenvalues `μ k`!
    have hdiag_τ : IsDiagTwoForm b_sqrt (τ.1 x) μ := by
      have hbf0 (k : Fin n) : b_f (k, 0) = f_basis k :=
        realOrthonormalBasisOfUnitary_zero hωX hn x f_basis k
      have hbf1 (k : Fin n) : b_f (k, 1) = J x (f_basis k) :=
        realOrthonormalBasisOfUnitary_one hωX hn x f_basis k
      have hinner_τ (k l : Fin n) :
          (inner ℂ (M_op (f_basis k)) (f_basis l)) =
            (τ.1 x ![sqrtG (f_basis k), J x (sqrtG (f_basis l))] : ℂ) +
              Complex.I * (τ.1 x ![sqrtG (f_basis k), sqrtG (f_basis l)] : ℂ) := by
        dsimp only [M_op, LinearMap.comp_apply]
        rw [hsqrtG_symm, AlmostComplexStructure.complexInnerProductSpace_inner,
          SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
        have hr1 : inner ℝ (T_τ (sqrtG (f_basis k))) (sqrtG (f_basis l)) =
            τ.1 x ![sqrtG (f_basis k), J x (sqrtG (f_basis l))] :=
          relEndo_inner_real hωX x (τ.1 x) _ _ _
        have hr2 : inner ℝ (J x (T_τ (sqrtG (f_basis k)))) (sqrtG (f_basis l)) =
            τ.1 x ![sqrtG (f_basis k), sqrtG (f_basis l)] := by
          have hJ_in : inner ℝ (J x (T_τ (sqrtG (f_basis k)))) (sqrtG (f_basis l)) =
              -inner ℝ (T_τ (sqrtG (f_basis k))) (J x (sqrtG (f_basis l))) := by
            change hωX.toContMDiffRiemannianMetric.inner x _ _ =
              -hωX.toContMDiffRiemannianMetric.inner x _ _
            rw [hωX.toContMDiffRiemannianMetric_inner, hωX.toContMDiffRiemannianMetric_inner,
              SmoothTwoForm.invariant_iff.mp hωX.invariant x _ _, J.apply_apply,
              SmoothBundleForm.eval₂_neg_right, neg_neg]
          rw [hJ_in, relEndo_inner_real, J.apply_apply]
          have hu1 : Function.update ![sqrtG (f_basis k), sqrtG (f_basis l)] 1
              (-sqrtG (f_basis l)) = ![sqrtG (f_basis k), -sqrtG (f_basis l)] := by
            ext a; fin_cases a <;> rfl
          have hu2 : Function.update ![sqrtG (f_basis k), sqrtG (f_basis l)] 1
              (sqrtG (f_basis l)) = ![sqrtG (f_basis k), sqrtG (f_basis l)] := by
            ext a; fin_cases a <;> rfl
          rw [← hu1]
          change -(τ.1 x).toAlternatingMap
            (Function.update ![sqrtG (f_basis k), sqrtG (f_basis l)] 1 (-sqrtG (f_basis l))) =
            (τ.1 x).toAlternatingMap ![sqrtG (f_basis k), sqrtG (f_basis l)]
          rw [(τ.1 x).toAlternatingMap.map_update_neg _ 1 _, hu2, neg_neg]
        rw [hr1, hr2]
      have heig_inner (k l : Fin n) :
          inner ℂ (M_op (f_basis k)) (f_basis l) = if k = l then (μ k : ℂ) else 0 := by
        have heig := hM_symm.apply_eigenvectorBasis hnT k
        change M_op (f_basis k) = (μ k : ℂ) • f_basis k at heig
        rw [heig, inner_smul_left, orthonormal_iff_ite.mp f_basis.orthonormal k l]
        by_cases hkl : k = l
        · subst hkl; simp
        · simp [hkl]
      refine ⟨fun k l ↦ ?_, fun k l ↦ ?_, fun k l ↦ ?_⟩
      · rw [hb_sqrt_apply, hb_sqrt_apply, hbf0 k, hbf0 l]
        have him := congrArg Complex.im ((hinner_τ k l).symm.trans (heig_inner k l))
        split_ifs at him <;> simpa [Complex.add_im, Complex.mul_im] using him
      · rw [hb_sqrt_apply, hb_sqrt_apply, hbf1 k, hbf1 l, hsqrtG_J, hsqrtG_J, hτ_inv]
        have him := congrArg Complex.im ((hinner_τ k l).symm.trans (heig_inner k l))
        split_ifs at him <;> simpa [Complex.add_im, Complex.mul_im] using him
      · rw [hb_sqrt_apply, hb_sqrt_apply, hbf0 k, hbf1 l, hsqrtG_J]
        have hre := congrArg Complex.re ((hinner_τ k l).symm.trans (heig_inner k l))
        split_ifs with hkl
        · subst hkl
          simp only [↓reduceIte] at hre
          simpa [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im] using hre
        · simp only [hkl, ↓reduceIte] at hre
          simpa [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im] using hre
    -- Apply `(τ.volumeForm n).1 x` to `fun r ↦ sqrtG (b_fInt r)`:
    have hvol_lhs : (τ.volumeForm n).1 x (fun r ↦ sqrtG (b_fInt r)) = ∏ k : Fin n, μ k := by
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [SmoothTwoForm.volumeForm_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      have hinter : (fun r ↦ sqrtG (b_fInt r)) = interleave b_sqrt := by
        funext r
        simp only [b_fInt, OrthonormalBasis.reindex_apply, interleave_apply, eIdx,
          Equiv.symm_trans_apply, finCongr_symm, hb_sqrt_apply]
        rfl
      rw [hinter, wedgePow_apply_interleave_of_isDiag b_sqrt hdiag_τ, inv_mul_cancel_left₀ hfac]
    -- Way 2: Pull back `(τ.volumeForm n).1 x = maRatio hωX τ hn x • (ωX.volumeForm n).1 x`
    -- and compare determinants of `sqrtG` in `b_fInt` vs `b_eInt`!
    have hdet_sqrtG : ∀ (Ω : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * n)]→L[ℝ] ℝ),
        Ω (fun r ↦ sqrtG (b_fInt r)) = (∏ i : Fin n, g i) * Ω b_fInt := by
      intro Ω
      -- On `b_eInt`, `sqrtG` scales `(i, 0)` and `(i, 1)` each by `√(g i)`, giving `∏ i, g i`.
      have hbe_scale : Ω (fun r ↦ sqrtG (b_eInt r)) = (∏ i : Fin n, g i) * Ω b_eInt := by
        let c : Fin (2 * n) → ℝ := fun r ↦ Real.sqrt (g (eIdx.symm r).1)
        have hvec : (fun r ↦ sqrtG (b_eInt r)) = fun r ↦ c r • b_eInt r := by
          funext r
          simp only [b_eInt, OrthonormalBasis.reindex_apply, c]
          rcases eIdx.symm r with ⟨i, a⟩
          fin_cases a
          · change sqrtG (b_e (i, 0)) = Real.sqrt (g i) • b_e (i, 0)
            rw [realOrthonormalBasisOfUnitary_zero hωX hn x e i, hsqrtG_apply i,
              ← Complex.coe_algebraMap, algebraMap_smul]
          · change sqrtG (b_e (i, 1)) = Real.sqrt (g i) • b_e (i, 1)
            rw [realOrthonormalBasisOfUnitary_one hωX hn x e i, hsqrtG_J, hsqrtG_apply i,
              ← Complex.coe_algebraMap, algebraMap_smul]
            change J.toEndomorphism x ((Real.sqrt (g i) : ℝ) • e i) = _
            rw [map_smul]
        rw [hvec]
        change Ω.toAlternatingMap (fun r ↦ c r • b_eInt r) =
          (∏ i : Fin n, g i) * Ω.toAlternatingMap b_eInt
        rw [Ω.toAlternatingMap.map_smul_univ c b_eInt]
        congr 1
        rw [Equiv.prod_comp eIdx.symm (fun p : Fin n × Fin 2 ↦ Real.sqrt (g p.1)),
          Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Fin.prod_univ_two]
        exact Real.mul_self_sqrt (hg_pos i).le
      -- Every top alternating form `Ω` on a `2n`-dimensional space is a scalar multiple of
      -- `det` in `b_eInt`, so `Ω (L ∘ v) = det_ℝ(L) * Ω v` for any `ℝ`-linear `L`!
      have htop_det (v : Fin (2 * n) → V) :
          Ω (fun r ↦ sqrtG (v r)) = (∏ i : Fin n, g i) * Ω v := by
        by_cases hΩ0 : Ω b_eInt = 0
        · have hΩ_zero : Ω = 0 := by
            ext w
            have h0 : Ω b_eInt.toBasis = 0 := hΩ0
            exact congrFun (congrArg DFunLike.coe
              ((ContinuousAlternatingMap.map_basis_eq_zero_iff Ω b_eInt.toBasis).mp h0)) w
          simp [hΩ_zero]
        · let α_top : V [⋀^Fin (2 * n)]→L[ℝ] ℝ := (Ω b_eInt)⁻¹ • Ω
          have hα_be : α_top b_eInt = 1 := by
            simp [α_top, inv_mul_cancel₀ hΩ0]
          let ψ_alt : AlternatingMap ℝ V ℝ (Fin (2 * n)) :=
            α_top.toAlternatingMap.compLinearMap (sqrtG.restrictScalars ℝ)
          have hψ_eq : ψ_alt = (∏ i : Fin n, g i) • α_top.toAlternatingMap := by
            have h1 : ψ_alt b_eInt = ((∏ i : Fin n, g i) • α_top.toAlternatingMap) b_eInt := by
              change α_top (fun r ↦ sqrtG (b_eInt r)) = (∏ i : Fin n, g i) * α_top b_eInt
              simp only [α_top, ContinuousAlternatingMap.smul_apply, smul_eq_mul, hbe_scale]
              ring
            have hdiff0 :
                (ψ_alt - (∏ i : Fin n, g i) • α_top.toAlternatingMap) b_eInt.toBasis = 0 := by
              simp [h1]
            have h0 := (AlternatingMap.map_basis_eq_zero_iff b_eInt.toBasis _).mp hdiff0
            exact sub_eq_zero.mp h0
          have hv_eq := congrFun (congrArg DFunLike.coe hψ_eq) v
          change α_top (fun r ↦ sqrtG (v r)) = (∏ i : Fin n, g i) * α_top v at hv_eq
          simp only [α_top, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hv_eq
          calc Ω (fun r ↦ sqrtG (v r))
              = (Ω b_eInt) * ((Ω b_eInt)⁻¹ * Ω (fun r ↦ sqrtG (v r))) := by
                  rw [← mul_assoc, mul_inv_cancel₀ hΩ0, one_mul]
            _ = (Ω b_eInt) * ((∏ i : Fin n, g i) * ((Ω b_eInt)⁻¹ * Ω v)) := by rw [hv_eq]
            _ = (∏ i : Fin n, g i) * ((Ω b_eInt * (Ω b_eInt)⁻¹) * Ω v) := by ring
            _ = (∏ i : Fin n, g i) * Ω v := by rw [mul_inv_cancel₀ hΩ0, one_mul]
      exact htop_det b_fInt
    have hvol_bf : (ωX.volumeForm n).1 x b_fInt = 1 := by
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [SmoothTwoForm.volumeForm_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      have hinter : (b_fInt : Fin (2 * n) → V) = interleave b_f := by
        funext r
        simp only [b_fInt, OrthonormalBasis.reindex_apply, interleave_apply, eIdx,
          Equiv.symm_trans_apply, finCongr_symm]
        rfl
      rw [hinter, ← b_f.coe_toBasis, wedgePow_apply_interleave_of_isDiag b_f.toBasis
        (isDiagTwoForm_kahler_of_unitary hωX hn x f_basis)]
      simp [hfac]
    rw [← hvol_lhs, hdet_sqrtG ((τ.volumeForm n).1 x),
      hωX.volumeForm_eq_maRatio_smul τ hn x, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, hvol_bf]
    ring
  -- Conclude by AM-GM on `μ k > 0`.
  have hamgm : (∏ k : Fin n, μ k) ^ ((1 : ℝ) / n) ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, μ k := by
    have h := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin n ↦ (n : ℝ)⁻¹) μ (fun _ _ ↦ by positivity)
      (by simp [Finset.card_univ, Fintype.card_fin, mul_inv_cancel₀ hn_pos.ne'])
      (fun k _ ↦ (hμ_pos k).le)
    have hprod_rpow : ∀ s : Finset (Fin n),
        (∏ k ∈ s, μ k) ^ ((1 : ℝ) / n) = ∏ k ∈ s, μ k ^ ((1 : ℝ) / n) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (hμ_pos a).le (Finset.prod_nonneg fun k _ ↦ (hμ_pos k).le), ih]
    rw [hprod_rpow Finset.univ, one_div, Finset.mul_sum]
    exact h
  have hf_pos : 0 < f lam := hOp.pos_on hlam
  have hγ_pos : 0 < γ := hOp.gamma_pos
  have hprod_g : γ / f lam ^ n ≤ ∏ i : Fin n, g i := hOp.prod_normWeight_ge hlam
  have hma_nn : 0 ≤ hωX.maRatio τ hn x := (hωX.maRatio_pos hτ hn x).le
  have hpow_le : (γ / f lam ^ n * hωX.maRatio τ hn x) ^ ((1 : ℝ) / n) ≤
      (∏ k : Fin n, μ k) ^ ((1 : ℝ) / n) := by
    rw [hdet_eq]; exact Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right hprod_g hma_nn) (by positivity)
  have hsplit_pow : (γ / f lam ^ n * hωX.maRatio τ hn x) ^ ((1 : ℝ) / n) =
      γ ^ ((1 : ℝ) / n) * (hωX.maRatio τ hn x / f lam ^ n) ^ ((1 : ℝ) / n) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, Real.mul_rpow hγ_pos.le (by positivity)]
  rw [htrace_eq]
  have h1 : γ ^ ((1 : ℝ) / n) * (hωX.maRatio τ hn x / f lam ^ n) ^ ((1 : ℝ) / n) ≤
      (n : ℝ)⁻¹ * ∑ k : Fin n, μ k := by rw [← hsplit_pow]; exact hpow_le.trans hamgm
  calc (n : ℝ) * γ ^ ((1 : ℝ) / n) * (hωX.maRatio τ hn x / f lam ^ n) ^ ((1 : ℝ) / n)
      = (n : ℝ) * (γ ^ ((1 : ℝ) / n) * (hωX.maRatio τ hn x / f lam ^ n) ^ ((1 : ℝ) / n)) := by ring
    _ ≤ (n : ℝ) * ((n : ℝ)⁻¹ * ∑ k : Fin n, μ k) := mul_le_mul_of_nonneg_left h1 hn_pos.le
    _ = ∑ k : Fin n, μ k := by rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]

/-- **Auxiliary potential differential lower bound**: for
$\psi \in \omega.\mathrm{kahlerPotentials}$ and $f(\lambda[h_\varphi]) = c_\omega e^F$,
$\Box_{\omega_\varphi}\psi(x) \ge n\gamma^{1/n}(\rho(x)/(c_\omega^n e^{nF(x)}))^{1/n}
- G^{i\bar{j}}(x)\omega_{i\bar{j}}(x)$. -/
theorem boxOp_smooth_potential_ge (hωX : ωX.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hn0 : 0 < n) {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} {γ : ℝ}
    (hOp : IsAdmissibleConeOperator n Γ f γ)
    {ω₀ : SmoothTwoForm 𝓘(ℝ, E) X} (hω : ω₀.IsKahler E)
    {φ : X → ℝ} (x : X)
    (hH : ∀ u w, c2PerturbedFormAt E ω₀ φ x
      ![SmoothAlmostComplexStructure.ofComplexManifold E X x u,
        SmoothAlmostComplexStructure.ofComplexManifold E X x w] =
      c2PerturbedFormAt E ω₀ φ x ![u, w])
    (hlam : relEigenvalues hωX hn x (c2PerturbedFormAt E ω₀ φ x) hH ∈ Γ)
    {cω F_val : ℝ}
    (heqn : f (relEigenvalues hωX hn x (c2PerturbedFormAt E ω₀ φ x) hH) = cω * Real.exp F_val)
    {ψ : C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ, ℝ), ℝ⟯} (hψ : ψ ∈ ω₀.kahlerPotentials) :
    (n : ℝ) * γ ^ ((1 : ℝ) / n) *
        (hωX.maRatio (ω₀.perturbedForm ψ) hn x / (cω ^ n * Real.exp (n * F_val))) ^ ((1 : ℝ) / n) -
        boxOp hωX hn hOp x (c2PerturbedFormAt E ω₀ φ x) hH (ω₀.1 x) ≤
      boxOp hωX hn hOp x (c2PerturbedFormAt E ω₀ φ x) hH (c2IDelDelBarAt E ψ x) := by
  have hsplit : c2IDelDelBarAt E ψ x = (ω₀.perturbedForm ψ).1 x - ω₀.1 x := by
    rw [c2IDelDelBarAt_eq_realIDelDelBar]; ext v; simp [SmoothTwoForm.perturbedForm_def]
  have hpow_eq : f (relEigenvalues hωX hn x (c2PerturbedFormAt E ω₀ φ x) hH) ^ n =
      cω ^ n * Real.exp ((n : ℝ) * F_val) := by rw [heqn, mul_pow, ← Real.exp_nat_mul]
  rw [hsplit, boxOp_sub, ← hpow_eq]
  exact sub_le_sub_right (boxOp_kahler_ge hωX hn hn0 hOp x _ hH hlam
    (hω.isKahler_perturbedForm_of_mem hψ)) _

end RelativeEndomorphismAndBox
end Papers.arxiv_2207_08983
end
