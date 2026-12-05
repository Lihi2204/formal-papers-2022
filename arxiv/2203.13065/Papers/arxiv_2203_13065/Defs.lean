module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, Masakazu Onitsuka,
   "Hyers-Ulam stability for differential systems with $2\times 2$ constant coefficient matrix",
   arXiv:2203.13065, https://arxiv.org/abs/2203.13065. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions and Solution Formulas for $2 \times 2$ Linear Differential Systems

Foundational definitions and calculus identities for the $2 \times 2$ constant-coefficient
homogeneous linear differential system $\mathbf{x}'(t) = A\mathbf{x}(t)$ on $\mathbb{R}$ equipped
with the $\ell^\infty$ vector norm and induced $\ell^\infty$ matrix norm.

## Main declarations

- `Papers.«arxiv-2203.13065».IsSystemSolution`: exact differentiable solution of
  $\mathbf{x}'(t) = A\mathbf{x}(t)$ on $\mathbb{R}$.
- `Papers.«arxiv-2203.13065».IsPerturbedSolution`: $\varepsilon$-approximate differentiable
  solution satisfying $\|\boldsymbol{\phi}'(t) - A\boldsymbol{\phi}(t)\|_\infty \le \varepsilon$.
- `Papers.«arxiv-2203.13065».IsHUSWithConstant`: Hyers-Ulam stability on $\mathbb{R}$ with a
  given stability constant $K$.
- `Papers.«arxiv-2203.13065».IsHyersUlamStable`: existence of a Hyers-Ulam stability constant $K$.
- `Papers.«arxiv-2203.13065».IsBestHUSConstant`: optimality (minimality) of a Hyers-Ulam
  stability constant $K$.
- `Papers.«arxiv-2203.13065».inv_mat2_eq`: explicit adjugate/determinant formula for the inverse
  of a $2 \times 2$ matrix.
- `Papers.«arxiv-2203.13065».exp_smul_mul_exp_neg_smul` and
  `Papers.«arxiv-2203.13065».exp_neg_smul_mul_exp_smul`: semigroup inverse identities for $e^{tA}$.
- `Papers.«arxiv-2203.13065».isSystemSolution_eq_exp_smul`: characterization of exact solutions via
  the matrix exponential $\mathbf{x}(t) = e^{tA}\mathbf{x}(0)$.
- `Papers.«arxiv-2203.13065».variation_of_parameters`: Duhamel / variation-of-parameters identity
  for perturbed solutions.

## Source correspondence

- `main.tex` (`arXiv:2203.13065`): Equation `\eqref{maineq}`,
  Equation `\eqref{phi-eq}`, Definition 1.1 (Hyers-Ulam Stability).
-/

public section

namespace Papers.arxiv_2203_13065

open MeasureTheory Filter

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Exact solution predicate for the $2 \times 2$ linear differential system
$\mathbf{x}'(t) = A\mathbf{x}(t)$ for all $t \in \mathbb{R}$. -/
def IsSystemSolution (A : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ → (Fin 2 → ℝ)) : Prop :=
  ∀ t : ℝ, HasDerivAt x (A.mulVec (x t)) t

/-- Unfolding lemma for `IsSystemSolution`. -/
theorem isSystemSolution_def (A : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ → (Fin 2 → ℝ)) :
    IsSystemSolution A x ↔ ∀ t : ℝ, HasDerivAt x (A.mulVec (x t)) t :=
  Iff.rfl

/-- Differentiable vector function $\boldsymbol{\phi} : \mathbb{R} \to \mathbb{R}^2$ satisfying
the perturbation bound $\|\boldsymbol{\phi}'(t) - A\boldsymbol{\phi}(t)\|_\infty \le \varepsilon$
for all $t \in \mathbb{R}$. -/
def IsPerturbedSolution (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ)
    (φ : ℝ → (Fin 2 → ℝ)) : Prop :=
  Differentiable ℝ φ ∧ ∀ t : ℝ, ‖deriv φ t - A.mulVec (φ t)‖ ≤ ε

/-- Unfolding lemma for `IsPerturbedSolution`. -/
theorem isPerturbedSolution_def (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ)
    (φ : ℝ → (Fin 2 → ℝ)) :
    IsPerturbedSolution A ε φ ↔
      Differentiable ℝ φ ∧ ∀ t : ℝ, ‖deriv φ t - A.mulVec (φ t)‖ ≤ ε :=
  Iff.rfl

/-- The linear system $\mathbf{x}'(t) = A\mathbf{x}(t)$ is Hyers-Ulam stable on $\mathbb{R}$
with Hyers-Ulam stability constant $K$. -/
def IsHUSWithConstant (A : Matrix (Fin 2) (Fin 2) ℝ) (K : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ φ : ℝ → (Fin 2 → ℝ), IsPerturbedSolution A ε φ →
    ∃ x : ℝ → (Fin 2 → ℝ), IsSystemSolution A x ∧ ∀ t : ℝ, ‖φ t - x t‖ ≤ K * ε

/-- Unfolding lemma for `IsHUSWithConstant`. -/
theorem isHUSWithConstant_def (A : Matrix (Fin 2) (Fin 2) ℝ) (K : ℝ) :
    IsHUSWithConstant A K ↔
      ∀ ε : ℝ, 0 < ε → ∀ φ : ℝ → (Fin 2 → ℝ), IsPerturbedSolution A ε φ →
        ∃ x : ℝ → (Fin 2 → ℝ), IsSystemSolution A x ∧ ∀ t : ℝ, ‖φ t - x t‖ ≤ K * ε :=
  Iff.rfl

/-- The linear system $\mathbf{x}'(t) = A\mathbf{x}(t)$ is Hyers-Ulam stable on $\mathbb{R}$,
i.e., there exists a Hyers-Ulam stability constant $K$. -/
def IsHyersUlamStable (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ K : ℝ, IsHUSWithConstant A K

/-- Unfolding lemma for `IsHyersUlamStable`. -/
theorem isHyersUlamStable_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsHyersUlamStable A ↔ ∃ K : ℝ, IsHUSWithConstant A K :=
  Iff.rfl

/-- $K$ is the best (minimal) Hyers-Ulam stability constant for $\mathbf{x}'(t) = A\mathbf{x}(t)$
on $\mathbb{R}$. -/
def IsBestHUSConstant (A : Matrix (Fin 2) (Fin 2) ℝ) (K : ℝ) : Prop :=
  IsHUSWithConstant A K ∧ ∀ K' : ℝ, IsHUSWithConstant A K' → K ≤ K'

/-- Unfolding lemma for `IsBestHUSConstant`. -/
theorem isBestHUSConstant_def (A : Matrix (Fin 2) (Fin 2) ℝ) (K : ℝ) :
    IsBestHUSConstant A K ↔
      IsHUSWithConstant A K ∧ ∀ K' : ℝ, IsHUSWithConstant A K' → K ≤ K' :=
  Iff.rfl

/-- Every Hyers-Ulam stability constant is nonnegative. -/
theorem IsHUSWithConstant.nonneg {A : Matrix (Fin 2) (Fin 2) ℝ} {K : ℝ}
    (hK : IsHUSWithConstant A K) : 0 ≤ K := by
  have h0 : IsPerturbedSolution A 1 (fun _ ↦ 0) :=
    ⟨differentiable_const 0, fun _ ↦ by simp⟩
  obtain ⟨x, _, hx⟩ := hK 1 zero_lt_one _ h0
  have h1 := hx 0
  simpa using le_trans (norm_nonneg _) h1

/-- Monotonicity of Hyers-Ulam stability constants. -/
theorem IsHUSWithConstant.mono {A : Matrix (Fin 2) (Fin 2) ℝ} {K K' : ℝ}
    (hK : IsHUSWithConstant A K) (hKK' : K ≤ K') : IsHUSWithConstant A K' := by
  intro ε hε φ hφ
  obtain ⟨x, hxsol, hx⟩ := hK ε hε φ hφ
  exact ⟨x, hxsol, fun t ↦ (hx t).trans (mul_le_mul_of_nonneg_right hKK' hε.le)⟩

/-- Time-reversal symmetry $t \mapsto -t$: $K$ is a Hyers-Ulam stability constant for $-A$
if and only if $K$ is a Hyers-Ulam stability constant for $A$. -/
theorem isHUSWithConstant_neg_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (K : ℝ) :
    IsHUSWithConstant (-A) K ↔ IsHUSWithConstant A K := by
  suffices h : ∀ B : Matrix (Fin 2) (Fin 2) ℝ, IsHUSWithConstant B K → IsHUSWithConstant (-B) K from
    ⟨fun hneg ↦ neg_neg A ▸ h (-A) hneg, h A⟩
  intro B hB ε hε φ ⟨hdiff, hbound⟩
  let ψ : ℝ → (Fin 2 → ℝ) := fun t ↦ φ (-t)
  have hψ_diff : Differentiable ℝ ψ := hdiff.comp differentiable_neg
  have hψ_bound : ∀ t : ℝ, ‖deriv ψ t - B.mulVec (ψ t)‖ ≤ ε := by
    intro t
    have hd : HasDerivAt ψ (-deriv φ (-t)) t := by
      convert (hdiff (-t)).hasDerivAt.scomp t (hasDerivAt_neg t) using 1
      · rfl
      · rw [neg_one_smul]
    rw [hd.deriv]
    have heq : -deriv φ (-t) - B.mulVec (φ (-t)) = -(deriv φ (-t) - (-B).mulVec (φ (-t))) := by
      rw [Matrix.neg_mulVec]
      abel
    rw [heq, norm_neg]
    exact hbound (-t)
  obtain ⟨y, hysol, hy⟩ := hB ε hε ψ ⟨hψ_diff, hψ_bound⟩
  refine ⟨fun t ↦ y (-t), fun t ↦ ?_, fun t ↦ ?_⟩
  · have hd : HasDerivAt (fun s ↦ y (-s)) (-(B.mulVec (y (-t)))) t := by
      convert (hysol (-t)).scomp t (hasDerivAt_neg t) using 1
      · rfl
      · rw [neg_one_smul]
    rwa [← Matrix.neg_mulVec] at hd
  · simpa [ψ] using hy (-t)

/-- Time-reversal invariance of Hyers-Ulam stability under $A \mapsto -A$. -/
theorem isHyersUlamStable_neg_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsHyersUlamStable (-A) ↔ IsHyersUlamStable A :=
  exists_congr (fun K ↦ isHUSWithConstant_neg_iff A K)

/-- Time-reversal invariance of the best Hyers-Ulam stability constant under $A \mapsto -A$. -/
theorem isBestHUSConstant_neg_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (K : ℝ) :
    IsBestHUSConstant (-A) K ↔ IsBestHUSConstant A K := by
  simp only [IsBestHUSConstant, isHUSWithConstant_neg_iff]

private lemma finset_univ_fin2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide

/-- Explicit $\ell^\infty$ norm formula $\|\mathbf{v}\|_\infty = \max\{|v_0|, |v_1|\}$ on
$\mathbb{R}^2$. -/
theorem norm_vec2_eq (v : Fin 2 → ℝ) : ‖v‖ = max |v 0| |v 1| := by
  rw [Pi.norm_def, finset_univ_fin2, Finset.sup_insert, Finset.sup_singleton]
  simp [Real.norm_eq_abs, NNReal.coe_max]

/-- Explicit $\ell^\infty$ induced matrix norm formula
$\|A\|_\infty = \max\{|a_{00}| + |a_{01}|, |a_{10}| + |a_{11}|\}$ on $2 \times 2$ real
matrices. -/
theorem linfty_norm_mat2_eq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A‖ = max (|A 0 0| + |A 0 1|) (|A 1 0| + |A 1 1|) := by
  rw [Matrix.linfty_opNorm_def]
  simp_rw [Fin.sum_univ_two]
  rw [finset_univ_fin2, Finset.sup_insert, Finset.sup_singleton]
  simp [Real.norm_eq_abs, NNReal.coe_max]

/-- Explicit adjugate inverse formula for a $2 \times 2$ real matrix. -/
theorem inv_mat2_eq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A⁻¹ = (A.det)⁻¹ • !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two]

/-- Explicit $\ell^\infty$ norm formula for $A^{-1}$. -/
theorem linfty_norm_inv_mat2_eq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A⁻¹‖ = max (|A 1 1| + |A 0 1|) (|A 1 0| + |A 0 0|) / |A.det| := by
  rw [inv_mat2_eq A, linfty_norm_mat2_eq]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, abs_mul, abs_inv, abs_neg]
  rw [← mul_add, ← mul_add, ← mul_max_of_nonneg _ _ (inv_nonneg.mpr (abs_nonneg _)), div_eq_inv_mul]

/-- Entrywise derivative of a time-dependent matrix-vector product $M(t)\mathbf{v}(t)$. -/
private theorem hasDerivAt_mat_mulVec {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {M' : Matrix (Fin 2) (Fin 2) ℝ} {v : ℝ → (Fin 2 → ℝ)} {v' : Fin 2 → ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s : ℝ ↦ (M s).mulVec (v s)) (M'.mulVec (v t) + (M t).mulVec v') t := by
  rw [hasDerivAt_pi]
  intro i
  have hM0 : HasDerivAt (fun s ↦ M s i 0) (M' i 0) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) 0
  have hM1 : HasDerivAt (fun s ↦ M s i 1) (M' i 1) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) 1
  have hv0 : HasDerivAt (fun s ↦ v s 0) (v' 0) t := hasDerivAt_pi.mp hv 0
  have hv1 : HasDerivAt (fun s ↦ v s 1) (v' 1) t := hasDerivAt_pi.mp hv 1
  convert (hM0.mul hv0).add (hM1.mul hv1) using 1
  · ext s; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- Derivative of $t \mapsto e^{-tA}$ is $-e^{-tA} A$. -/
theorem hasDerivAt_exp_neg_smul (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • A))
      (-(NormedSpace.exp ((-t) • A) * A)) t := by
  have h1 := (hasDerivAt_exp_smul_const A (-t)).scomp t (hasDerivAt_neg t)
  convert h1 using 1
  all_goals first | rfl | (rw [neg_one_smul]; rfl)

/-- Derivative of $t \mapsto e^{tA}\mathbf{v}$ is $A(e^{tA}\mathbf{v})$. -/
theorem hasDerivAt_exp_smul_mulVec (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A)).mulVec v)
      (A.mulVec ((NormedSpace.exp (t • A)).mulVec v)) t := by
  have h1 := hasDerivAt_mat_mulVec (hasDerivAt_exp_smul_const' A t) (hasDerivAt_const t v)
  convert h1 using 1
  all_goals first | rfl | (rw [← Matrix.mulVec_mulVec v, Matrix.mulVec_zero, add_zero]; rfl)

/-- Derivative of $t \mapsto e^{-tA}\mathbf{v}$ is $-e^{-tA}(A\mathbf{v})$. -/
theorem hasDerivAt_exp_neg_smul_mulVec (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp ((-s) • A)).mulVec v)
      (-((NormedSpace.exp ((-t) • A)).mulVec (A.mulVec v))) t := by
  have h1 := hasDerivAt_mat_mulVec (hasDerivAt_exp_neg_smul A t) (hasDerivAt_const t v)
  convert h1 using 1
  simp [Matrix.neg_mulVec, Matrix.mulVec_mulVec]

/-- Product identity $e^{sA} e^{tA} = e^{(s + t)A}$. -/
theorem exp_smul_mul_exp_smul (A : Matrix (Fin 2) (Fin 2) ℝ) (s t : ℝ) :
    NormedSpace.exp (s • A) * NormedSpace.exp (t • A) = NormedSpace.exp ((s + t) • A) := by
  rw [add_smul]
  exact (NormedSpace.exp_add_of_commute ((Commute.refl A).smul_left s |>.smul_right t)).symm

/-- Inverse identity $e^{tA} e^{-tA} = I_2$. -/
theorem exp_smul_mul_exp_neg_smul (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
  rw [exp_smul_mul_exp_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

/-- Inverse identity $e^{-tA} e^{tA} = I_2$. -/
theorem exp_neg_smul_mul_exp_smul (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    NormedSpace.exp ((-t) • A) * NormedSpace.exp (t • A) = 1 := by
  rw [exp_smul_mul_exp_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]

/-- For every $\mathbf{x}_0 \in \mathbb{R}^2$, $\mathbf{x}(t) = e^{tA}\mathbf{x}_0$ is an
exact solution of $\mathbf{x}'(t) = A\mathbf{x}(t)$. -/
theorem exp_smul_isSystemSolution (A : Matrix (Fin 2) (Fin 2) ℝ) (x₀ : Fin 2 → ℝ) :
    IsSystemSolution A (fun t : ℝ ↦ (NormedSpace.exp (t • A)).mulVec x₀) :=
  fun t ↦ hasDerivAt_exp_smul_mulVec A x₀ t

/-- Every exact solution of $\mathbf{x}'(t) = A\mathbf{x}(t)$ has the exponential form
$\mathbf{x}(t) = e^{tA}\mathbf{x}(0)$. -/
theorem isSystemSolution_eq_exp_smul {A : Matrix (Fin 2) (Fin 2) ℝ} {x : ℝ → (Fin 2 → ℝ)}
    (hx : IsSystemSolution A x) (t : ℝ) :
    x t = (NormedSpace.exp (t • A)).mulVec (x 0) := by
  let ψ : ℝ → (Fin 2 → ℝ) := fun s ↦ (NormedSpace.exp ((-s) • A)).mulVec (x s)
  have hψ : ∀ s : ℝ, HasDerivAt ψ 0 s := by
    intro s
    have hprod := hasDerivAt_mat_mulVec (hasDerivAt_exp_neg_smul A s) (hx s)
    convert hprod using 1
    simp only [Matrix.neg_mulVec, Matrix.mulVec_mulVec, neg_add_cancel]
  have hconst : ψ t = ψ 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hψ s).differentiableAt) (fun s ↦ (hψ s).deriv) t 0
  have h0 : (NormedSpace.exp ((-t) • A)).mulVec (x t) = x 0 := by
    simpa [ψ] using hconst
  calc
    x t = (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec (x t) := by rw [Matrix.one_mulVec]
    _ = (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)).mulVec (x t) := by
      rw [exp_smul_mul_exp_neg_smul]
    _ = (NormedSpace.exp (t • A)).mulVec ((NormedSpace.exp ((-t) • A)).mulVec (x t)) := by
      rw [Matrix.mulVec_mulVec]
    _ = (NormedSpace.exp (t • A)).mulVec (x 0) := by rw [h0]

/-- Variation-of-parameters (Duhamel) formula for any differentiable vector function
$\boldsymbol{\phi}$ with
$\|\boldsymbol{\phi}'(t) - A\boldsymbol{\phi}(t)\|_\infty \le \varepsilon$. -/
theorem variation_of_parameters {A : Matrix (Fin 2) (Fin 2) ℝ} {ε : ℝ} {φ : ℝ → (Fin 2 → ℝ)}
    (hφ : IsPerturbedSolution A ε φ) (t : ℝ) :
    φ t = (NormedSpace.exp (t • A)).mulVec (φ 0) +
      ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • A)).mulVec (deriv φ s - A.mulVec (φ s)) := by
  obtain ⟨hdiff, hbound⟩ := hφ
  let q : ℝ → (Fin 2 → ℝ) := fun s ↦ deriv φ s - A.mulVec (φ s)
  let ψ : ℝ → (Fin 2 → ℝ) := fun s ↦ (NormedSpace.exp ((-s) • A)).mulVec (φ s)
  let g : ℝ → (Fin 2 → ℝ) := fun s ↦ (NormedSpace.exp ((-s) • A)).mulVec (q s)
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (g s) s := by
    intro s
    have hprod := hasDerivAt_mat_mulVec (hasDerivAt_exp_neg_smul A s) (hdiff s).hasDerivAt
    convert hprod using 1
    simp only [g, q, Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_sub]
    abel
  have hg_int : IntervalIntegrable g volume 0 t := by
    have hmeas : Measurable g := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      have hE : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • A)) :=
        (differentiable_exp_smul_const ℝ A).comp differentiable_neg |>.continuous
      have h0 : Measurable (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) i 0 * q s 0) :=
        ((continuous_apply 0).comp ((continuous_apply i).comp hE)).measurable.mul
          ((measurable_pi_iff.mp (measurable_deriv φ) 0).sub
            (((continuous_apply 0).comp
              ((Matrix.mulVecLin A).toContinuousLinearMap.continuous.comp
                hdiff.continuous)).measurable))
      have h1 : Measurable (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) i 1 * q s 1) :=
        ((continuous_apply 1).comp ((continuous_apply i).comp hE)).measurable.mul
          ((measurable_pi_iff.mp (measurable_deriv φ) 1).sub
            (((continuous_apply 1).comp
              ((Matrix.mulVecLin A).toContinuousLinearMap.continuous.comp
                hdiff.continuous)).measurable))
      convert h0.add h1 using 1
      ext s
      simp [g, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hcont : ContinuousOn (fun s : ℝ ↦ ‖NormedSpace.exp ((-s) • A)‖) (Set.uIcc 0 t) :=
      ((differentiable_exp_smul_const ℝ A |>.comp
        differentiable_neg).continuous.norm).continuousOn
    obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hcont
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M * max ε 0))
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    have hs' : s ∈ Set.uIcc 0 t := Set.uIoc_subset_uIcc hs
    have hMs : ‖NormedSpace.exp ((-s) • A)‖ ≤ M := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hM s hs'
    calc
      ‖g s‖ ≤ ‖NormedSpace.exp ((-s) • A)‖ * ‖q s‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ M * max ε 0 :=
        mul_le_mul hMs ((hbound s).trans (le_max_left _ _)) (norm_nonneg _)
          ((norm_nonneg _).trans hMs)
  have hftc : ∫ s in (0 : ℝ)..t, g s = ψ t - ψ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hψ_deriv s) hg_int
  have hlin : (NormedSpace.exp (t • A)).mulVec (∫ s in (0 : ℝ)..t, g s) =
      ∫ s in (0 : ℝ)..t, (NormedSpace.exp (t • A)).mulVec (g s) :=
    ((Matrix.mulVecLin (NormedSpace.exp (t • A))).toContinuousLinearMap.intervalIntegral_comp_comm
      hg_int).symm
  have hkern : (fun s : ℝ ↦ (NormedSpace.exp (t • A)).mulVec (g s)) =
      fun s : ℝ ↦ (NormedSpace.exp ((t - s) • A)).mulVec (q s) := by
    funext s
    dsimp [g]
    rw [Matrix.mulVec_mulVec, exp_smul_mul_exp_smul, ← sub_eq_add_neg]
  calc
    φ t = (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec (φ t) := by rw [Matrix.one_mulVec]
    _ = (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)).mulVec (φ t) := by
      rw [exp_smul_mul_exp_neg_smul]
    _ = (NormedSpace.exp (t • A)).mulVec (ψ t) := by simp [ψ, Matrix.mulVec_mulVec]
    _ = (NormedSpace.exp (t • A)).mulVec (ψ 0 + (ψ t - ψ 0)) := by rw [add_sub_cancel]
    _ = (NormedSpace.exp (t • A)).mulVec (ψ 0) +
          (NormedSpace.exp (t • A)).mulVec (∫ s in (0 : ℝ)..t, g s) := by
      rw [Matrix.mulVec_add, hftc]
    _ = (NormedSpace.exp (t • A)).mulVec (φ 0) +
          ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • A)).mulVec (q s) := by
      simp only [ψ, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, hlin, hkern]

end Papers.arxiv_2203_13065

end
