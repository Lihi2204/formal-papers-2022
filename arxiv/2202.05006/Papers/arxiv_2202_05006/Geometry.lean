module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Hörnedal, Nicoletta Carabba,
   Apollonas S. Matsoukas-Roubeas, Adolfo del Campo, "Ultimate Speed Limits to the Growth of
   Operator Complexity", arXiv:2202.05006 (v2), https://arxiv.org/abs/2202.05006, DOI:
   https://doi.org/10.1038/s42005-022-00985-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Unitary
public import PaperLib.Analysis.Matrix.SpecialUnitaryExp
public import PaperLib.LinearAlgebra.QuantumInformation.Basic
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2202_05006.DispersionBound
public import Papers.arxiv_2202_05006.KrylovDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Geometrical Interpretation of the Saturation of the Dispersion Bound

Formalization of Methods §2 and Heisenberg-orbit kinematics of *Ultimate Speed Limits to the
Growth of Operator Complexity* (`arXiv:2202.05006v2`, `KCbound.tex:302–303, 483–495`):
1. The $2D$-dimensional real Euclidean structure on `KrylovSpaceFin D` with metric
   $g(A, B) = \mathrm{Re}\langle A | B \rangle$, unit sphere `unitSphereFin D`, and tangent
   space `tangentSpaceFin D A`.
2. The complexity functional $K(A) = \mathrm{Re}\langle A | \mathcal{K} A \rangle$, the
   erratum-repaired differential `complexityDiffFin` (repairing `KCbound.tex:487`, where
   `paperTypoDiffFin` omits $\mathcal{K}$ and vanishes on $T_A S$), and the unique gradient
   $\nabla K(A) = 2(\mathcal{K} - K(A))A \in T_A S$.
3. Norm identities $\|\nabla K(A)\| = 2\Delta\mathcal{K}$, $\|\partial_t \mathcal{O}(t)\| = b_1$,
   the rate identity $\partial_t K(t) = g(\nabla K(\mathcal{O}(t)), \partial_t \mathcal{O}(t))$,
   the geometric Cauchy–Schwarz dispersion bound with exact collinearity saturation criterion,
   and initial gradient vanishing / saturation at $t = 0$.
4. Unitary orbit $\{U^\dagger \mathcal{O} U \mid U \in \mathrm{U}(d)\}$, Heisenberg evolution
   $\mathcal{O}(t) = e^{itH}\mathcal{O}e^{-itH} = e^{it\mathcal{L}}\mathcal{O}$, tangent space
   `unitaryOrbitTangentSpace`, strict properness inside the Hilbert–Schmidt unit sphere (via
   concrete $d = 2$ witnesses), and Krylov-to-matrix bridge showing $\nabla K$ maps into
   `unitaryOrbitTangentSpace` at $t = 0$ and whenever collinear with $\partial_t \mathcal{O}(t)$
   or saturating the dispersion bound.
-/

noncomputable section

open scoped ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_2202_05006

public section

/-! ### 1. Euclidean Real Metric, Unit Sphere, and Tangent Space (`KCbound.tex:487`) -/

/-- `KrylovSpaceFin D` is a $2D$-dimensional real vector space (`KCbound.tex:487`). -/
theorem finrank_krylovSpaceFin (D : ℕ) :
    Module.finrank ℝ (KrylovSpaceFin D) = 2 * D := by
  rw [finrank_real_of_complex, finrank_euclideanSpace_fin]

/-- The real Euclidean metric $g(A, B) = \mathrm{Re}\langle A | B \rangle$ on the
$2D$-dimensional real vector space underlying `KrylovSpaceFin D` (`KCbound.tex:487`). -/
def realMetricFin {D : ℕ} (A B : KrylovSpaceFin D) : ℝ :=
  (⟪A, B⟫_ℂ).re

lemma realMetricFin_def {D : ℕ} (A B : KrylovSpaceFin D) :
    realMetricFin A B = (⟪A, B⟫_ℂ).re := by
  unfold realMetricFin
  rfl

@[simp]
lemma realMetricFin_apply {D : ℕ} (A B : KrylovSpaceFin D) :
    realMetricFin A B = (⟪A, B⟫_ℂ).re := by
  unfold realMetricFin
  rfl

/-- Symmetry of the real Euclidean metric: $g(A, B) = g(B, A)$. -/
theorem realMetricFin_symm {D : ℕ} (A B : KrylovSpaceFin D) :
    realMetricFin A B = realMetricFin B A := by
  rw [realMetricFin_apply, realMetricFin_apply, ← inner_conj_symm B A, Complex.conj_re]

/-- Left additivity of `realMetricFin`. -/
theorem realMetricFin_add_left {D : ℕ} (A₁ A₂ B : KrylovSpaceFin D) :
    realMetricFin (A₁ + A₂) B = realMetricFin A₁ B + realMetricFin A₂ B := by
  simp only [realMetricFin_apply, inner_add_left, Complex.add_re]

/-- Right additivity of `realMetricFin`. -/
theorem realMetricFin_add_right {D : ℕ} (A B₁ B₂ : KrylovSpaceFin D) :
    realMetricFin A (B₁ + B₂) = realMetricFin A B₁ + realMetricFin A B₂ := by
  simp only [realMetricFin_apply, inner_add_right, Complex.add_re]

/-- Left subtraction linearity of `realMetricFin`. -/
theorem realMetricFin_sub_left {D : ℕ} (A₁ A₂ B : KrylovSpaceFin D) :
    realMetricFin (A₁ - A₂) B = realMetricFin A₁ B - realMetricFin A₂ B := by
  simp only [realMetricFin_apply, inner_sub_left, Complex.sub_re]

/-- Right subtraction linearity of `realMetricFin`. -/
theorem realMetricFin_sub_right {D : ℕ} (A B₁ B₂ : KrylovSpaceFin D) :
    realMetricFin A (B₁ - B₂) = realMetricFin A B₁ - realMetricFin A B₂ := by
  simp only [realMetricFin_apply, inner_sub_right, Complex.sub_re]

/-- Left $\mathbb{R}$-homogeneity of `realMetricFin`. -/
theorem realMetricFin_smul_left {D : ℕ} (c : ℝ) (A B : KrylovSpaceFin D) :
    realMetricFin (c • A) B = c * realMetricFin A B := by
  rw [realMetricFin_apply, realMetricFin_apply, ← Complex.coe_smul, inner_smul_left,
    Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Right $\mathbb{R}$-homogeneity of `realMetricFin`. -/
theorem realMetricFin_smul_right {D : ℕ} (c : ℝ) (A B : KrylovSpaceFin D) :
    realMetricFin A (c • B) = c * realMetricFin A B := by
  rw [realMetricFin_symm, realMetricFin_smul_left, realMetricFin_symm]

/-- Left zero evaluation of `realMetricFin`. -/
theorem realMetricFin_zero_left {D : ℕ} (B : KrylovSpaceFin D) :
    realMetricFin 0 B = 0 := by
  simp [realMetricFin_apply]

/-- Right zero evaluation of `realMetricFin`. -/
theorem realMetricFin_zero_right {D : ℕ} (A : KrylovSpaceFin D) :
    realMetricFin A 0 = 0 := by
  simp [realMetricFin_apply]

/-- The squared norm equals $g(A, A)$: $\|A\|^2 = \mathrm{Re}\langle A | A \rangle$. -/
theorem norm_sq_eq_realMetricFin {D : ℕ} (A : KrylovSpaceFin D) :
    ‖A‖ ^ 2 = realMetricFin A A := by
  rw [realMetricFin_apply, inner_self_eq_norm_sq_to_K]
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Non-negativity of the quadratic form $g(A, A) \ge 0$. -/
theorem realMetricFin_self_nonneg {D : ℕ} (A : KrylovSpaceFin D) :
    0 ≤ realMetricFin A A := by
  rw [← norm_sq_eq_realMetricFin]
  exact sq_nonneg _

/-- Positive definiteness of `realMetricFin`: $g(A, A) = 0 \iff A = 0$. -/
theorem realMetricFin_self_eq_zero_iff {D : ℕ} (A : KrylovSpaceFin D) :
    realMetricFin A A = 0 ↔ A = 0 := by
  rw [← norm_sq_eq_realMetricFin, sq_eq_zero_iff, norm_eq_zero]

/-- Strict positivity of `realMetricFin`: $0 < g(A, A)$ for $A \ne 0$. -/
theorem realMetricFin_self_pos {D : ℕ} {A : KrylovSpaceFin D} (hA : A ≠ 0) :
    0 < realMetricFin A A := by
  rw [← norm_sq_eq_realMetricFin]
  exact pow_pos (norm_pos_iff.mpr hA) 2

/-- Real Cauchy–Schwarz inequality for `realMetricFin`:
$|g(A, B)| \le \|A\|\,\|B\|$. -/
theorem abs_realMetricFin_le_norm_mul_norm {D : ℕ} (A B : KrylovSpaceFin D) :
    |realMetricFin A B| ≤ ‖A‖ * ‖B‖ := by
  rw [realMetricFin_apply]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm A B)

/-- Exact saturation criterion for the real Cauchy–Schwarz inequality on `realMetricFin`:
$|g(A, B)| = \|A\|\,\|B\|$ holds if and only if $A$ and $B$ are $\mathbb{R}$-collinear
($A = 0$, or $B = 0$, or $B = c \cdot A$ for some $c \in \mathbb{R}$). -/
theorem abs_realMetricFin_eq_norm_mul_norm_iff {D : ℕ} (A B : KrylovSpaceFin D) :
    |realMetricFin A B| = ‖A‖ * ‖B‖ ↔ A = 0 ∨ ∃ c : ℝ, B = c • A := by
  constructor
  · intro h
    by_cases hA : A = 0
    · exact Or.inl hA
    · right
      have hAnorm : ‖A‖ ≠ 0 := norm_ne_zero_iff.mpr hA
      have hA2 : ‖A‖ ^ 2 ≠ 0 := pow_ne_zero 2 hAnorm
      refine ⟨realMetricFin A B / ‖A‖ ^ 2, ?_⟩
      set c : ℝ := realMetricFin A B / ‖A‖ ^ 2
      have hsq : ‖B - c • A‖ ^ 2 = 0 := by
        rw [norm_sq_eq_realMetricFin, realMetricFin_sub_left, realMetricFin_sub_right,
          realMetricFin_sub_right, realMetricFin_smul_left, realMetricFin_smul_right,
          realMetricFin_smul_right, realMetricFin_smul_left, realMetricFin_symm B A,
          ← norm_sq_eq_realMetricFin A, ← norm_sq_eq_realMetricFin B]
        have hsq_eq : realMetricFin A B ^ 2 = ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
          have := congrArg (fun x : ℝ ↦ x ^ 2) h
          simpa only [sq_abs, mul_pow] using this
        dsimp only [c]
        field_simp [hA2]
        linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · rintro (rfl | ⟨c, rfl⟩)
    · simp
    · rw [realMetricFin_smul_right, ← norm_sq_eq_realMetricFin, abs_mul,
        abs_of_nonneg (sq_nonneg ‖A‖), norm_smul, Real.norm_eq_abs]
      ring

/-- The unit sphere $S = \{A \in \mathrm{KrylovSpaceFin}\ D \mid \|A\| = 1\}$
(`KCbound.tex:487`). -/
def unitSphereFin (D : ℕ) : Set (KrylovSpaceFin D) :=
  {A | ‖A‖ = 1}

lemma unitSphereFin_def (D : ℕ) : unitSphereFin D = {A : KrylovSpaceFin D | ‖A‖ = 1} := by
  unfold unitSphereFin
  rfl

@[simp]
lemma mem_unitSphereFin_iff {D : ℕ} {A : KrylovSpaceFin D} :
    A ∈ unitSphereFin D ↔ ‖A‖ = 1 := by
  rw [unitSphereFin_def, Set.mem_ofPred_eq]

lemma mem_unitSphereFin_iff_isNormalizedState {D : ℕ} {A : KrylovSpaceFin D} :
    A ∈ unitSphereFin D ↔ QuantumInformation.IsNormalizedState A := by
  rw [mem_unitSphereFin_iff, QuantumInformation.isNormalizedState_iff]

lemma krylovStateFin_mem_unitSphereFin (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    krylovStateFin D b hD t ∈ unitSphereFin D :=
  mem_unitSphereFin_iff_isNormalizedState.mpr (isNormalizedState_krylovStateFin D b hD t)

/-- The tangent space $T_A S = \{v \in \mathrm{KrylovSpaceFin}\ D \mid g(A, v) = 0\}$ to the unit
sphere at $A$ (`KCbound.tex:487`), bundled as a real submodule. -/
def tangentSpaceFin (D : ℕ) (A : KrylovSpaceFin D) : Submodule ℝ (KrylovSpaceFin D) where
  carrier := {v | realMetricFin A v = 0}
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq] at hu hv ⊢
    rw [realMetricFin_add_right, hu, hv, add_zero]
  zero_mem' := by simp
  smul_mem' c {v} hv := by
    simp only [Set.mem_ofPred_eq] at hv ⊢
    rw [realMetricFin_smul_right, hv, mul_zero]

lemma tangentSpaceFin_def (D : ℕ) (A : KrylovSpaceFin D) :
    (tangentSpaceFin D A : Set (KrylovSpaceFin D)) = {v | realMetricFin A v = 0} := by
  unfold tangentSpaceFin
  rfl

@[simp]
lemma mem_tangentSpaceFin_iff {D : ℕ} {A v : KrylovSpaceFin D} :
    v ∈ tangentSpaceFin D A ↔ realMetricFin A v = 0 := by
  change v ∈ (tangentSpaceFin D A : Set (KrylovSpaceFin D)) ↔ _
  rw [tangentSpaceFin_def, Set.mem_ofPred_eq]

/-- Any differentiable curve $\gamma : \mathbb{R} \to \mathrm{KrylovSpaceFin}\ D$ lying on the
unit sphere has its velocity vector in `tangentSpaceFin D (γ t)`. -/
theorem velocity_mem_tangentSpaceFin_of_mem_unitSphereFin {D : ℕ}
    {γ : ℝ → KrylovSpaceFin D} {v : KrylovSpaceFin D} {t : ℝ}
    (hγ : ∀ s : ℝ, γ s ∈ unitSphereFin D) (hderiv : HasDerivAt γ v t) :
    v ∈ tangentSpaceFin D (γ t) := by
  have hconst : (fun s : ℝ ↦ ⟪γ s, γ s⟫_ℂ) = fun _ ↦ (1 : ℂ) := by
    ext s
    rw [inner_self_eq_norm_sq_to_K, mem_unitSphereFin_iff.mp (hγ s)]
    simp
  have hd1 : HasDerivAt (fun s : ℝ ↦ ⟪γ s, γ s⟫_ℂ) (⟪γ t, v⟫_ℂ + ⟪v, γ t⟫_ℂ) t :=
    hderiv.inner ℂ hderiv
  have hd2 : HasDerivAt (fun s : ℝ ↦ ⟪γ s, γ s⟫_ℂ) 0 t := by
    rw [hconst]
    exact hasDerivAt_const t (1 : ℂ)
  have hzero : ⟪γ t, v⟫_ℂ + ⟪v, γ t⟫_ℂ = 0 := hd1.unique hd2
  have hre := congrArg Complex.re hzero
  rw [Complex.add_re, Complex.zero_re, ← realMetricFin_apply, ← realMetricFin_apply,
    realMetricFin_symm v (γ t)] at hre
  rw [mem_tangentSpaceFin_iff]
  linarith

/-! ### 2. Complexity Functional, Repaired Differential, and Gradient (`KCbound.tex:487–491`) -/

/-- The Krylov complexity functional $K(A) = \mathrm{Re}\langle A | \mathcal{K} A \rangle$ on
`KrylovSpaceFin D` (`KCbound.tex:487`). -/
def complexityFunctionalFin {D : ℕ} (A : KrylovSpaceFin D) : ℝ :=
  (⟪A, complexityOpFin D A⟫_ℂ).re

lemma complexityFunctionalFin_def {D : ℕ} (A : KrylovSpaceFin D) :
    complexityFunctionalFin A = (⟪A, complexityOpFin D A⟫_ℂ).re := by
  unfold complexityFunctionalFin
  rfl

@[simp]
lemma complexityFunctionalFin_apply {D : ℕ} (A : KrylovSpaceFin D) :
    complexityFunctionalFin A = (⟪A, complexityOpFin D A⟫_ℂ).re := by
  unfold complexityFunctionalFin
  rfl

/-- `complexityFunctionalFin A` coincides with `QuantumInformation.expectationValue`. -/
theorem complexityFunctionalFin_eq_expectationValue {D : ℕ} (A : KrylovSpaceFin D) :
    complexityFunctionalFin A = QuantumInformation.expectationValue (complexityOpFin D) A := by
  rw [complexityFunctionalFin_apply, QuantumInformation.expectationValue_apply]

/-- Along unitary Krylov evolution, $K(\mathcal{O}(t)) = K(t)$ (`KCbound.tex:487`). -/
theorem complexityFunctionalFin_krylovStateFin (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    complexityFunctionalFin (krylovStateFin D b hD t) = krylovComplexityFin D b hD t := by
  rw [complexityFunctionalFin_eq_expectationValue, krylovComplexityFin_eq_expectationValue]

/-- **Erratum-repaired differential** of Krylov complexity (`KCbound.tex:487` wrote
$\langle \dot{A} | A \rangle + \langle A | \dot{A} \rangle$, omitting $\mathcal{K}$):
$dK_A(v) = \langle v | \mathcal{K} A \rangle + \langle A | \mathcal{K} v \rangle$. -/
def complexityDiffFin {D : ℕ} (A v : KrylovSpaceFin D) : ℂ :=
  ⟪v, complexityOpFin D A⟫_ℂ + ⟪A, complexityOpFin D v⟫_ℂ

lemma complexityDiffFin_def {D : ℕ} (A v : KrylovSpaceFin D) :
    complexityDiffFin A v = ⟪v, complexityOpFin D A⟫_ℂ + ⟪A, complexityOpFin D v⟫_ℂ := by
  unfold complexityDiffFin
  rfl

@[simp]
lemma complexityDiffFin_apply {D : ℕ} (A v : KrylovSpaceFin D) :
    complexityDiffFin A v = ⟪v, complexityOpFin D A⟫_ℂ + ⟪A, complexityOpFin D v⟫_ℂ := by
  unfold complexityDiffFin
  rfl

/-- Because $\mathcal{K}$ is symmetric, $dK_A(v)$ is real and equals
$2 g(\mathcal{K} A, v)$. -/
theorem complexityDiffFin_eq_two_mul_realMetricFin {D : ℕ} (A v : KrylovSpaceFin D) :
    complexityDiffFin A v = ((2 * realMetricFin (complexityOpFin D A) v : ℝ) : ℂ) := by
  rw [complexityDiffFin_apply, ← isSymmetric_complexityOpFin D A v,
    ← inner_conj_symm v (complexityOpFin D A)]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re, realMetricFin_apply]
    ring
  · simp only [Complex.add_im, Complex.conj_im, Complex.ofReal_im, neg_add_cancel]

/-- Real part of `complexityDiffFin A v` equals $2 g(\mathcal{K} A, v)$. -/
theorem re_complexityDiffFin_eq {D : ℕ} (A v : KrylovSpaceFin D) :
    (complexityDiffFin A v).re = 2 * realMetricFin (complexityOpFin D A) v := by
  rw [complexityDiffFin_eq_two_mul_realMetricFin, Complex.ofReal_re]

/-- Chain rule for `complexityFunctionalFin` along any differentiable curve $\gamma$:
$\frac{d}{dt} K(\gamma(t)) = \mathrm{Re}(dK_{\gamma(t)}(\dot\gamma(t)))$. -/
theorem hasDerivAt_complexityFunctionalFin {D : ℕ}
    {γ : ℝ → KrylovSpaceFin D} {v : KrylovSpaceFin D} {t : ℝ}
    (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ complexityFunctionalFin (γ s)) (complexityDiffFin (γ t) v).re t := by
  let Kc : KrylovSpaceFin D →L[ℝ] KrylovSpaceFin D :=
    (complexityOpFin D).toContinuousLinearMap.restrictScalars ℝ
  have hKγ : HasDerivAt (fun s ↦ complexityOpFin D (γ s)) (complexityOpFin D v) t := by
    simpa only [Kc, Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
      LinearMap.coe_toContinuousLinearMap'] using Kc.hasFDerivAt.comp_hasDerivAt t hγ
  have hinner : HasDerivAt (fun s ↦ ⟪γ s, complexityOpFin D (γ s)⟫_ℂ)
      (complexityDiffFin (γ t) v) t :=
    (hγ.inner ℂ hKγ).congr_deriv (by rw [complexityDiffFin_apply, add_comm])
  have hre : HasDerivAt (fun s ↦ (⟪γ s, complexityOpFin D (γ s)⟫_ℂ).re)
      (complexityDiffFin (γ t) v).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hinner
  simpa only [complexityFunctionalFin_apply] using hre

/-- The expression $\langle v | A \rangle + \langle A | v \rangle$ literally printed in
`KCbound.tex:487` for $dK(\dot A)$ (missing the complexity operator $\mathcal{K}$). -/
def paperTypoDiffFin {D : ℕ} (A v : KrylovSpaceFin D) : ℂ :=
  ⟪v, A⟫_ℂ + ⟪A, v⟫_ℂ

lemma paperTypoDiffFin_def {D : ℕ} (A v : KrylovSpaceFin D) :
    paperTypoDiffFin A v = ⟪v, A⟫_ℂ + ⟪A, v⟫_ℂ := by
  unfold paperTypoDiffFin
  rfl

@[simp]
lemma paperTypoDiffFin_apply {D : ℕ} (A v : KrylovSpaceFin D) :
    paperTypoDiffFin A v = ⟪v, A⟫_ℂ + ⟪A, v⟫_ℂ := by
  unfold paperTypoDiffFin
  rfl

/-- Erratum witness (`KCbound.tex:487`): the printed formula $\langle v | A \rangle +
\langle A | v \rangle$ vanishes identically on $T_A S$ (it is the differential of $\|A\|^2$,
which is constant on the unit sphere, not the differential of $K(A)$). -/
theorem paperTypoDiffFin_eq_zero_of_mem_tangentSpaceFin {D : ℕ} {A v : KrylovSpaceFin D}
    (hv : v ∈ tangentSpaceFin D A) :
    paperTypoDiffFin A v = 0 := by
  rw [paperTypoDiffFin_apply, ← inner_conj_symm v A]
  have hre : (⟪A, v⟫_ℂ).re = 0 := mem_tangentSpaceFin_iff.mp hv
  apply Complex.ext
  · simp only [Complex.add_re, Complex.conj_re, Complex.zero_re, hre, add_zero]
  · simp only [Complex.add_im, Complex.conj_im, Complex.zero_im, neg_add_cancel]

/-- Concrete witness separating `paperTypoDiffFin` from `complexityDiffFin` on `KrylovSpaceFin 2`
at a normalized state $A = \frac{1}{\sqrt{2}}(|\mathcal{O}_0\rangle + |\mathcal{O}_1\rangle)$
and tangent vector $v = \frac{1}{\sqrt{2}}(-|\mathcal{O}_0\rangle + |\mathcal{O}_1\rangle)$. -/
theorem exists_paperTypoDiffFin_ne_complexityDiffFin :
    ∃ (A v : KrylovSpaceFin 2), A ∈ unitSphereFin 2 ∧ v ∈ tangentSpaceFin 2 A ∧
      paperTypoDiffFin A v = 0 ∧ complexityDiffFin A v = 1 := by
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let A : KrylovSpaceFin 2 := c • (ketFin 2 0 + ketFin 2 1)
  let v : KrylovSpaceFin 2 := c • (-ketFin 2 0 + ketFin 2 1)
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hc2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← sq, inv_pow, h2]; norm_num
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hAA : ⟪A, A⟫_ℂ = 1 := by
    simp only [A, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      inner_ketFin, h01, h10, ↓reduceIte, add_zero, zero_add]
    have hconj : starRingEnd ℂ c = c := Complex.conj_ofReal _
    rw [hconj]
    have : c * (c * 1 + c * 1) = (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 : ℝ) : ℂ) := by
      simp only [c]; push_cast; ring
    rw [this, hc2]; norm_num
  have hAv : ⟪A, v⟫_ℂ = 0 := by
    simp only [A, v, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      inner_neg_right, inner_ketFin, h01, h10, ↓reduceIte]
    ring
  have hA_sph : A ∈ unitSphereFin 2 := by
    rw [mem_unitSphereFin_iff_isNormalizedState,
      QuantumInformation.isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ)]
    exact hAA
  have hv_tan : v ∈ tangentSpaceFin 2 A := by
    rw [mem_tangentSpaceFin_iff, realMetricFin_apply, hAv, Complex.zero_re]
  refine ⟨A, v, hA_sph, hv_tan, paperTypoDiffFin_eq_zero_of_mem_tangentSpaceFin hv_tan, ?_⟩
  have hKA : complexityOpFin 2 A = c • ketFin 2 1 := by
    simp only [A, map_smul, map_add, complexityOpFin_ketFin, Fin.val_zero, Nat.cast_zero,
      zero_smul, zero_add, Fin.val_one, Nat.cast_one, one_smul]
  have hKv : complexityOpFin 2 v = c • ketFin 2 1 := by
    simp only [v, map_smul, map_add, map_neg, complexityOpFin_ketFin, Fin.val_zero,
      Nat.cast_zero, zero_smul, neg_zero, zero_add, Fin.val_one, Nat.cast_one, one_smul]
  rw [complexityDiffFin_apply, hKA, hKv]
  simp only [A, v, inner_smul_left, inner_smul_right, inner_add_left, inner_neg_left,
    inner_ketFin, h01, ↓reduceIte]
  have hconj : starRingEnd ℂ c = c := Complex.conj_ofReal _
  rw [hconj]
  have : c * (c * (-0 + 1)) + c * (c * (0 + 1)) =
      (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 : ℝ) : ℂ) := by
    simp only [c]; push_cast; ring
  rw [this, hc2]; norm_num

/-- The Riemannian gradient of Krylov complexity on the unit sphere (`KCbound.tex:487`):
$\nabla K(A) = 2(\mathcal{K} - K(A))A$. -/
def complexityGradFin {D : ℕ} (A : KrylovSpaceFin D) : KrylovSpaceFin D :=
  (2 : ℂ) • (complexityOpFin D A - (complexityFunctionalFin A : ℂ) • A)

lemma complexityGradFin_def {D : ℕ} (A : KrylovSpaceFin D) :
    complexityGradFin A =
      (2 : ℂ) • (complexityOpFin D A - (complexityFunctionalFin A : ℂ) • A) := by
  unfold complexityGradFin
  rfl

@[simp]
lemma complexityGradFin_apply {D : ℕ} (A : KrylovSpaceFin D) :
    complexityGradFin A =
      (2 : ℂ) • (complexityOpFin D A - (complexityFunctionalFin A : ℂ) • A) := by
  unfold complexityGradFin
  rfl

/-- Relation between `complexityGradFin` and `QuantumInformation.deviationOp`:
$\nabla K(A) = 2 \Delta_A \mathcal{K} (A)$. -/
theorem complexityGradFin_eq_two_smul_deviationOp {D : ℕ} (A : KrylovSpaceFin D) :
    complexityGradFin A = (2 : ℂ) • QuantumInformation.deviationOp (complexityOpFin D) A A := by
  rw [complexityGradFin_apply, QuantumInformation.deviationOp_apply,
    complexityFunctionalFin_eq_expectationValue]

/-- For $A \in S$, the gradient $\nabla K(A)$ is tangent to the unit sphere at $A$
(`KCbound.tex:487`). -/
theorem complexityGradFin_mem_tangentSpaceFin {D : ℕ} {A : KrylovSpaceFin D}
    (hA : A ∈ unitSphereFin D) :
    complexityGradFin A ∈ tangentSpaceFin D A := by
  rw [mem_tangentSpaceFin_iff, complexityGradFin_apply, realMetricFin_apply, inner_smul_right,
    inner_sub_right, inner_smul_right]
  have hAA : ⟪A, A⟫_ℂ = 1 :=
    (mem_unitSphereFin_iff_isNormalizedState.mp hA).inner_self_eq_one
  rw [hAA, mul_one, complexityFunctionalFin_eq_expectationValue,
    QuantumInformation.coe_expectationValue_of_isSymmetric (isSymmetric_complexityOpFin D) A,
    sub_self, mul_zero, Complex.zero_re]

/-- Defining gradient identity (`KCbound.tex:487`): for any $A \in S$ and $v \in T_A S$,
$g(\nabla K(A), v) = \mathrm{Re}(dK_A(v))$. -/
theorem realMetricFin_complexityGradFin_eq {D : ℕ} {A v : KrylovSpaceFin D}
    (hv : v ∈ tangentSpaceFin D A) :
    realMetricFin (complexityGradFin A) v = (complexityDiffFin A v).re := by
  rw [complexityGradFin_apply, re_complexityDiffFin_eq,
    show (2 : ℂ) • (complexityOpFin D A - (complexityFunctionalFin A : ℂ) • A) =
      (2 : ℝ) • (complexityOpFin D A - complexityFunctionalFin A • A) from by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.coe_smul, Complex.coe_smul],
    realMetricFin_smul_left, realMetricFin_sub_left, realMetricFin_smul_left,
    mem_tangentSpaceFin_iff.mp hv, mul_zero, sub_zero]

/-- Uniqueness of the Riemannian gradient (`KCbound.tex:487`): if $w \in T_A S$ satisfies
$g(w, v) = \mathrm{Re}(dK_A(v))$ for all $v \in T_A S$, then $w = \nabla K(A)$. -/
theorem complexityGradFin_unique {D : ℕ} {A w : KrylovSpaceFin D}
    (hA : A ∈ unitSphereFin D) (hw : w ∈ tangentSpaceFin D A)
    (hgrad : ∀ v ∈ tangentSpaceFin D A, realMetricFin w v = (complexityDiffFin A v).re) :
    w = complexityGradFin A := by
  have hdiff_mem : w - complexityGradFin A ∈ tangentSpaceFin D A :=
    (tangentSpaceFin D A).sub_mem hw (complexityGradFin_mem_tangentSpaceFin hA)
  have hzero : realMetricFin (w - complexityGradFin A) (w - complexityGradFin A) = 0 := by
    rw [realMetricFin_sub_left, hgrad _ hdiff_mem,
      realMetricFin_complexityGradFin_eq hdiff_mem, sub_self]
  exact sub_eq_zero.mp ((realMetricFin_self_eq_zero_iff _).mp hzero)

/-! ### 3. Norm Identities, Geometric Dispersion Bound, and Saturation (`KCbound.tex:487–491`) -/

/-- The norm of the gradient equals twice the complexity dispersion (`KCbound.tex:491`):
$\|\nabla K(A)\| = 2\Delta_A \mathcal{K}$. -/
theorem norm_complexityGradFin {D : ℕ} (A : KrylovSpaceFin D) :
    ‖complexityGradFin A‖ = 2 * QuantumInformation.stdDev (complexityOpFin D) A := by
  rw [complexityGradFin_eq_two_smul_deviationOp, QuantumInformation.stdDev_apply, norm_smul]
  norm_num

/-- The velocity of Krylov evolution has constant norm equal to $b_1$ (`KCbound.tex:491`):
$\|\partial_t \mathcal{O}(t)\| = b_1$. -/
theorem norm_deriv_krylovStateFin (D : ℕ) (b : ℕ → ℝ)
    (hb : IsLanczosSeq (D : ℕ∞) b) (hD : 0 < D) (t : ℝ) :
    ‖deriv (krylovStateFin D b hD) t‖ = b 1 := by
  rw [(hasDerivAt_krylovStateFin D b hD t).deriv, norm_smul, Complex.norm_I, one_mul,
    norm_liouvillianFin_krylovStateFin D b hb hD t]

/-- The velocity $\partial_t \mathcal{O}(t)$ lies in the tangent space
$T_{\mathcal{O}(t)} S$. -/
theorem deriv_krylovStateFin_mem_tangentSpaceFin (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    deriv (krylovStateFin D b hD) t ∈ tangentSpaceFin D (krylovStateFin D b hD t) := by
  have hderiv : HasDerivAt (krylovStateFin D b hD) (deriv (krylovStateFin D b hD) t) t := by
    rw [(hasDerivAt_krylovStateFin D b hD t).deriv]
    exact hasDerivAt_krylovStateFin D b hD t
  exact velocity_mem_tangentSpaceFin_of_mem_unitSphereFin
    (krylovStateFin_mem_unitSphereFin D b hD) hderiv

/-- Geometric rate identity (`KCbound.tex:487`):
$\partial_t K(t) = g(\nabla K(\mathcal{O}(t)), \partial_t \mathcal{O}(t))$. -/
theorem deriv_krylovComplexityFin_eq_realMetricFin (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    deriv (krylovComplexityFin D b hD) t =
      realMetricFin (complexityGradFin (krylovStateFin D b hD t))
        (deriv (krylovStateFin D b hD) t) := by
  have hfun : krylovComplexityFin D b hD =
      fun s ↦ complexityFunctionalFin (krylovStateFin D b hD s) :=
    funext fun s ↦ (complexityFunctionalFin_krylovStateFin D b hD s).symm
  have hderiv_state : HasDerivAt (krylovStateFin D b hD) (deriv (krylovStateFin D b hD) t) t := by
    rw [(hasDerivAt_krylovStateFin D b hD t).deriv]
    exact hasDerivAt_krylovStateFin D b hD t
  have hderiv_K := hasDerivAt_complexityFunctionalFin hderiv_state
  rw [hfun, hderiv_K.deriv,
    realMetricFin_complexityGradFin_eq (deriv_krylovStateFin_mem_tangentSpaceFin D b hD t)]

/-- Geometric Cauchy–Schwarz bound (`KCbound.tex:489`):
$|\partial_t K(t)| \le \|\nabla K(\mathcal{O}(t))\|\,\|\partial_t \mathcal{O}(t)\|$. -/
theorem abs_deriv_krylovComplexityFin_le_norm_grad_mul (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    |deriv (krylovComplexityFin D b hD) t| ≤
      ‖complexityGradFin (krylovStateFin D b hD t)‖ * ‖deriv (krylovStateFin D b hD) t‖ := by
  rw [deriv_krylovComplexityFin_eq_realMetricFin]
  exact abs_realMetricFin_le_norm_mul_norm _ _

/-- Identification of the geometric right-hand side with the dispersion bound (`KCbound.tex:491`):
$\|\nabla K(\mathcal{O}(t))\|\,\|\partial_t \mathcal{O}(t)\| = 2 b_1 \Delta_t \mathcal{K}$. -/
theorem norm_grad_mul_norm_deriv_eq_dispersion_rhs (D : ℕ) (b : ℕ → ℝ)
    (hb : IsLanczosSeq (D : ℕ∞) b) (hD : 0 < D) (t : ℝ) :
    ‖complexityGradFin (krylovStateFin D b hD t)‖ * ‖deriv (krylovStateFin D b hD) t‖ =
      2 * b 1 * QuantumInformation.stdDev (complexityOpFin D) (krylovStateFin D b hD t) := by
  rw [norm_complexityGradFin, norm_deriv_krylovStateFin D b hb hD t]
  ring

/-- Geometric saturation criterion (`KCbound.tex:491`): the geometric Cauchy–Schwarz bound
is saturated at time $t$ if and only if $\nabla K(\mathcal{O}(t))$ and $\partial_t \mathcal{O}(t)$
are $\mathbb{R}$-collinear ($\nabla K(\mathcal{O}(t)) = 0$ or
$\partial_t \mathcal{O}(t) = c \cdot \nabla K(\mathcal{O}(t))$ for some $c \in \mathbb{R}$). -/
theorem abs_deriv_krylovComplexityFin_eq_norm_grad_mul_iff (D : ℕ) (b : ℕ → ℝ)
    (hD : 0 < D) (t : ℝ) :
    |deriv (krylovComplexityFin D b hD) t| =
        ‖complexityGradFin (krylovStateFin D b hD t)‖ * ‖deriv (krylovStateFin D b hD) t‖ ↔
      complexityGradFin (krylovStateFin D b hD t) = 0 ∨
        ∃ c : ℝ, deriv (krylovStateFin D b hD) t =
          c • complexityGradFin (krylovStateFin D b hD t) := by
  rw [deriv_krylovComplexityFin_eq_realMetricFin]
  exact abs_realMetricFin_eq_norm_mul_norm_iff _ _

/-- Symmetric dispersion-bound saturation criterion (`KCbound.tex:491`):
$|\partial_t K(t)| = 2 b_1 \Delta_t \mathcal{K}$ if and only if $\partial_t \mathcal{O}(t)$ and
$\nabla K(\mathcal{O}(t))$ are $\mathbb{R}$-collinear (either $\partial_t \mathcal{O}(t) = 0$ or
$\nabla K(\mathcal{O}(t)) = c \cdot \partial_t \mathcal{O}(t)$ for some $c \in \mathbb{R}$). -/
theorem dispersion_bound_saturated_iff_collinear (D : ℕ) (b : ℕ → ℝ)
    (hb : IsLanczosSeq (D : ℕ∞) b) (hD : 0 < D) (t : ℝ) :
    |deriv (krylovComplexityFin D b hD) t| =
        2 * b 1 * QuantumInformation.stdDev (complexityOpFin D) (krylovStateFin D b hD t) ↔
      deriv (krylovStateFin D b hD) t = 0 ∨
        ∃ c : ℝ, complexityGradFin (krylovStateFin D b hD t) =
          c • deriv (krylovStateFin D b hD) t := by
  rw [← norm_grad_mul_norm_deriv_eq_dispersion_rhs D b hb hD t,
    deriv_krylovComplexityFin_eq_realMetricFin, realMetricFin_symm, mul_comm]
  exact abs_realMetricFin_eq_norm_mul_norm_iff _ _

/-- At $t = 0$, the gradient of Krylov complexity vanishes:
$\nabla K(\mathcal{O}(0)) = 0$ (`KCbound.tex:491`). -/
theorem complexityGradFin_at_zero_eq_zero (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) :
    complexityGradFin (krylovStateFin D b hD 0) = 0 := by
  rw [complexityGradFin_apply, complexityFunctionalFin_krylovStateFin, krylovComplexityFin_zero,
    krylovStateFin_zero, complexityOpFin_ketFin]
  simp

/-- At $t = 0$, the dispersion bound is always initially saturated (`KCbound.tex:491`):
$|\partial_t K(0)| = 2 b_1 \Delta_0 \mathcal{K} = 0$. -/
theorem dispersion_bound_saturated_at_zero (D : ℕ) (b : ℕ → ℝ)
    (hb : IsLanczosSeq (D : ℕ∞) b) (hD : 0 < D) :
    |deriv (krylovComplexityFin D b hD) 0| =
      2 * b 1 * QuantumInformation.stdDev (complexityOpFin D) (krylovStateFin D b hD 0) := by
  rw [← norm_grad_mul_norm_deriv_eq_dispersion_rhs D b hb hD 0,
    abs_deriv_krylovComplexityFin_eq_norm_grad_mul_iff]
  exact Or.inl (complexityGradFin_at_zero_eq_zero D b hD)

/-! ### 4. Unitary Orbit and Tangency (`KCbound.tex:493–495`) -/

/-- The unitary orbit $\{U^\dagger O U \mid U \in \mathrm{U}(d)\}$ of an operator
$O \in \mathrm{Mat}_{d \times d}(\mathbb{C})$ (`KCbound.tex:493`). -/
def unitaryOrbit {d : Type*} [Fintype d] [DecidableEq d] (O : Matrix d d ℂ) :
    Set (Matrix d d ℂ) :=
  {A : Matrix d d ℂ | ∃ U : Matrix.unitaryGroup d ℂ, A = (U : Matrix d d ℂ)ᴴ * O * U}

lemma unitaryOrbit_def {d : Type*} [Fintype d] [DecidableEq d] (O : Matrix d d ℂ) :
    unitaryOrbit O =
      {A : Matrix d d ℂ | ∃ U : Matrix.unitaryGroup d ℂ, A = (U : Matrix d d ℂ)ᴴ * O * U} := by
  unfold unitaryOrbit
  rfl

@[simp]
lemma mem_unitaryOrbit_iff {d : Type*} [Fintype d] [DecidableEq d] {O A : Matrix d d ℂ} :
    A ∈ unitaryOrbit O ↔ ∃ U : Matrix.unitaryGroup d ℂ, A = (U : Matrix d d ℂ)ᴴ * O * U := by
  rw [unitaryOrbit_def, Set.mem_ofPred_eq]

/-- Every matrix lies in its own unitary orbit (taking $U = I$). -/
theorem self_mem_unitaryOrbit {d : Type*} [Fintype d] [DecidableEq d] (O : Matrix d d ℂ) :
    O ∈ unitaryOrbit O :=
  ⟨1, by simp⟩

/-- Unitary conjugation preserves the trace: every $A \in \mathrm{unitaryOrbit}(O)$ has
$\mathrm{Tr}(A) = \mathrm{Tr}(O)$. -/
theorem trace_eq_of_mem_unitaryOrbit {d : Type*} [Fintype d] [DecidableEq d]
    {O A : Matrix d d ℂ} (hA : A ∈ unitaryOrbit O) :
    A.trace = O.trace := by
  rcases mem_unitaryOrbit_iff.mp hA with ⟨U, rfl⟩
  rw [Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff.mp U.2, Matrix.one_mul]

/-- Unitary conjugation preserves the Hilbert–Schmidt trace inner product:
$\mathrm{Tr}(A^\dagger A) = \mathrm{Tr}(O^\dagger O)$ for $A \in \mathrm{unitaryOrbit}(O)$. -/
theorem traceInner_self_of_mem_unitaryOrbit {d : Type*} [Fintype d] [DecidableEq d]
    {O A : Matrix d d ℂ} (hA : A ∈ unitaryOrbit O) :
    traceInner A A = traceInner O O := by
  rcases mem_unitaryOrbit_iff.mp hA with ⟨U, rfl⟩
  have hU1 : (U : Matrix d d ℂ) * (U : Matrix d d ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  simp only [traceInner_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc ((U : Matrix d d ℂ)ᴴ * (Oᴴ * (U : Matrix d d ℂ)) *
        ((U : Matrix d d ℂ)ᴴ * O * U)).trace
      = ((U : Matrix d d ℂ)ᴴ * Oᴴ * ((U : Matrix d d ℂ) * (U : Matrix d d ℂ)ᴴ) * O * U).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((U : Matrix d d ℂ)ᴴ * Oᴴ * O * U).trace := by rw [hU1, Matrix.mul_one]
    _ = ((U : Matrix d d ℂ) * ((U : Matrix d d ℂ)ᴴ * (Oᴴ * O))).trace := by
        rw [Matrix.trace_mul_cycle, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = (Oᴴ * O).trace := by rw [← Matrix.mul_assoc, hU1, Matrix.one_mul]

/-- Smooth one-parameter curve $t \mapsto e^{-i t H} O e^{i t H} = (e^{i t H})^\dagger O e^{i t H}$
in the unitary orbit of $O$ generated by a Hermitian matrix $H$. -/
def unitaryOrbitCurve {d : Type*} [Fintype d] [DecidableEq d]
    (H O : Matrix d d ℂ) (t : ℝ) : Matrix d d ℂ :=
  (NormedSpace.exp (t • (Complex.I • H)))ᴴ * O * NormedSpace.exp (t • (Complex.I • H))

lemma unitaryOrbitCurve_def {d : Type*} [Fintype d] [DecidableEq d]
    (H O : Matrix d d ℂ) (t : ℝ) :
    unitaryOrbitCurve H O t =
      (NormedSpace.exp (t • (Complex.I • H)))ᴴ * O * NormedSpace.exp (t • (Complex.I • H)) := by
  unfold unitaryOrbitCurve
  rfl

@[simp]
lemma unitaryOrbitCurve_zero {d : Type*} [Fintype d] [DecidableEq d]
    (H O : Matrix d d ℂ) :
    unitaryOrbitCurve H O 0 = O := by
  simp [unitaryOrbitCurve_def]

/-- For Hermitian $H$, the curve `unitaryOrbitCurve H O t` stays inside `unitaryOrbit O` for all
$t \in \mathbb{R}$. -/
theorem unitaryOrbitCurve_mem_unitaryOrbit {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (O : Matrix d d ℂ) (t : ℝ) :
    unitaryOrbitCurve H O t ∈ unitaryOrbit O := by
  have hu : t • (Complex.I • H) ∈ LieAlgebra.Unitary.u d := by
    rw [LieAlgebra.Unitary.mem_u, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      star_trivial, RCLike.star_def, Complex.conj_I, hH.eq, neg_smul, smul_neg]
  exact ⟨⟨NormedSpace.exp (t • (Complex.I • H)), Matrix.exp_mem_unitaryGroup_of_mem_u hu⟩, rfl⟩

/-- For Hermitian $H$, the Heisenberg evolution curve `unitaryOrbitCurve H O` rewrites as
$e^{t(-iH)} O e^{-t(-iH)}$. -/
lemma unitaryOrbitCurve_eq_exp_conj {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (O : Matrix d d ℂ) (t : ℝ) :
    unitaryOrbitCurve H O t =
      NormedSpace.exp (t • ((-Complex.I) • H)) * O *
        NormedSpace.exp ((-t) • ((-Complex.I) • H)) := by
  rw [unitaryOrbitCurve_def, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, star_trivial, RCLike.star_def, Complex.conj_I, hH.eq]
  simp only [neg_smul, smul_neg, neg_neg]

/-- Derivative of `unitaryOrbitCurve H O` at $t = 0$: for Hermitian $H$,
$\left.\frac{d}{dt}\right|_{t=0} (e^{i t H})^\dagger O e^{i t H} = -i [H, O]$. -/
theorem deriv_unitaryOrbitCurve_zero {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (O : Matrix d d ℂ) :
    deriv (unitaryOrbitCurve H O) 0 = (-Complex.I) • liouvillianMap H O := by
  have hfun : unitaryOrbitCurve H O =
      fun s : ℝ ↦ NormedSpace.exp (s • ((-Complex.I) • H)) * O *
        NormedSpace.exp ((-s) • ((-Complex.I) • H)) :=
    funext (unitaryOrbitCurve_eq_exp_conj hH O)
  rw [hfun]
  have hd := Matrix.deriv_exp_conj_zero ((-Complex.I) • H) O
  rw [hd, liouvillianMap_apply]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub]

/-- Derivative of `unitaryOrbitCurve (-H) O` at $t = 0$: for Hermitian $H$,
$\left.\frac{d}{dt}\right|_{t=0} (e^{-i t H})^\dagger O e^{-i t H} = i [H, O] = i\mathcal{L}(O)$,
matching the Heisenberg evolution velocity $\partial_t \mathcal{O}(t) = i [H, \mathcal{O}(t)]$. -/
theorem deriv_unitaryOrbitCurve_neg_zero {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (O : Matrix d d ℂ) :
    deriv (unitaryOrbitCurve (-H) O) 0 = Complex.I • liouvillianMap H O := by
  have hHneg : (-H).IsHermitian := hH.neg
  rw [deriv_unitaryOrbitCurve_zero hHneg O, liouvillianMap_apply, liouvillianMap_apply]
  simp only [Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add, neg_smul, smul_sub, smul_add,
    smul_neg, neg_neg]
  abel

/-- Heisenberg equation of motion $\partial_t \mathcal{O}(t) = i[H, \mathcal{O}(t)] =
i\mathcal{L}(\mathcal{O}(t))$ along $\mathcal{O}(t) = e^{itH} O e^{-itH} =
(e^{-itH})^\dagger O e^{-itH}$ at all $t \in \mathbb{R}$ (`KCbound.tex:302`). -/
theorem hasDerivAt_unitaryOrbitCurve_neg {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (O : Matrix d d ℂ) (t : ℝ) :
    HasDerivAt (unitaryOrbitCurve (-H) O)
      (Complex.I • liouvillianMap H (unitaryOrbitCurve (-H) O t)) t := by
  have hfun : unitaryOrbitCurve (-H) O =
      fun s : ℝ ↦ NormedSpace.exp (s • (Complex.I • H)) * O *
        NormedSpace.exp ((-s) • (Complex.I • H)) := by
    ext s
    rw [unitaryOrbitCurve_eq_exp_conj hH.neg O s, smul_neg, neg_smul, neg_neg]
  rw [hfun]
  have hd := Matrix.hasDerivAt_exp_smul_mul (Complex.I • H) O t
  have hc1 : H * NormedSpace.exp (t • (Complex.I • H)) =
      NormedSpace.exp (t • (Complex.I • H)) * H :=
    (((Commute.refl H).smul_right Complex.I).smul_right t).exp_right.eq
  have hc2 : NormedSpace.exp ((-t) • (Complex.I • H)) * H =
      H * NormedSpace.exp ((-t) • (Complex.I • H)) :=
    (((Commute.refl H).smul_right Complex.I).smul_right (-t)).exp_right.eq.symm
  have hder : NormedSpace.exp (t • (Complex.I • H)) * ((Complex.I • H) * O - O * (Complex.I • H)) *
      NormedSpace.exp ((-t) • (Complex.I • H)) =
      Complex.I • liouvillianMap H
        (NormedSpace.exp (t • (Complex.I • H)) * O * NormedSpace.exp ((-t) • (Complex.I • H))) := by
    rw [liouvillianMap_apply]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc H (NormedSpace.exp (t • (Complex.I • H))), hc1, Matrix.mul_assoc, hc2]
  rw [← hder]
  exact hd

section
open scoped Matrix.Norms.L2Operator

private lemma eq_exp_liouvillian_of_hasDerivAt {d : Type*} [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) (γ : ℝ → Matrix d d ℂ)
    (hγ : ∀ s : ℝ, HasDerivAt γ (Complex.I • liouvillianMap H (γ s)) s) (t : ℝ) :
    γ t =
      NormedSpace.exp (t • (Complex.I • (liouvillianMap H).toContinuousLinearMap)) (γ 0) := by
  let Lc : Matrix d d ℂ →L[ℂ] Matrix d d ℂ := (liouvillianMap H).toContinuousLinearMap
  let A : Matrix d d ℂ →L[ℂ] Matrix d d ℂ := Complex.I • Lc
  let evalB : (Matrix d d ℂ →L[ℂ] Matrix d d ℂ) →ₗ[ℝ]
      Matrix d d ℂ →L[ℝ] Matrix d d ℂ :=
    { toFun := ContinuousLinearMap.restrictScalars ℝ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let g : ℝ → Matrix d d ℂ := fun s ↦ NormedSpace.exp ((t - s) • A) (γ s)
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hsub : HasDerivAt (fun u : ℝ ↦ t - u) (-1) s := by
      simpa using (hasDerivAt_const s t).fun_sub (hasDerivAt_id s)
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • A))
        (-(NormedSpace.exp ((t - s) • A) * A)) s := by
      have hcomp := (hasDerivAt_exp_smul_const A (t - s)).scomp s hsub
      simpa [Function.comp_def] using hcomp
    have hγ' : HasDerivAt γ (A (γ s)) s := by
      simpa [A, Lc] using hγ s
    refine (evalB.toContinuousLinearMap.hasDerivAt_of_bilinear
      (fun _ ↦ hexp) (fun _ ↦ hγ')).congr_deriv ?_
    exact add_neg_cancel _
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0
  simpa [g, sub_self, NormedSpace.exp_zero] using hconst

/-- Equivalence of unitary Heisenberg conjugation and the exponential of the Liouvillian
superoperator (`KCbound.tex:302–303`): for Hermitian $H$,
$\mathcal{O}(t) = e^{itH} O e^{-itH} = e^{it\mathcal{L}} O$. -/
theorem unitaryOrbitCurve_neg_eq_exp_liouvillian {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (O : Matrix d d ℂ) (t : ℝ) :
    unitaryOrbitCurve (-H) O t =
      NormedSpace.exp (t • (Complex.I • (liouvillianMap H).toContinuousLinearMap)) O := by
  simpa only [unitaryOrbitCurve_zero] using
    eq_exp_liouvillian_of_hasDerivAt H (unitaryOrbitCurve (-H) O)
      (hasDerivAt_unitaryOrbitCurve_neg hH O) t

end

/-- The tangent space to the unitary orbit of $O$ at $O$ (`KCbound.tex:493–495`):
$T_O(\mathrm{U}(d) \cdot O) = \{i [X, O] \mid X \in \mathrm{Mat}_{d \times d}(\mathbb{C}),\,
X^\dagger = X\}$, equivalently $\{[Z, O] \mid Z \in \mathfrak{u}(d)\}$, bundled as a real
submodule of `Matrix d d ℂ`. -/
def unitaryOrbitTangentSpace {d : Type*} [Fintype d] [DecidableEq d] (O : Matrix d d ℂ) :
    Submodule ℝ (Matrix d d ℂ) where
  carrier := {V : Matrix d d ℂ |
    ∃ X : Matrix d d ℂ, X.IsHermitian ∧ V = Complex.I • liouvillianMap X O}
  add_mem' := by
    rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
    refine ⟨X + Y, hX.add hY, ?_⟩
    simp only [liouvillianMap_apply, Matrix.add_mul, Matrix.mul_add, smul_sub, smul_add]
    abel
  zero_mem' := ⟨0, Matrix.isHermitian_zero, by simp⟩
  smul_mem' := by
    rintro c _ ⟨X, hX, rfl⟩
    refine ⟨c • X, by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hX.eq], ?_⟩
    simp only [liouvillianMap_apply, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    simp_rw [smul_comm c Complex.I]

lemma unitaryOrbitTangentSpace_def {d : Type*} [Fintype d] [DecidableEq d] (O : Matrix d d ℂ) :
    (unitaryOrbitTangentSpace O : Set (Matrix d d ℂ)) = {V : Matrix d d ℂ |
      ∃ X : Matrix d d ℂ, X.IsHermitian ∧ V = Complex.I • liouvillianMap X O} := by
  unfold unitaryOrbitTangentSpace
  rfl

@[simp]
lemma mem_unitaryOrbitTangentSpace_iff {d : Type*} [Fintype d] [DecidableEq d]
    {O V : Matrix d d ℂ} :
    V ∈ unitaryOrbitTangentSpace O ↔
      ∃ X : Matrix d d ℂ, X.IsHermitian ∧ V = Complex.I • liouvillianMap X O := by
  change V ∈ (unitaryOrbitTangentSpace O : Set (Matrix d d ℂ)) ↔ _
  rw [unitaryOrbitTangentSpace_def, Set.mem_ofPred_eq]

/-- Equivalent skew-Hermitian characterization of `unitaryOrbitTangentSpace O`:
$V \in T_O(\mathrm{U}(d)\cdot O) \iff \exists Z \in \mathfrak{u}(d),\; V = [Z, O]$. -/
theorem mem_unitaryOrbitTangentSpace_iff_skewHermitian {d : Type*} [Fintype d] [DecidableEq d]
    {O V : Matrix d d ℂ} :
    V ∈ unitaryOrbitTangentSpace O ↔
      ∃ Z : Matrix d d ℂ, Z ∈ LieAlgebra.Unitary.u d ∧ V = liouvillianMap Z O := by
  rw [mem_unitaryOrbitTangentSpace_iff]
  constructor
  · rintro ⟨X, hX, rfl⟩
    refine ⟨Complex.I • X, ?_, ?_⟩
    · rw [LieAlgebra.Unitary.mem_u, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_I,
        hX.eq, neg_smul]
    · simp only [liouvillianMap_apply, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  · rintro ⟨Z, hZ, rfl⟩
    refine ⟨(-Complex.I) • Z, ?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_neg, RCLike.star_def,
        Complex.conj_I, neg_neg, LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_u hZ,
        smul_neg, neg_smul]
    · simp only [liouvillianMap_apply, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul,
        mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-- Every element of `unitaryOrbitTangentSpace O` is traceless (`Tr(V) = 0`), reflecting
constancy of the trace along the unitary orbit. -/
theorem trace_eq_zero_of_mem_unitaryOrbitTangentSpace {d : Type*} [Fintype d] [DecidableEq d]
    {O V : Matrix d d ℂ} (hV : V ∈ unitaryOrbitTangentSpace O) :
    V.trace = 0 := by
  rcases mem_unitaryOrbitTangentSpace_iff.mp hV with ⟨X, _, rfl⟩
  rw [Matrix.trace_smul, liouvillianMap_apply, Matrix.trace_sub, Matrix.trace_mul_comm,
    sub_self, smul_zero]

/-- Every element of `unitaryOrbitTangentSpace O` is Hilbert–Schmidt orthogonal to $O$ when $O$ is
Hermitian (so `unitaryOrbitTangentSpace O` lies inside the real unit-sphere tangent space at
$O$). -/
theorem re_traceInner_eq_zero_of_mem_unitaryOrbitTangentSpace {d : Type*}
    [Fintype d] [DecidableEq d] {O V : Matrix d d ℂ} (hO : O.IsHermitian)
    (hV : V ∈ unitaryOrbitTangentSpace O) :
    (traceInner O V).re = 0 := by
  rcases mem_unitaryOrbitTangentSpace_iff.mp hV with ⟨X, _, rfl⟩
  rw [traceInner_apply, Matrix.mul_smul, Matrix.trace_smul, ← traceInner_apply,
    traceInner_liouvillianMap_self X hO, smul_zero, Complex.zero_re]

/-- At $t = 0$, the zero vector $0$ is trivially tangent to the unitary orbit of any initial
operator $O_0$ (`KCbound.tex:494`). -/
theorem zero_mem_unitaryOrbitTangentSpace {d : Type*} [Fintype d] [DecidableEq d]
    (O₀ : Matrix d d ℂ) :
    (0 : Matrix d d ℂ) ∈ unitaryOrbitTangentSpace O₀ :=
  (unitaryOrbitTangentSpace O₀).zero_mem

/-- Tangency of any real multiple of the Heisenberg velocity $i[H, O(t)]$ (`KCbound.tex:494`):
whenever $\nabla K$ represented as a matrix equals $c \cdot i[H, O]$ (as holds at all times
when the dispersion bound is saturated under closure of the complexity algebra), it belongs to
`unitaryOrbitTangentSpace O`, generated by the Hermitian operator $c \cdot H$. -/
theorem smul_I_liouvillianMap_mem_unitaryOrbitTangentSpace {d : Type*}
    [Fintype d] [DecidableEq d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (O : Matrix d d ℂ) (c : ℝ) :
    c • (Complex.I • liouvillianMap H O) ∈ unitaryOrbitTangentSpace O :=
  (unitaryOrbitTangentSpace O).smul_mem c ⟨H, hH, rfl⟩

/-- Properness of the unitary orbit inside the Hilbert–Schmidt unit sphere (`KCbound.tex:493`):
for $d = 2$, the normalized Pauli-$Z$ matrix $O = \frac{1}{\sqrt{2}} \sigma_3$ has
$\mathrm{Tr}(O^\dagger O) = 1$, and $A = \frac{1}{\sqrt{2}} I_2$ also lies on the Hilbert–Schmidt
unit sphere ($\mathrm{Tr}(A^\dagger A) = 1$) yet $A \notin \mathrm{unitaryOrbit}(O)$ because
$\mathrm{Tr}(A) = \sqrt{2} \ne 0 = \mathrm{Tr}(O)$. -/
theorem exists_mem_unitSphere_not_mem_unitaryOrbit_fin_two :
    ∃ (O A : Matrix (Fin 2) (Fin 2) ℂ),
      O.IsHermitian ∧ traceInner O O = 1 ∧ traceInner A A = 1 ∧ A ∉ unitaryOrbit O := by
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let O : Matrix (Fin 2) (Fin 2) ℂ := s • Matrix.diagonal ![1, -1]
  let A : Matrix (Fin 2) (Fin 2) ℂ := s • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← sq, inv_pow, h2]; norm_num
  have hconj : starRingEnd ℂ s = s := Complex.conj_ofReal _
  have hss : s * s = (1 / 2 : ℂ) := by
    have : s * s = (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      simp only [s]; push_cast; rfl
    rw [this, hs2]; norm_num
  have hO_herm : O.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [O, hconj]
  have hO_norm : traceInner O O = 1 := by
    simp only [traceInner_apply, O, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      smul_eq_mul, Fin.isValue, RCLike.star_def, map_mul, hconj]
    norm_num
    linear_combination 2 * hss
  have hA_norm : traceInner A A = 1 := by
    simp only [traceInner_apply, A, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.isValue, RCLike.star_def, map_mul, hconj]
    norm_num
    linear_combination 2 * hss
  refine ⟨O, A, hO_herm, hO_norm, hA_norm, fun hmem ↦ ?_⟩
  have htr := trace_eq_of_mem_unitaryOrbit hmem
  have htrO : O.trace = 0 := by
    simp [O, Matrix.trace, Fin.sum_univ_two]
  have htrA : A.trace = 2 * s := by
    simp [A, Matrix.trace]
  rw [htrA, htrO] at htr
  have hs0 : s = 0 := by
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp htr).resolve_left h2ne
  have : ((Real.sqrt 2)⁻¹ : ℝ) = 0 := Complex.ofReal_eq_zero.mp hs0
  exact inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' this

/-- Strict inclusion of the unitary orbit tangent space inside the Hilbert–Schmidt unit-sphere
tangent space (`KCbound.tex:493`): for $d = 2$ and $O = \frac{1}{\sqrt{2}} \sigma_3$, the matrix
$V = I_2$ is orthogonal to $O$ ($\mathrm{Re}\,\mathrm{Tr}(O^\dagger V) = 0$) yet
$V \notin \mathrm{unitaryOrbitTangentSpace}(O)$ because $\mathrm{Tr}(V) = 2 \ne 0$. -/
theorem exists_hs_tangent_not_mem_unitaryOrbitTangentSpace_fin_two :
    ∃ (O V : Matrix (Fin 2) (Fin 2) ℂ),
      O.IsHermitian ∧ traceInner O O = 1 ∧ (traceInner O V).re = 0 ∧
        V ∉ unitaryOrbitTangentSpace O := by
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let O : Matrix (Fin 2) (Fin 2) ℂ := s • Matrix.diagonal ![1, -1]
  let V : Matrix (Fin 2) (Fin 2) ℂ := 1
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← sq, inv_pow, h2]; norm_num
  have hconj : starRingEnd ℂ s = s := Complex.conj_ofReal _
  have hss : s * s = (1 / 2 : ℂ) := by
    have : s * s = (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      simp only [s]; push_cast; rfl
    rw [this, hs2]; norm_num
  have hO_herm : O.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [O, hconj]
  have hO_norm : traceInner O O = 1 := by
    simp only [traceInner_apply, O, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      smul_eq_mul, Fin.isValue, RCLike.star_def, map_mul, hconj]
    norm_num
    linear_combination 2 * hss
  have horth : (traceInner O V).re = 0 := by
    have hOV : traceInner O V = 0 := by
      simp [traceInner_apply, O, V, Matrix.trace, Fin.sum_univ_two]
    rw [hOV, Complex.zero_re]
  refine ⟨O, V, hO_herm, hO_norm, horth, fun hmem ↦ ?_⟩
  have htr := trace_eq_zero_of_mem_unitaryOrbitTangentSpace hmem
  have htrV : V.trace = 2 := by
    simp [V, Matrix.trace]
  rw [htrV] at htr
  norm_num at htr

/-! ### 5. Krylov-to-Matrix Bridge (`KCbound.tex:302–303, 494`) -/

section
open scoped Matrix.Norms.L2Operator

/-- Under a $\mathbb{C}$-linear map $\Phi : \mathrm{KrylovSpaceFin}\ D \to \mathrm{Mat}_{d \times
d}(\mathbb{C})$ intertwining $\mathcal{L}_{\mathrm{fin}}$ with the Hamiltonian Liouvillian
$\mathcal{L}_H = [H, \cdot]$, Krylov unitary evolution maps to the Liouvillian exponential:
$\Phi(e^{it\mathcal{L}_{\mathrm{fin}}}\psi) = e^{it\mathcal{L}_H}\Phi(\psi)$
(`KCbound.tex:302–303, 494`). -/
theorem map_evolveFin_eq_exp_liouvillian {d : Type*} [Fintype d] [DecidableEq d] {D : ℕ}
    {b : ℕ → ℝ} {H : Matrix d d ℂ} (Φ : KrylovSpaceFin D →ₗ[ℂ] Matrix d d ℂ)
    (hΦL : Φ ∘ₗ liouvillianFin D b = liouvillianMap H ∘ₗ Φ)
    (ψ : KrylovSpaceFin D) (t : ℝ) :
    Φ (evolveFin D b t ψ) =
      NormedSpace.exp (t • (Complex.I • (liouvillianMap H).toContinuousLinearMap)) (Φ ψ) := by
  let Φc : KrylovSpaceFin D →L[ℝ] Matrix d d ℂ := (Φ.restrictScalars ℝ).toContinuousLinearMap
  have hγ : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ Φ (evolveFin D b u ψ))
      (Complex.I • liouvillianMap H (Φ (evolveFin D b s ψ))) s := fun s ↦ by
    have hd := Φc.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_evolveFin D b ψ s)
    refine hd.congr_deriv ?_
    have hcomm := congrArg (fun f : KrylovSpaceFin D →ₗ[ℂ] Matrix d d ℂ ↦
      f (evolveFin D b s ψ)) hΦL
    simp only [LinearMap.comp_apply] at hcomm
    change Φ (Complex.I • liouvillianFin D b (evolveFin D b s ψ)) = _
    rw [Φ.map_smul, hcomm]
  simpa only [evolveFin_zero, one_apply_eq_self] using
    eq_exp_liouvillian_of_hasDerivAt H (fun s ↦ Φ (evolveFin D b s ψ)) hγ t

/-- Under the Krylov-to-matrix intertwining map $\Phi$ with $\Phi(|\mathcal{O}_0\rangle) = O_0$
and Hermitian $H$, the evolved Krylov state maps to the Heisenberg trajectory
$\mathcal{O}(t) = e^{itH} O_0 e^{-itH}$ (`KCbound.tex:302–303, 494`). -/
theorem map_krylovStateFin_eq_unitaryOrbitCurve {d : Type*} [Fintype d] [DecidableEq d] {D : ℕ}
    {b : ℕ → ℝ} (hD : 0 < D) {H O₀ : Matrix d d ℂ} (hH : H.IsHermitian)
    (Φ : KrylovSpaceFin D →ₗ[ℂ] Matrix d d ℂ)
    (hΦ0 : Φ (ketFin D ⟨0, hD⟩) = O₀)
    (hΦL : Φ ∘ₗ liouvillianFin D b = liouvillianMap H ∘ₗ Φ) (t : ℝ) :
    Φ (krylovStateFin D b hD t) = unitaryOrbitCurve (-H) O₀ t := by
  rw [krylovStateFin_def, map_evolveFin_eq_exp_liouvillian Φ hΦL, hΦ0,
    ← unitaryOrbitCurve_neg_eq_exp_liouvillian hH O₀ t]

end

/-- Under the Krylov-to-matrix intertwining map $\Phi$, $\Phi(|\mathcal{O}(t)\rangle)$ remains
inside the unitary orbit of $O_0 = \Phi(|\mathcal{O}_0\rangle)$ (`KCbound.tex:493–494`). -/
theorem map_krylovStateFin_mem_unitaryOrbit {d : Type*} [Fintype d] [DecidableEq d] {D : ℕ}
    {b : ℕ → ℝ} (hD : 0 < D) {H O₀ : Matrix d d ℂ} (hH : H.IsHermitian)
    (Φ : KrylovSpaceFin D →ₗ[ℂ] Matrix d d ℂ)
    (hΦ0 : Φ (ketFin D ⟨0, hD⟩) = O₀)
    (hΦL : Φ ∘ₗ liouvillianFin D b = liouvillianMap H ∘ₗ Φ) (t : ℝ) :
    Φ (krylovStateFin D b hD t) ∈ unitaryOrbit O₀ := by
  rw [map_krylovStateFin_eq_unitaryOrbitCurve hD hH Φ hΦ0 hΦL t]
  exact unitaryOrbitCurve_mem_unitaryOrbit hH.neg O₀ t

/-- At $t = 0$, the image of $\nabla K(\mathcal{O}(0))$ under $\Phi$ lies in
`unitaryOrbitTangentSpace O₀` (`KCbound.tex:494`). -/
theorem map_complexityGradFin_at_zero_mem_unitaryOrbitTangentSpace {d : Type*}
    [Fintype d] [DecidableEq d] {D : ℕ} {b : ℕ → ℝ} (hD : 0 < D) (O₀ : Matrix d d ℂ)
    (Φ : KrylovSpaceFin D →ₗ[ℂ] Matrix d d ℂ) :
    Φ (complexityGradFin (krylovStateFin D b hD 0)) ∈ unitaryOrbitTangentSpace O₀ := by
  rw [complexityGradFin_at_zero_eq_zero, map_zero]
  exact zero_mem_unitaryOrbitTangentSpace O₀

/-- Under the Krylov-to-matrix intertwining map $\Phi$ (`KCbound.tex:494`), if
$\nabla K(\mathcal{O}(t)) = c \cdot \partial_t \mathcal{O}(t)$ for some $c \in \mathbb{R}$, then
$\Phi(\nabla K(\mathcal{O}(t)))$ belongs to `unitaryOrbitTangentSpace` at
$\mathcal{O}(t) = e^{itH} O_0 e^{-itH}$. -/
theorem map_complexityGradFin_mem_unitaryOrbitTangentSpace_of_collinear {d : Type*}
    [Fintype d] [DecidableEq d] {D : ℕ} {b : ℕ → ℝ} (hD : 0 < D) {H O₀ : Matrix d d ℂ}
    (hH : H.IsHermitian) (Φ : KrylovSpaceFin D →ₗ[ℂ] Matrix d d ℂ)
    (hΦ0 : Φ (ketFin D ⟨0, hD⟩) = O₀)
    (hΦL : Φ ∘ₗ liouvillianFin D b = liouvillianMap H ∘ₗ Φ) (t c : ℝ)
    (hcol : complexityGradFin (krylovStateFin D b hD t) = c • deriv (krylovStateFin D b hD) t) :
    Φ (complexityGradFin (krylovStateFin D b hD t)) ∈
      unitaryOrbitTangentSpace (unitaryOrbitCurve (-H) O₀ t) := by
  have hcomm := congrArg (fun f : KrylovSpaceFin D →ₗ[ℂ] Matrix d d ℂ ↦
    f (krylovStateFin D b hD t)) hΦL
  simp only [LinearMap.comp_apply] at hcomm
  rw [hcol, (hasDerivAt_krylovStateFin D b hD t).deriv, Φ.map_smul_of_tower, Φ.map_smul, hcomm,
    map_krylovStateFin_eq_unitaryOrbitCurve hD hH Φ hΦ0 hΦL t]
  exact smul_I_liouvillianMap_mem_unitaryOrbitTangentSpace hH _ c

/-- Whenever a finite-dimensional Lanczos evolution saturates the dispersion bound at time $t$,
$\Phi(\nabla K(\mathcal{O}(t)))$ is tangent to the unitary orbit at
$\mathcal{O}(t) = e^{itH} O_0 e^{-itH}$ (`KCbound.tex:494`). -/
theorem map_complexityGradFin_mem_unitaryOrbitTangentSpace_of_saturated {d : Type*}
    [Fintype d] [DecidableEq d] {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b)
    (hD : 0 < D) {H O₀ : Matrix d d ℂ} (hH : H.IsHermitian)
    (Φ : KrylovSpaceFin D →ₗ[ℂ] Matrix d d ℂ)
    (hΦ0 : Φ (ketFin D ⟨0, hD⟩) = O₀)
    (hΦL : Φ ∘ₗ liouvillianFin D b = liouvillianMap H ∘ₗ Φ) (t : ℝ)
    (hsat : |deriv (krylovComplexityFin D b hD) t| =
      2 * b 1 * QuantumInformation.stdDev (complexityOpFin D) (krylovStateFin D b hD t)) :
    Φ (complexityGradFin (krylovStateFin D b hD t)) ∈
      unitaryOrbitTangentSpace (unitaryOrbitCurve (-H) O₀ t) := by
  rcases (dispersion_bound_saturated_iff_collinear D b hb hD t).mp hsat with hzero | ⟨c, hcol⟩
  · have hb1 : b 1 = 0 := by
      rw [← norm_deriv_krylovStateFin D b hb hD t, hzero, norm_zero]
    have hL0 : liouvillianFin D b (ketFin D ⟨0, hD⟩) = 0 := by
      rw [liouvillianFin_ketFin]
      simp only [Nat.lt_irrefl, ↓reduceDIte, add_zero]
      split_ifs with h1
      · simp [hb1]
      · rfl
    have hconst_deriv : ∀ s : ℝ, HasDerivAt (krylovStateFin D b hD) 0 s := fun s ↦ by
      have hLs : liouvillianFin D b (krylovStateFin D b hD s) = 0 := by
        rw [krylovStateFin_def, ← evolveFin_comm_liouvillianFin, hL0, map_zero]
      simpa only [hLs, smul_zero] using hasDerivAt_krylovStateFin D b hD s
    have hconst : krylovStateFin D b hD t = krylovStateFin D b hD 0 :=
      is_const_of_deriv_eq_zero (fun s ↦ (hconst_deriv s).differentiableAt)
        (fun s ↦ (hconst_deriv s).deriv) t 0
    rw [hconst, complexityGradFin_at_zero_eq_zero, map_zero]
    exact zero_mem_unitaryOrbitTangentSpace _
  · exact map_complexityGradFin_mem_unitaryOrbitTangentSpace_of_collinear hD hH Φ hΦ0 hΦL t c hcol

end

end Papers.arxiv_2202_05006
