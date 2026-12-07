module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr O. Smirnov, Aleksandra A.
   Caplieva, "The vector form of Kundu-Eckhaus equation and its simplest solutions",
   arXiv:2211.12895 (v2), https://arxiv.org/abs/2211.12895, DOI:
   https://doi.org/10.13108/2023-15-3-148. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12895.Equations
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Involution Reduction and Lax-Pair Zero-Curvature Compatibility

Formalizes the involution identities (`q = \sigma p^\ast`), reality and conjugation constraints on
the stationary Novikov constants, the linear-dependence counterexample for stationary constants,
zero-curvature Lax compatibility for `(U, W_k)`, and explicit compatibility potentials for
`arXiv:2211.12895v2` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.12895».f_one_conjTranspose` and
  `Papers.«arxiv-2211.12895».involution_recurrence_identities`: Hermitian and conjugate symmetry
  identities for `(H_k, G_k, F_k, \mathrm{Tr}\, F_k)` under `q = \sigma p^\ast` (`\sigma^2 = 1`).
* `Papers.«arxiv-2211.12895».stationaryEquation_conj_eq`,
  `Papers.«arxiv-2211.12895».isStationaryEquation_involution_iff`,
  `Papers.«arxiv-2211.12895».stationary_constants_of_involution_of_two_times`, and
  `Papers.«arxiv-2211.12895».stationary_constants_of_involution`: conjugate equivalence of the
  stationary Novikov equations and reality/conjugation constraints on `c_k` when `p_1, p_2` are
  linearly independent over `\mathbb{C}`.
* `Papers.«arxiv-2211.12895».stationary_constants_involution_counterexample`: genuine
  nowhere-vanishing smooth counterexample at `n = 1` when `p_1, p_2` are linearly dependent.
* `Papers.«arxiv-2211.12895».zeroCurvature`: the $3 \times 3$ zero-curvature commutator
  `i \partial_t W_k - i \partial_z U + U W_k - W_k U`.
* `Papers.«arxiv-2211.12895».lax_pair_compatibility_on_psi`,
  `Papers.«arxiv-2211.12895».zeroCurvature_eq_blockV0`, and
  `Papers.«arxiv-2211.12895».zeroCurvature_eq_zero_iff_isHierarchyEquation`: compatibility of the
  linear Lax system and equivalence of zero curvature with `IsHierarchyEquation`.
* `Papers.«arxiv-2211.12895».exists_potential_of_dz_eq_dt`: explicit construction of a $C^2$
  potential `\phi` satisfying `\partial_t \phi = r` and `\partial_z \phi = r_k`.

## Source correspondence

* `manres.tex` (`arXiv:2211.12895v2`):
  * Section 2 (lines 318–326): `f_one_conjTranspose`, `involution_recurrence_identities`,
    `stationaryEquation_conj_eq`, `isStationaryEquation_involution_iff`,
    `stationary_constants_of_involution_of_two_times`, `stationary_constants_of_involution`,
    `stationary_constants_involution_counterexample`.
  * Section 2 (`\label{lax.2}`–`\label{eq.rtz}`, lines 327–360): `zeroCurvature`,
    `lax_pair_compatibility_on_psi`, `zeroCurvature_eq_blockV0`,
    `zeroCurvature_eq_zero_iff_isHierarchyEquation`, `exists_potential_of_dz_eq_dt`.
-/

public section

namespace Papers.arxiv_2211_12895

open Complex Matrix
open scoped Matrix.Norms.Elementwise

/-! ### Private Fin, algebraic, and calculus helpers -/

private lemma fin2_cases_one {α : Fin 2 → Sort*} (H0 : α 0) (Hs : ∀ i : Fin 1, α i.succ) :
    @Fin.cases 1 α H0 Hs 1 = Hs 0 :=
  rfl

private lemma fin3_cases_one {α : Fin 3 → Sort*} (H0 : α 0) (Hs : ∀ i : Fin 2, α i.succ) :
    @Fin.cases 2 α H0 Hs 1 = Hs 0 :=
  rfl

private lemma fin3_cases_two {α : Fin 3 → Sort*} (H0 : α 0) (Hs : ∀ i : Fin 2, α i.succ) :
    @Fin.cases 2 α H0 Hs 2 = Hs 1 :=
  rfl

private noncomputable def traceCLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := fun r A ↦ Matrix.trace_smul r A }

private noncomputable def conjTransposeCLM :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r A ↦ by
        ext i j
        simp [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul, star_mul',
          Complex.conj_ofReal] }

private noncomputable def matrixQCLM :
    ((Fin 2 → ℂ) × (Fin 2 → ℂ)) →L[ℝ] Matrix (Fin 3) (Fin 3) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun pq ↦ matrixQ pq.1 pq.2
      map_add' := fun x y ↦ by
        ext ⟨i, hi⟩ ⟨j, hj⟩
        interval_cases i <;> interval_cases j <;>
          simp [matrixQ_apply, fin3_cases_one, fin3_cases_two] <;> ring
      map_smul' := fun r x ↦ by
        ext ⟨i, hi⟩ ⟨j, hj⟩
        interval_cases i <;> interval_cases j <;>
          simp [matrixQ_apply, fin3_cases_one, fin3_cases_two, Algebra.smul_def] }

private noncomputable def blockV0CLM :
    (ℂ × (Fin 2 → ℂ) × (Fin 2 → ℂ) × Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ]
      Matrix (Fin 3) (Fin 3) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ blockV0 x.1 x.2.1 x.2.2.1 x.2.2.2
      map_add' := fun x y ↦ by
        ext ⟨i, hi⟩ ⟨j, hj⟩
        interval_cases i <;> interval_cases j <;>
          simp [blockV0_apply, fin3_cases_one, fin3_cases_two]; ring
      map_smul' := fun r x ↦ by
        ext ⟨i, hi⟩ ⟨j, hj⟩
        interval_cases i <;> interval_cases j <;>
          simp [blockV0_apply, fin3_cases_one, fin3_cases_two, Complex.real_smul] }

private noncomputable def mulVec3CLM :
    Matrix (Fin 3) (Fin 3) ℂ →L[ℝ] (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ A *ᵥ v
          map_add' := fun u v ↦ Matrix.mulVec_add A u v
          map_smul' := fun r v ↦ Matrix.mulVec_smul A r v }
      map_add' := fun A B ↦ by ext v i; simp [Matrix.add_mulVec]
      map_smul' := fun r A ↦ by ext v i; simp [Matrix.smul_mulVec] }

private lemma hasDerivAt_conjTranspose {A : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {A' : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ} (hA : HasDerivAt A A' t) :
    HasDerivAt (fun τ ↦ (A τ)ᴴ) A'ᴴ t :=
  conjTransposeCLM.hasFDerivAt.comp_hasDerivAt t hA

private lemma deriv_trace_apply {A : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (hA : DifferentiableAt ℝ A t) :
    deriv (fun τ ↦ Matrix.trace (A τ)) t = Matrix.trace (deriv A t) :=
  (traceCLM.hasFDerivAt.comp_hasDerivAt t hA.hasDerivAt).deriv

private lemma deriv_matrixQ_apply {p q : ℝ → Fin 2 → ℂ} {t : ℝ}
    (hp : DifferentiableAt ℝ p t) (hq : DifferentiableAt ℝ q t) :
    deriv (fun τ ↦ matrixQ (p τ) (q τ)) t = matrixQ (deriv p t) (deriv q t) :=
  (matrixQCLM.hasFDerivAt.comp_hasDerivAt t (hp.hasDerivAt.prodMk hq.hasDerivAt)).deriv

private lemma differentiableAt_matrixQ_apply {p q : ℝ → Fin 2 → ℂ} {t : ℝ}
    (hp : DifferentiableAt ℝ p t) (hq : DifferentiableAt ℝ q t) :
    DifferentiableAt ℝ (fun τ ↦ matrixQ (p τ) (q τ)) t :=
  (matrixQCLM.hasFDerivAt.comp_hasDerivAt t (hp.hasDerivAt.prodMk hq.hasDerivAt)).differentiableAt

private lemma deriv_blockV0_apply {Ff : ℝ → ℂ} {H G : ℝ → Fin 2 → ℂ}
    {F : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (hFf : DifferentiableAt ℝ Ff t) (hH : DifferentiableAt ℝ H t)
    (hG : DifferentiableAt ℝ G t) (hF : DifferentiableAt ℝ F t) :
    deriv (fun τ ↦ blockV0 (Ff τ) (H τ) (G τ) (F τ)) t =
      blockV0 (deriv Ff t) (deriv H t) (deriv G t) (deriv F t) :=
  (blockV0CLM.hasFDerivAt.comp_hasDerivAt t
    (hFf.hasDerivAt.prodMk (hH.hasDerivAt.prodMk (hG.hasDerivAt.prodMk hF.hasDerivAt)))).deriv

private lemma differentiableAt_blockV0_apply {Ff : ℝ → ℂ} {H G : ℝ → Fin 2 → ℂ}
    {F : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (hFf : DifferentiableAt ℝ Ff t) (hH : DifferentiableAt ℝ H t)
    (hG : DifferentiableAt ℝ G t) (hF : DifferentiableAt ℝ F t) :
    DifferentiableAt ℝ (fun τ ↦ blockV0 (Ff τ) (H τ) (G τ) (F τ)) t :=
  (blockV0CLM.hasFDerivAt.comp_hasDerivAt t
    (hFf.hasDerivAt.prodMk
      (hH.hasDerivAt.prodMk (hG.hasDerivAt.prodMk hF.hasDerivAt)))).differentiableAt

private lemma contDiff_t_of_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} {n : ℕ∞} (hf : ContDiff ℝ n (Function.uncurry f)) (z : ℝ) :
    ContDiff ℝ n (fun t ↦ f t z) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_z_of_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} {n : ℕ∞} (hf : ContDiff ℝ n (Function.uncurry f)) (t : ℝ) :
    ContDiff ℝ n (fun z ↦ f t z) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private lemma dt_eq_fderiv_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} (hf : Differentiable ℝ (Function.uncurry f)) (t z : ℝ) :
    dt f t z = fderiv ℝ (Function.uncurry f) (t, z) (1, 0) := by
  rw [dt_def]
  exact ((hf (t, z)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))).deriv

private lemma dz_eq_fderiv_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} (hf : Differentiable ℝ (Function.uncurry f)) (t z : ℝ) :
    dz f t z = fderiv ℝ (Function.uncurry f) (t, z) (0, 1) := by
  rw [dz_def]
  exact ((hf (t, z)).hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z t).prodMk (hasDerivAt_id' z))).deriv

private lemma differentiable_dt_t_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → ℝ → E} (hf : ContDiff ℝ 2 (Function.uncurry f)) (z : ℝ) :
    Differentiable ℝ (fun t ↦ dt f t z) := by
  have h1 : ContDiff ℝ 1 (fun t ↦ deriv (fun τ ↦ f τ z) t) :=
    (contDiff_t_of_uncurry (n := 2) hf z).deriv'
  have h2 : (fun t ↦ dt f t z) = fun t ↦ deriv (fun τ ↦ f τ z) t :=
    funext fun t ↦ dt_def f t z
  rw [h2]
  exact h1.differentiable one_ne_zero

private lemma differentiable_dt_z_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → ℝ → E} (hf : ContDiff ℝ 2 (Function.uncurry f)) (t : ℝ) :
    Differentiable ℝ (fun z ↦ dt f t z) := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry f)) :=
    hf.fderiv_right (by norm_num)
  have heval : ContDiff ℝ 1 (fun z ↦ fderiv ℝ (Function.uncurry f) (t, z) (1, 0)) :=
    (hfd.comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  have hEq : (fun z ↦ dt f t z) = fun z ↦ fderiv ℝ (Function.uncurry f) (t, z) (1, 0) :=
    funext fun z ↦ dt_eq_fderiv_uncurry (hf.differentiable (by norm_num)) t z
  rw [hEq]
  exact heval.differentiable one_ne_zero

private lemma differentiable_dz_t_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → ℝ → E} (hf : ContDiff ℝ 2 (Function.uncurry f)) (z : ℝ) :
    Differentiable ℝ (fun t ↦ dz f t z) := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry f)) :=
    hf.fderiv_right (by norm_num)
  have heval : ContDiff ℝ 1 (fun t ↦ fderiv ℝ (Function.uncurry f) (t, z) (0, 1)) :=
    (hfd.comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
  have hEq : (fun t ↦ dz f t z) = fun t ↦ fderiv ℝ (Function.uncurry f) (t, z) (0, 1) :=
    funext fun t ↦ dz_eq_fderiv_uncurry (hf.differentiable (by norm_num)) t z
  rw [hEq]
  exact heval.differentiable one_ne_zero

private lemma dt_dz_eq_dz_dt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} (hf : ContDiff ℝ 2 (Function.uncurry f)) (t z : ℝ) :
    dt (dz f) t z = dz (dt f) t z := by
  have hdiff : Differentiable ℝ (Function.uncurry f) := hf.differentiable (by norm_num)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry f)) (t, z) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (t, z)
  let ev01 : ((ℝ × ℝ) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (0, 1)
  let ev10 : ((ℝ × ℝ) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (1, 0)
  have h_dz_fn : (fun τ ↦ dz f τ z) =
      fun τ ↦ ev01 (fderiv ℝ (Function.uncurry f) (τ, z)) :=
    funext fun τ ↦ dz_eq_fderiv_uncurry hdiff τ z
  have h_dt_fn : (fun ζ ↦ dt f t ζ) =
      fun ζ ↦ ev10 (fderiv ℝ (Function.uncurry f) (t, ζ)) :=
    funext fun ζ ↦ dt_eq_fderiv_uncurry hdiff t ζ
  have hd1 : HasDerivAt (fun τ ↦ ev01 (fderiv ℝ (Function.uncurry f) (τ, z)))
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t, z) (1, 0) (0, 1)) t :=
    ev01.hasFDerivAt.comp_hasDerivAt t
      (hfd_diff.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z)))
  have hd2 : HasDerivAt (fun ζ ↦ ev10 (fderiv ℝ (Function.uncurry f) (t, ζ)))
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t, z) (0, 1) (1, 0)) z :=
    ev10.hasFDerivAt.comp_hasDerivAt z
      (hfd_diff.hasFDerivAt.comp_hasDerivAt z
        ((hasDerivAt_const z t).prodMk (hasDerivAt_id' z)))
  rw [dt_def, h_dz_fn, hd1.deriv, dz_def, h_dt_fn, hd2.deriv]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) (1, 0) (0, 1)

/-! ### Involution reduction (`q = \sigma p^\ast`, `\sigma = \pm 1`) -/

private lemma star_ofReal_complex (x : ℝ) : star (x : ℂ) = (x : ℂ) :=
  Complex.conj_ofReal x

private lemma star_complex_I : star Complex.I = -Complex.I :=
  Complex.conj_I

private lemma star_eq_smul_of_eq_smul_star {p q : Fin 2 → ℂ} {σ : ℝ}
    (hσ : σ ^ 2 = 1) (hq : q = (σ : ℂ) • star p) :
    star p = (σ : ℂ) • q := by
  have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  ext i
  simp only [hq, Pi.smul_apply, smul_eq_mul]
  calc star (p i) = (σ : ℂ) ^ 2 * star (p i) := by rw [hσc, one_mul]
    _ = (σ : ℂ) * ((σ : ℂ) * star (p i)) := by ring

/-- Under the involution `q t = \sigma \overline{p t}` with `\sigma \in \mathbb{R}`, the rank-one
matrix `F_1(t) = q(t) p(t)^t` is automatically Hermitian. -/
theorem f_one_conjTranspose {p q : ℝ → Fin 2 → ℂ} {σ : ℝ} (t : ℝ)
    (hq : q t = (σ : ℂ) • star (p t)) :
    (Matrix.vecMulVec (q t) (p t))ᴴ = Matrix.vecMulVec (q t) (p t) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, hq, Pi.smul_apply,
    Pi.star_apply, smul_eq_mul, star_mul', star_star, star_ofReal_complex]
  ring

private lemma involution_f_hermitian {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    {H G : ℕ → ℝ → Fin 2 → ℂ} {F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hrec : IsLaxRecurrence p q r H G F)
    {σ : ℝ} (hσ : σ ^ 2 = 1) (hq : ∀ t, q t = (σ : ℂ) • star (p t))
    (k : ℕ) (hk : k ≥ 1) (hF0 : ∃ t₀, (F k t₀)ᴴ = F k t₀)
    (hGH : ∀ t, star (G k t) = -(σ : ℂ) • H k t ∧ star (H k t) = -(σ : ℂ) • G k t) :
    ∀ t, (F k t)ᴴ = F k t ∧ star (Matrix.trace (F k t)) = Matrix.trace (F k t) := by
  have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have hq_star : ∀ t, star (q t) = (σ : ℂ) • p t := by
    intro t; ext i; simp [hq t, star_ofReal_complex]
  have hp_star : ∀ t, star (p t) = (σ : ℂ) • q t :=
    fun t ↦ star_eq_smul_of_eq_smul_star hσ (hq t)
  let diffF : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun τ ↦ (F k τ)ᴴ - F k τ
  have hdiffF_diff : Differentiable ℝ diffF := fun τ ↦
    (hasDerivAt_conjTranspose (hrec.diff_F k hk τ).hasDerivAt).differentiableAt.sub
      (hrec.diff_F k hk τ)
  have hdiffF_deriv : ∀ τ, deriv diffF τ = 0 := by
    intro τ
    have hFτ : DifferentiableAt ℝ (F k) τ := hrec.diff_F k hk τ
    have hd_sub : deriv diffF τ = (deriv (F k) τ)ᴴ - deriv (F k) τ :=
      ((hasDerivAt_conjTranspose hFτ.hasDerivAt).sub hFτ.hasDerivAt).deriv
    rw [hd_sub, sub_eq_zero]
    have hderiv_eq : deriv (F k) τ = (-Complex.I) •
        (Matrix.vecMulVec (G k τ) (p τ) + Matrix.vecMulVec (q τ) (H k τ)) := by
      calc deriv (F k) τ = (-Complex.I * Complex.I) • deriv (F k) τ := by simp
        _ = (-Complex.I) • (Complex.I • deriv (F k) τ) := by rw [smul_smul]
        _ = (-Complex.I) •
              (Matrix.vecMulVec (G k τ) (p τ) + Matrix.vecMulVec (q τ) (H k τ)) := by
            rw [hrec.f_deriv k hk τ]
    rw [hderiv_eq]
    ext i j
    have hGi : star (G k τ j) = -(σ : ℂ) * H k τ j := by simpa using congr_fun (hGH τ).1 j
    have hHj : star (H k τ i) = -(σ : ℂ) * G k τ i := by simpa using congr_fun (hGH τ).2 i
    have hpi : star (p τ i) = (σ : ℂ) * q τ i := by simpa using congr_fun (hp_star τ) i
    have hqj : star (q τ j) = (σ : ℂ) * p τ j := by simpa using congr_fun (hq_star τ) j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, star_mul', star_add, star_neg,
      star_complex_I, neg_neg]
    rw [hGi, hHj, hpi, hqj]
    calc _ = -Complex.I * (σ : ℂ) ^ 2 * (G k τ i * p τ j + q τ i * H k τ j) := by ring
      _ = -Complex.I * (G k τ i * p τ j + q τ i * H k τ j) := by rw [hσc, mul_one]
  obtain ⟨t₀, ht₀⟩ := hF0
  intro t
  have hFt : (F k t)ᴴ = F k t := by
    have ht := is_const_of_deriv_eq_zero hdiffF_diff hdiffF_deriv t t₀
    have ht0' : diffF t₀ = 0 := sub_eq_zero.mpr ht₀
    rw [ht0'] at ht
    exact sub_eq_zero.mp ht
  refine ⟨hFt, ?_⟩
  rw [← Matrix.trace_conjTranspose (F k t), hFt]

/-- Under the involution `q = \sigma p^\ast` with `\sigma^2 = 1`, real `r`, and Hermitian initial
values for `F_k`, all recurrence blocks satisfy `G_k^\ast = -\sigma H_k`,
`H_k^\ast = -\sigma G_k`, `F_k^\dagger = F_k` (equivalently `F_k^\ast = F_k^t`), and
`\mathrm{Tr}\, F_k \in \mathbb{R}` for all `k \ge 1` and `t \in \mathbb{R}`. -/
theorem involution_recurrence_identities {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    {H G : ℕ → ℝ → Fin 2 → ℂ} {F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hrec : IsLaxRecurrence p q r H G F)
    {σ : ℝ} (hσ : σ ^ 2 = 1) (hq : ∀ t, q t = (σ : ℂ) • star (p t))
    (hr : ∀ t, star (r t) = r t) (hF0 : ∀ k ≥ 1, ∃ t₀, (F k t₀)ᴴ = F k t₀) :
    ∀ k ≥ 1, ∀ t,
      star (G k t) = -(σ : ℂ) • H k t ∧
      star (H k t) = -(σ : ℂ) • G k t ∧
      (F k t)ᴴ = F k t ∧
      (F k t).map star = (F k t)ᵀ ∧
      star (Matrix.trace (F k t)) = Matrix.trace (F k t) ∧
      (Matrix.trace (F k t)).im = 0 := by
  have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have hq_fn : q = fun t ↦ (σ : ℂ) • star (p t) := funext hq
  have h_symm : ∀ (u v : Fin 2 → ℂ),
      star u = -(σ : ℂ) • v → star v = -(σ : ℂ) • u := by
    intro u v huv
    ext i
    have hi : star (u i) = -(σ : ℂ) * v i := by simpa using congr_fun huv i
    have h1 : u i = -(σ : ℂ) * star (v i) := by
      simpa [star_ofReal_complex] using congr_arg star hi
    calc star (v i) = (σ : ℂ) ^ 2 * star (v i) := by rw [hσc, one_mul]
      _ = -(σ : ℂ) * (-(σ : ℂ) * star (v i)) := by ring
      _ = -(σ : ℂ) * u i := by rw [← h1]
  have h_main : ∀ k ≥ 1,
      (∀ t, star (G k t) = -(σ : ℂ) • H k t ∧ star (H k t) = -(σ : ℂ) • G k t) ∧
      (∀ t, (F k t)ᴴ = F k t ∧ star (Matrix.trace (F k t)) = Matrix.trace (F k t)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have hGH1 : ∀ t, star (G 1 t) = -(σ : ℂ) • H 1 t ∧ star (H 1 t) = -(σ : ℂ) • G 1 t := by
        intro t
        have h1 : star (G 1 t) = -(σ : ℂ) • H 1 t := by
          rw [hrec.g_one t, hrec.h_one t]
          have hdq : deriv q t = (σ : ℂ) • star (deriv p t) := by
            rw [hq_fn]
            exact ((hrec.diff_p t).hasDerivAt.star.const_smul (σ : ℂ)).deriv
          rw [hdq, hq t]
          ext i
          simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.star_apply, smul_eq_mul,
            star_sub, star_mul', star_star, star_complex_I, star_ofReal_complex]
          rw [hr t]
          ring
        exact ⟨h1, h_symm _ _ h1⟩
      exact ⟨hGH1, involution_f_hermitian hrec hσ hq 1 le_rfl (hF0 1 le_rfl) hGH1⟩
    | succ k hk ih =>
      obtain ⟨ihGH, ihF⟩ := ih
      have hGH_succ : ∀ t, star (G (k + 1) t) = -(σ : ℂ) • H (k + 1) t ∧
          star (H (k + 1) t) = -(σ : ℂ) • G (k + 1) t := by
        intro t
        have hH_eq : H k = fun τ ↦ -(σ : ℂ) • star (G k τ) := by
          ext τ i
          have h := congr_arg star (congr_fun (ihGH τ).2 i)
          simpa [star_ofReal_complex] using h
        have hdH : deriv (H k) t = -(σ : ℂ) • star (deriv (G k) t) := by
          rw [hH_eq]
          exact ((hrec.diff_G k hk t).hasDerivAt.star.const_smul (-(σ : ℂ))).deriv
        have hp_star := star_eq_smul_of_eq_smul_star hσ (hq t)
        have h2 : star (H (k + 1) t) = -(σ : ℂ) • G (k + 1) t := by
          rw [hrec.h_succ k hk t, hrec.g_succ k hk t, hdH]
          obtain ⟨hFt, hTrt⟩ := ihF t
          ext i
          have hFij : ∀ j, star (F k t j i) = F k t i j := by
            intro j; simpa using congr_fun (congr_fun hFt i) j
          have hp0 : star (p t 0) = (σ : ℂ) * q t 0 := by simpa using congr_fun hp_star 0
          have hp1 : star (p t 1) = (σ : ℂ) * q t 1 := by simpa using congr_fun hp_star 1
          have hH0 : star (H k t 0) = -(σ : ℂ) * G k t 0 := by
            simpa using congr_fun (ihGH t).2 0
          have hH1 : star (H k t 1) = -(σ : ℂ) * G k t 1 := by
            simpa using congr_fun (ihGH t).2 1
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.star_apply,
            Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
            Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two,
            star_add, star_mul', star_neg, star_star, apply_ite star, star_one, star_zero,
            star_complex_I, star_ofReal_complex]
          rw [hr t, hTrt, hFij 0, hFij 1]
          fin_cases i
          · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte, zero_ne_one]
            rw [hp0, hp1, hH0]; ring
          · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte]
            rw [hp0, hp1, hH1]; ring
        exact ⟨h_symm _ _ h2, h2⟩
      exact ⟨hGH_succ,
        involution_f_hermitian hrec hσ hq (k + 1) (Nat.le_succ_of_le hk)
          (hF0 (k + 1) (Nat.le_succ_of_le hk)) hGH_succ⟩
  intro k hk t
  obtain ⟨hGt, hHt⟩ := (h_main k hk).1 t
  obtain ⟨hFt, hTrt⟩ := (h_main k hk).2 t
  have hFmap : (F k t).map star = (F k t)ᵀ := by
    ext i j
    have h := congr_fun (congr_fun hFt j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h
  have hTrim : (Matrix.trace (F k t)).im = 0 := by
    have him := congr_arg Complex.im hTrt
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  exact ⟨hGt, hHt, hFt, hFmap, hTrt, hTrim⟩

/-- Pointwise conjugate relation between the two stationary Novikov equations under the involution
`q = \sigma p^\ast` (`\sigma^2 = 1`). -/
theorem stationaryEquation_conj_eq
    {p q : ℝ → Fin 2 → ℂ} {H G : ℕ → ℝ → Fin 2 → ℂ} {n : ℕ} {c : ℕ → ℂ}
    {σ : ℝ} (hσ : σ ^ 2 = 1) (t : ℝ)
    (hq : q t = (σ : ℂ) • star (p t))
    (hHG : ∀ m ∈ Finset.Icc 1 (n + 1), star (H m t) = -(σ : ℂ) • G m t)
    (hc1 : ∀ k ∈ Finset.Icc 1 (n + 2), star (c k) = c k)
    (hc2 : c (n + 4) = star (c (n + 3))) :
    star (H (n + 1) t + (∑ k ∈ Finset.Icc 1 n, c k • H (n + 1 - k) t) +
        (matrixCn n c)ᵀ *ᵥ p t) =
      -(σ : ℂ) • (G (n + 1) t + (∑ k ∈ Finset.Icc 1 n, c k • G (n + 1 - k) t) -
        matrixCn n c *ᵥ q t) := by
  have hHn1 : star (H (n + 1) t) = -(σ : ℂ) • G (n + 1) t :=
    hHG (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hsum : star (∑ k ∈ Finset.Icc 1 n, c k • H (n + 1 - k) t) =
      -(σ : ℂ) • ∑ k ∈ Finset.Icc 1 n, c k • G (n + 1 - k) t := by
    rw [star_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_mem := Finset.mem_Icc.mp hk
    have hck := hc1 k (Finset.mem_Icc.mpr ⟨hk_mem.1, by omega⟩)
    have hHk := hHG (n + 1 - k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [star_smul, hck, hHk, smul_comm]
  have hcn1 := hc1 (n + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hcn2 := hc1 (n + 2) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hcn3 : star (c (n + 4)) = c (n + 3) := by rw [hc2, star_star]
  have hp_star := star_eq_smul_of_eq_smul_star hσ hq
  have hmat : star ((matrixCn n c)ᵀ *ᵥ p t) = (σ : ℂ) • (matrixCn n c *ᵥ q t) := by
    have hp0 : star (p t 0) = (σ : ℂ) * q t 0 := by simpa using congr_fun hp_star 0
    have hp1 : star (p t 1) = (σ : ℂ) * q t 1 := by simpa using congr_fun hp_star 1
    ext ⟨i, hi⟩
    interval_cases i
    · simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, matrixCn_apply, Fin.zero_eta, Fin.cases_zero,
        fin2_cases_one, Fin.sum_univ_two, star_add, star_mul', star_ofNat]
      rw [hcn1, hcn2, hcn3, hp0, hp1]; ring
    · simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, matrixCn_apply, Fin.mk_one, Fin.cases_zero,
        fin2_cases_one, Fin.sum_univ_two, star_add, star_mul', star_ofNat]
      rw [hcn1, hcn2, ← hc2, hp0, hp1]; ring
  rw [star_add, star_add, hHn1, hsum, hmat]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Under the involution `q = \sigma p^\ast` (`\sigma^2 = 1`) and the reality/conjugation
conditions on `c_k`, the two equations of `IsStationaryEquation p q H G n c` are equivalent. -/
theorem isStationaryEquation_involution_iff
    {p q : ℝ → Fin 2 → ℂ} {H G : ℕ → ℝ → Fin 2 → ℂ} {n : ℕ} {c : ℕ → ℂ}
    {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hq : ∀ t, q t = (σ : ℂ) • star (p t))
    (hHG : ∀ m ∈ Finset.Icc 1 (n + 1), ∀ t, star (H m t) = -(σ : ℂ) • G m t)
    (hc1 : ∀ k ∈ Finset.Icc 1 (n + 2), star (c k) = c k)
    (hc2 : c (n + 4) = star (c (n + 3))) :
    IsStationaryEquation p q H G n c ↔
      ∀ t, H (n + 1) t + (∑ k ∈ Finset.Icc 1 n, c k • H (n + 1 - k) t) +
        (matrixCn n c)ᵀ *ᵥ p t = 0 := by
  rw [isStationaryEquation_def]
  have hσ_ne : -(σ : ℂ) ≠ 0 := by
    intro hzero
    have h1 : (σ : ℂ) = 0 := neg_eq_zero.mp hzero
    have h2 : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
    rw [h1] at h2
    norm_num at h2
  refine ⟨fun h t ↦ (h t).1, fun h t ↦ ⟨h t, ?_⟩⟩
  have hconj := stationaryEquation_conj_eq hσ t (hq t) (fun m hm ↦ hHG m hm t) hc1 hc2
  rw [h t, star_zero] at hconj
  exact (smul_eq_zero.mp hconj.symm).resolve_left hσ_ne

private lemma stationary_involution_matrix_mulVec
    {p q : ℝ → Fin 2 → ℂ} {H G : ℕ → ℝ → Fin 2 → ℂ} {n : ℕ} {c : ℕ → ℂ}
    {σ : ℝ} (hσ : σ ^ 2 = 1) (t : ℝ)
    (hstat : IsStationaryEquation p q H G n c)
    (hq : q t = (σ : ℂ) • star (p t))
    (hHG : ∀ m ∈ Finset.Icc 1 (n + 1), star (H m t) = -(σ : ℂ) • G m t)
    (hc : ∀ k ∈ Finset.Icc 1 n, star (c k) = c k) :
    ((matrixCn n c)ᴴ - matrixCn n c) *ᵥ star (p t) = 0 := by
  rw [isStationaryEquation_def] at hstat
  obtain ⟨hstat1, hstat2⟩ := hstat t
  have h1 := congr_arg star hstat1
  rw [star_zero, star_add, star_add] at h1
  have hHn1 := hHG (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hsum : star (∑ k ∈ Finset.Icc 1 n, c k • H (n + 1 - k) t) =
      -(σ : ℂ) • ∑ k ∈ Finset.Icc 1 n, c k • G (n + 1 - k) t := by
    rw [star_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_mem := Finset.mem_Icc.mp hk
    rw [star_smul, hc k hk, hHG (n + 1 - k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), smul_comm]
  have h2 := congr_arg (fun v ↦ (σ : ℂ) • v) hstat2
  rw [smul_zero, smul_sub, smul_add] at h2
  have hcomb : star ((matrixCn n c)ᵀ *ᵥ p t) - (σ : ℂ) • (matrixCn n c *ᵥ q t) = 0 := by
    rw [hHn1, hsum] at h1
    ext i
    have hi1 := congr_fun h1 i
    have hi2 := congr_fun h2 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul] at hi1 hi2 ⊢
    linear_combination hi1 + hi2
  have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have hσ_star_p : (σ : ℂ) • q t = star (p t) := by
    ext i
    simp only [hq, Pi.smul_apply, smul_eq_mul]
    calc (σ : ℂ) * ((σ : ℂ) * star (p t i)) = (σ : ℂ) ^ 2 * star (p t i) := by ring
      _ = star (p t i) := by rw [hσc, one_mul]
  rw [← hcomb]
  ext i
  have hq0 : (σ : ℂ) * q t 0 = star (p t 0) := by simpa using congr_fun hσ_star_p 0
  have hq1 : (σ : ℂ) * q t 1 = star (p t 1) := by simpa using congr_fun hσ_star_p 1
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply,
    Matrix.conjTranspose_apply, Matrix.transpose_apply, Pi.star_apply, Pi.smul_apply,
    smul_eq_mul, Fin.sum_univ_two, star_add, star_mul']
  rw [← hq0, ← hq1]
  ring

private lemma matrixCn_hermitian_iff (n : ℕ) (c : ℕ → ℂ) :
    (matrixCn n c)ᴴ - matrixCn n c = 0 ↔
      star (c (n + 1)) = c (n + 1) ∧
      star (c (n + 2)) = c (n + 2) ∧
      c (n + 4) = star (c (n + 3)) := by
  rw [sub_eq_zero]
  constructor
  · intro h
    have h00 : star (2 * c (n + 1) + c (n + 2)) = 2 * c (n + 1) + c (n + 2) := by
      simpa [matrixCn_apply] using congr_fun (congr_fun h 0) 0
    have h11 : star (c (n + 1) + 2 * c (n + 2)) = c (n + 1) + 2 * c (n + 2) := by
      simpa [matrixCn_apply, fin2_cases_one] using congr_fun (congr_fun h 1) 1
    have h01 : star (c (n + 4)) = c (n + 3) := by
      simpa [matrixCn_apply, fin2_cases_one] using congr_fun (congr_fun h 0) 1
    simp only [star_add, star_mul', star_ofNat] at h00 h11
    have h31 : 3 * (star (c (n + 1)) - c (n + 1)) = 0 := by
      linear_combination 2 * h00 - h11
    have hcn1 : star (c (n + 1)) = c (n + 1) :=
      sub_eq_zero.mp ((mul_eq_zero.mp h31).resolve_left (by norm_num))
    have hcn2 : star (c (n + 2)) = c (n + 2) := by
      have hsub : star (c (n + 2)) - c (n + 2) = 0 := by
        linear_combination h00 - 2 * hcn1
      exact sub_eq_zero.mp hsub
    exact ⟨hcn1, hcn2, (star_star (c (n + 4))).symm.trans (congr_arg star h01)⟩
  · rintro ⟨hcn1, hcn2, hcn34⟩
    ext ⟨i, hi⟩ ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;>
      simp [Matrix.conjTranspose_apply, matrixCn_apply, fin2_cases_one, hcn1, hcn2, hcn34]

private lemma mat2_eq_zero_of_mulVec_two {M : Matrix (Fin 2) (Fin 2) ℂ}
    {u v : Fin 2 → ℂ} (hdet : u 0 * v 1 ≠ v 0 * u 1)
    (hu : M *ᵥ u = 0) (hv : M *ᵥ v = 0) : M = 0 := by
  have hdet_ne : u 0 * v 1 - v 0 * u 1 ≠ 0 := sub_ne_zero.mpr hdet
  ext i ⟨j, hj⟩
  have hui : M i 0 * u 0 + M i 1 * u 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hu i
  have hvi : M i 0 * v 0 + M i 1 * v 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hv i
  interval_cases j
  · have hmul : M i 0 * (u 0 * v 1 - v 0 * u 1) = 0 := by
      calc M i 0 * (u 0 * v 1 - v 0 * u 1)
          = (M i 0 * u 0 + M i 1 * u 1) * v 1 - (M i 0 * v 0 + M i 1 * v 1) * u 1 := by ring
        _ = 0 := by rw [hui, hvi]; ring
    exact (mul_eq_zero.mp hmul).resolve_right hdet_ne
  · have hmul : M i 1 * (u 0 * v 1 - v 0 * u 1) = 0 := by
      calc M i 1 * (u 0 * v 1 - v 0 * u 1)
          = u 0 * (M i 0 * v 0 + M i 1 * v 1) - v 0 * (M i 0 * u 0 + M i 1 * u 1) := by ring
        _ = 0 := by rw [hvi, hui]; ring
    exact (mul_eq_zero.mp hmul).resolve_right hdet_ne

/-- If `IsStationaryEquation p q H G n c` holds under the involution `q = \sigma p^\ast`
(`\sigma^2 = 1`) at two times `t_1, t_2` where `p(t_1)` and `p(t_2)` are linearly independent,
and `c_1, \dots, c_n \in \mathbb{R}`, then `c_{n+1}, c_{n+2} \in \mathbb{R}` and
`c_{n+4} = c_{n+3}^\ast`. -/
theorem stationary_constants_of_involution_of_two_times
    {p q : ℝ → Fin 2 → ℂ} {H G : ℕ → ℝ → Fin 2 → ℂ} {n : ℕ} {c : ℕ → ℂ}
    {σ : ℝ} (hσ : σ ^ 2 = 1) (t₁ t₂ : ℝ)
    (hstat : IsStationaryEquation p q H G n c)
    (hq : ∀ t, q t = (σ : ℂ) • star (p t))
    (hHG : ∀ m ∈ Finset.Icc 1 (n + 1), ∀ t, star (H m t) = -(σ : ℂ) • G m t)
    (hc : ∀ k ∈ Finset.Icc 1 n, star (c k) = c k)
    (hdet : p t₁ 0 * p t₂ 1 ≠ p t₂ 0 * p t₁ 1) :
    star (c (n + 1)) = c (n + 1) ∧
    star (c (n + 2)) = c (n + 2) ∧
    c (n + 4) = star (c (n + 3)) := by
  rw [← matrixCn_hermitian_iff]
  refine mat2_eq_zero_of_mulVec_two (u := star (p t₁)) (v := star (p t₂)) ?_
    (stationary_involution_matrix_mulVec hσ t₁ hstat (hq t₁) (fun m hm ↦ hHG m hm t₁) hc)
    (stationary_involution_matrix_mulVec hσ t₂ hstat (hq t₂) (fun m hm ↦ hHG m hm t₂) hc)
  intro hEq
  exact hdet (by simpa [star_mul', mul_comm] using congr_arg star hEq)

/-- If `IsStationaryEquation p q H G n c` holds under the involution `q = \sigma p^\ast`
(`\sigma^2 = 1`), `c_1, \dots, c_n \in \mathbb{R}`, and the component functions
`p_1, p_2 : \mathbb{R} \to \mathbb{C}` are linearly independent over `\mathbb{C}`, then
`c_{n+1}, c_{n+2} \in \mathbb{R}` and `c_{n+4} = c_{n+3}^\ast`. -/
theorem stationary_constants_of_involution
    {p q : ℝ → Fin 2 → ℂ} {H G : ℕ → ℝ → Fin 2 → ℂ} {n : ℕ} {c : ℕ → ℂ}
    {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hstat : IsStationaryEquation p q H G n c)
    (hq : ∀ t, q t = (σ : ℂ) • star (p t))
    (hHG : ∀ m ∈ Finset.Icc 1 (n + 1), ∀ t, star (H m t) = -(σ : ℂ) • G m t)
    (hc : ∀ k ∈ Finset.Icc 1 n, star (c k) = c k)
    (hlin : LinearIndependent ℂ (fun i : Fin 2 ↦ fun t : ℝ ↦ p t i)) :
    star (c (n + 1)) = c (n + 1) ∧
    star (c (n + 2)) = c (n + 2) ∧
    c (n + 4) = star (c (n + 3)) := by
  have hex : ∃ t₁ t₂ : ℝ, p t₁ 0 * p t₂ 1 ≠ p t₂ 0 * p t₁ 1 := by
    by_contra hno
    push Not at hno
    rw [Fintype.linearIndependent_iff] at hlin
    by_cases hp0 : ∀ t, p t 0 = 0
    · have hcomb : ∑ i : Fin 2, (![1, 0] : Fin 2 → ℂ) i • (fun t ↦ p t i) = 0 := by
        ext t; simp [Fin.sum_univ_two, hp0 t]
      have h10 := hlin ![1, 0] hcomb 0
      norm_num at h10
    · push Not at hp0
      obtain ⟨t₁, ht₁⟩ := hp0
      have hcomb : ∑ i : Fin 2, (![p t₁ 1, -p t₁ 0] : Fin 2 → ℂ) i • (fun t ↦ p t i) = 0 := by
        ext t₂
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination -(hno t₁ t₂)
      have hg1 := hlin ![p t₁ 1, -p t₁ 0] hcomb 1
      dsimp at hg1
      exact ht₁ (neg_eq_zero.mp hg1)
  obtain ⟨t₁, t₂, hdet⟩ := hex
  exact stationary_constants_of_involution_of_two_times hσ t₁ t₂ hstat hq hHG hc hdet

/-- Without linear independence of the component functions `p_1, p_2`, a smooth nowhere-vanishing
potential `p` satisfying the involution `q = \sigma p^\ast` (`\sigma^2 = 1`), real parameter `r`,
the Lax recurrence with Hermitian `F_k`, real `c_1`, and the `n = 1` stationary Novikov equations
need not satisfy `c_2, c_3 \in \mathbb{R}` or `c_5 = c_4^\ast`. -/
theorem stationary_constants_involution_counterexample :
    ∃ (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
      (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (c : ℕ → ℂ) (σ : ℝ),
      σ ^ 2 = 1 ∧
      ContDiff ℝ (⊤ : ℕ∞) p ∧
      (∀ t, p t ≠ 0) ∧
      (∀ t, q t = (σ : ℂ) • star (p t)) ∧
      (∀ t, star (r t) = r t) ∧
      IsLaxRecurrence p q r H G F ∧
      (∀ k ≥ 1, ∀ t, (F k t)ᴴ = F k t) ∧
      (∀ k ∈ Finset.Icc 1 1, star (c k) = c k) ∧
      IsStationaryEquation p q H G 1 c ∧
      star (c 2) ≠ c 2 ∧
      star (c 3) ≠ c 3 ∧
      c 5 ≠ star (c 4) := by
  let p : ℝ → Fin 2 → ℂ := fun _ ↦ ![1, Complex.I]
  let q : ℝ → Fin 2 → ℂ := fun _ ↦ ![1, -Complex.I]
  let r : ℝ → ℂ := fun _ ↦ 0
  let H : ℕ → ℝ → Fin 2 → ℂ := fun k t ↦ if k = 2 then (4 : ℂ) • p t else 0
  let G : ℕ → ℝ → Fin 2 → ℂ := fun k t ↦ if k = 2 then (-4 : ℂ) • q t else 0
  let F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun k t ↦
    if k = 1 then Matrix.vecMulVec (q t) (p t) else 0
  let c : ℕ → ℂ := fun k ↦
    if k = 2 ∨ k = 3 then (-4 + Complex.I) / 3
    else if k = 4 then 1
    else if k = 5 then -1
    else 0
  have hq_inv : ∀ t, q t = ((1 : ℝ) : ℂ) • star (p t) := by
    intro t
    ext ⟨i, hi⟩
    interval_cases i <;> simp [p, q, star_complex_I]
  refine ⟨p, q, r, H, G, F, c, 1, by norm_num, contDiff_const, ?_, hq_inv,
    fun _ ↦ by simp [r], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t h
    have h0 : (1 : ℂ) = 0 := congr_fun h 0
    exact one_ne_zero h0
  · refine
      { diff_p := differentiable_const _
        diff_q := differentiable_const _
        diff_H := fun k _ ↦ by
          have hcH : H k = fun _ ↦ if k = 2 then (4 : ℂ) • ![1, Complex.I] else 0 := rfl
          rw [hcH]; exact differentiable_const _
        diff_G := fun k _ ↦ by
          have hcG : G k = fun _ ↦ if k = 2 then (-4 : ℂ) • ![1, -Complex.I] else 0 := rfl
          rw [hcG]; exact differentiable_const _
        diff_F := fun k _ ↦ by
          have hcF : F k = fun _ ↦
              if k = 1 then Matrix.vecMulVec ![1, -Complex.I] ![1, Complex.I] else 0 := rfl
          rw [hcF]; exact differentiable_const _
        h_one := fun t ↦ by simp [H, p, r, deriv_const]
        g_one := fun t ↦ by simp [G, q, r, deriv_const]
        f_one := fun t ↦ by simp [F]
        f_deriv := fun k _ t ↦ by
          have hdF : deriv (F k) t = 0 := by
            change deriv (fun _ : ℝ ↦
              if k = 1 then Matrix.vecMulVec ![1, -Complex.I] ![1, Complex.I] else 0) t = 0
            exact deriv_const t _
          rw [hdF, smul_zero]
          by_cases hk2 : k = 2
          · subst hk2
            ext ⟨i, hi⟩ ⟨j, hj⟩
            interval_cases i <;> interval_cases j <;>
              simp [G, H, p, q] <;> ring
          · ext i j
            simp [G, H, hk2]
        h_succ := fun k hk t ↦ by
          have hdH : deriv (H k) t = 0 := by
            change deriv (fun _ : ℝ ↦ if k = 2 then (4 : ℂ) • ![1, Complex.I] else 0) t = 0
            exact deriv_const t _
          rw [hdH]
          by_cases hk1 : k = 1
          · subst hk1
            ext ⟨i, hi⟩
            interval_cases i <;>
              simp [H, F, p, q, r, Matrix.mulVec, dotProduct, Matrix.trace_fin_two,
                Fin.sum_univ_two, Function.swap] <;> norm_num; ring
          · have hk2 : k + 1 ≠ 2 := by omega
            simp [H, F, r, hk1, hk2]
        g_succ := fun k hk t ↦ by
          have hdG : deriv (G k) t = 0 := by
            change deriv (fun _ : ℝ ↦ if k = 2 then (-4 : ℂ) • ![1, -Complex.I] else 0) t = 0
            exact deriv_const t _
          rw [hdG]
          by_cases hk1 : k = 1
          · subst hk1
            ext ⟨i, hi⟩
            interval_cases i <;>
              simp [G, F, p, q, r, Matrix.mulVec, dotProduct, Matrix.trace_fin_two,
                Fin.sum_univ_two] <;> norm_num; ring
          · have hk2 : k + 1 ≠ 2 := by omega
            simp [G, F, r, hk1, hk2] }
  · intro k _ t
    by_cases hk1 : k = 1
    · subst hk1
      simpa [F] using f_one_conjTranspose t (hq_inv t)
    · simp [F, hk1]
  · intro k hk
    have hk1 : k = 1 := by simpa using hk
    subst hk1
    simp [c]
  · rw [isStationaryEquation_def]
    intro t
    rw [Finset.Icc_self, Finset.sum_singleton]
    constructor
    · ext ⟨i, hi⟩
      interval_cases i
      · simp [H, p, c, matrixCn_apply, fin2_cases_one, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
        ring
      · simp [H, p, c, matrixCn_apply, fin2_cases_one, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
        linear_combination Complex.I_sq
    · ext ⟨i, hi⟩
      interval_cases i
      · simp [G, q, c, matrixCn_apply, fin2_cases_one, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
        ring
      · simp [G, q, c, matrixCn_apply, fin2_cases_one, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
        linear_combination Complex.I_sq
  · intro h
    have him := congr_arg Complex.im h
    simp [c] at him
    norm_num at him
  · intro h
    have him := congr_arg Complex.im h
    simp [c] at him
    norm_num at him
  · intro h
    have hre := congr_arg Complex.re h
    simp [c] at hre
    norm_num at hre

/-! ### Lax-pair zero-curvature compatibility and potential existence -/

/-- Zero-curvature commutator `i \partial_t W_k - i \partial_z U + U W_k - W_k U` for the Lax pair
`(U, W_k)`. -/
noncomputable def zeroCurvature (p q : ℝ → ℝ → Fin 2 → ℂ) (r rk : ℝ → ℝ → ℂ)
    (H G : ℝ → ℕ → ℝ → Fin 2 → ℂ) (F : ℝ → ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (k : ℕ) (lam : ℂ) (t z : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Complex.I • deriv (fun τ ↦ laxWk (fun τ' ↦ p τ' z) (fun τ' ↦ q τ' z)
    (fun τ' ↦ rk τ' z) (H z) (G z) (F z) k lam τ) t -
  Complex.I • deriv (fun ζ ↦ matrixU lam (r t ζ) (p t ζ) (q t ζ)) z +
  matrixU lam (r t z) (p t z) (q t z) *
    laxWk (fun τ' ↦ p τ' z) (fun τ' ↦ q τ' z)
      (fun τ' ↦ rk τ' z) (H z) (G z) (F z) k lam t -
  laxWk (fun τ' ↦ p τ' z) (fun τ' ↦ q τ' z)
    (fun τ' ↦ rk τ' z) (H z) (G z) (F z) k lam t *
    matrixU lam (r t z) (p t z) (q t z)

theorem zeroCurvature_def (p q : ℝ → ℝ → Fin 2 → ℂ) (r rk : ℝ → ℝ → ℂ)
    (H G : ℝ → ℕ → ℝ → Fin 2 → ℂ) (F : ℝ → ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (k : ℕ) (lam : ℂ) (t z : ℝ) :
    zeroCurvature p q r rk H G F k lam t z =
      Complex.I • deriv (fun τ ↦ laxWk (fun τ' ↦ p τ' z) (fun τ' ↦ q τ' z)
        (fun τ' ↦ rk τ' z) (H z) (G z) (F z) k lam τ) t -
      Complex.I • deriv (fun ζ ↦ matrixU lam (r t ζ) (p t ζ) (q t ζ)) z +
      matrixU lam (r t z) (p t z) (q t z) *
        laxWk (fun τ' ↦ p τ' z) (fun τ' ↦ q τ' z)
          (fun τ' ↦ rk τ' z) (H z) (G z) (F z) k lam t -
      laxWk (fun τ' ↦ p τ' z) (fun τ' ↦ q τ' z)
        (fun τ' ↦ rk τ' z) (H z) (G z) (F z) k lam t *
        matrixU lam (r t z) (p t z) (q t z) := by rfl

@[simp, grind =]
theorem zeroCurvature_apply (p q : ℝ → ℝ → Fin 2 → ℂ) (r rk : ℝ → ℝ → ℂ)
    (H G : ℝ → ℕ → ℝ → Fin 2 → ℂ) (F : ℝ → ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (k : ℕ) (lam : ℂ) (t z : ℝ) (i j : Fin 3) :
    zeroCurvature p q r rk H G F k lam t z i j =
      (Complex.I • deriv (fun τ ↦ laxWk (fun τ' ↦ p τ' z) (fun τ' ↦ q τ' z)
        (fun τ' ↦ rk τ' z) (H z) (G z) (F z) k lam τ) t -
      Complex.I • deriv (fun ζ ↦ matrixU lam (r t ζ) (p t ζ) (q t ζ)) z +
      matrixU lam (r t z) (p t z) (q t z) *
        laxWk (fun τ' ↦ p τ' z) (fun τ' ↦ q τ' z)
          (fun τ' ↦ rk τ' z) (H z) (G z) (F z) k lam t -
      laxWk (fun τ' ↦ p τ' z) (fun τ' ↦ q τ' z)
        (fun τ' ↦ rk τ' z) (H z) (G z) (F z) k lam t *
        matrixU lam (r t z) (p t z) (q t z)) i j := by rfl

private lemma blockV0_add (Ff₁ Ff₂ : ℂ) (H₁ H₂ G₁ G₂ : Fin 2 → ℂ)
    (F₁ F₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    blockV0 Ff₁ H₁ G₁ F₁ + blockV0 Ff₂ H₂ G₂ F₂ =
      blockV0 (Ff₁ + Ff₂) (H₁ + H₂) (G₁ + G₂) (F₁ + F₂) := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;>
    simp [blockV0_apply, fin3_cases_one, fin3_cases_two]; ring

private lemma blockV0_smul (c Ff : ℂ) (H G : Fin 2 → ℂ) (F : Matrix (Fin 2) (Fin 2) ℂ) :
    c • blockV0 Ff H G F = blockV0 (c * Ff) (c • H) (c • G) (c • F) := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;>
    simp [blockV0_apply, fin3_cases_one, fin3_cases_two]

private lemma blockV0_neg (Ff : ℂ) (H G : Fin 2 → ℂ) (F : Matrix (Fin 2) (Fin 2) ℂ) :
    -blockV0 Ff H G F = blockV0 (-Ff) (-H) (-G) (-F) := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;>
    simp [blockV0_apply, fin3_cases_one, fin3_cases_two]

private lemma blockV0_eq_zero_iff (Ff : ℂ) (H G : Fin 2 → ℂ)
    (F : Matrix (Fin 2) (Fin 2) ℂ) :
    blockV0 Ff H G F = 0 ↔ Ff = 0 ∧ H = 0 ∧ G = 0 ∧ F = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [blockV0_apply] using congr_fun (congr_fun h 0) 0
    · ext ⟨j, hj⟩
      interval_cases j
      · simpa [blockV0_apply, fin3_cases_one] using congr_fun (congr_fun h 0) 1
      · simpa [blockV0_apply, fin3_cases_two] using congr_fun (congr_fun h 0) 2
    · ext ⟨i, hi⟩
      interval_cases i
      · simpa [blockV0_apply, fin3_cases_one] using congr_fun (congr_fun h 1) 0
      · simpa [blockV0_apply, fin3_cases_two] using congr_fun (congr_fun h 2) 0
    · ext ⟨i, hi⟩ ⟨j, hj⟩
      interval_cases i <;> interval_cases j
      · simpa [blockV0_apply, fin3_cases_one] using congr_fun (congr_fun h 1) 1
      · simpa [blockV0_apply, fin3_cases_one, fin3_cases_two] using congr_fun (congr_fun h 1) 2
      · simpa [blockV0_apply, fin3_cases_one, fin3_cases_two] using congr_fun (congr_fun h 2) 1
      · simpa [blockV0_apply, fin3_cases_two] using congr_fun (congr_fun h 2) 2
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    ext ⟨i, hi⟩ ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;>
      simp [blockV0_apply, fin3_cases_one, fin3_cases_two]

private lemma matrixQ_eq_blockV0 (p q : Fin 2 → ℂ) :
    matrixQ p q = blockV0 0 p (-q) 0 := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;>
    simp [matrixQ_apply, blockV0_apply, fin3_cases_one, fin3_cases_two]

private lemma matrixJ_eq_blockV0 :
    matrixJ = blockV0 (-2 / 3 : ℂ) 0 0 ((-1 / 3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;>
    simp [matrixJ_apply, blockV0_apply, fin3_cases_one, fin3_cases_two]; norm_num

private lemma commutator_matrixJ_blockV0 (Ff : ℂ) (H G : Fin 2 → ℂ)
    (F : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixJ * blockV0 Ff H G F - blockV0 Ff H G F * matrixJ = blockV0 0 H (-G) 0 := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;>
    simp [Matrix.mul_apply, matrixJ_apply, blockV0_apply, fin3_cases_one, fin3_cases_two] <;> ring

private lemma commutator_matrixQ_blockV0 (p q : Fin 2 → ℂ) (Ff : ℂ) (H G : Fin 2 → ℂ)
    (F : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixQ p q * blockV0 Ff H G F - blockV0 Ff H G F * matrixQ p q =
      blockV0 (-(dotProduct p G + dotProduct H q)) ((Fᵀ + Ff • 1) *ᵥ p)
        ((F + Ff • 1) *ᵥ q) (-(Matrix.vecMulVec G p + Matrix.vecMulVec q H)) := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, matrixQ_apply,
      blockV0_apply, fin3_cases_one, fin3_cases_two, dotProduct, Matrix.mulVec,
      Matrix.vecMulVec_apply] <;> ring

private lemma laxVk_t_evolution {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    {H G : ℕ → ℝ → Fin 2 → ℂ} {F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hrec : IsLaxRecurrence p q r H G F) (k : ℕ) (lam : ℂ) (t : ℝ) :
    DifferentiableAt ℝ (fun τ ↦ laxVk p q H G F k lam τ) t ∧
    Complex.I • deriv (fun τ ↦ laxVk p q H G F k lam τ) t +
      (matrixU lam (r t) (p t) (q t) * laxVk p q H G F k lam t -
        laxVk p q H G F k lam t * matrixU lam (r t) (p t) (q t)) =
      blockV0 0 (H (k + 1) t) (-G (k + 1) t) 0 := by
  induction k with
  | zero =>
    have hV0_fn : (fun τ ↦ laxVk p q H G F 0 lam τ) =
        fun τ ↦ (-lam) • matrixJ + matrixQ (p τ) (q τ) := by
      funext τ; rw [laxVk_zero, matrixU0_def]
    have hdiffQ := differentiableAt_matrixQ_apply (hrec.diff_p t) (hrec.diff_q t)
    have hdiffV0 : DifferentiableAt ℝ (fun τ ↦ laxVk p q H G F 0 lam τ) t := by
      rw [hV0_fn]; exact hdiffQ.const_add _
    refine ⟨hdiffV0, ?_⟩
    have hderivV0 : deriv (fun τ ↦ laxVk p q H G F 0 lam τ) t =
        matrixQ (deriv p t) (deriv q t) := by
      rw [hV0_fn, ← deriv_matrixQ_apply (hrec.diff_p t) (hrec.diff_q t)]
      exact (hdiffQ.hasDerivAt.const_add ((-lam) • matrixJ)).deriv
    rw [hderivV0, laxVk_zero, matrixU_def, matrixU0_def, matrixQ_eq_blockV0, matrixQ_eq_blockV0]
    have hcomm : ((-lam) • matrixJ + blockV0 0 (p t) (-q t) 0 + r t • matrixJ) *
          ((-lam) • matrixJ + blockV0 0 (p t) (-q t) 0) -
        ((-lam) • matrixJ + blockV0 0 (p t) (-q t) 0) *
          ((-lam) • matrixJ + blockV0 0 (p t) (-q t) 0 + r t • matrixJ) =
        r t • (matrixJ * blockV0 0 (p t) (-q t) 0 - blockV0 0 (p t) (-q t) 0 * matrixJ) := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      interval_cases i <;> interval_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, matrixJ_apply, blockV0_apply,
          fin3_cases_one, fin3_cases_two] <;> ring
    rw [hcomm, commutator_matrixJ_blockV0, blockV0_smul, blockV0_smul, blockV0_add]
    simp only [mul_zero, smul_zero, smul_neg, zero_add]
    congr 1
    · exact (hrec.h_one t).symm
    · rw [hrec.g_one t]; abel
  | succ k ih =>
    have hdiffVk := ih.1
    have hVk1_fn : (fun τ ↦ laxVk p q H G F (k + 1) lam τ) = fun τ ↦
        lam • laxVk p q H G F k lam τ +
          blockV0 (Matrix.trace (F (k + 1) τ)) (H (k + 1) τ) (G (k + 1) τ) (F (k + 1) τ) :=
      funext fun τ ↦ laxVk_succ p q H G F k lam τ
    have hk1 : k + 1 ≥ 1 := by omega
    have hTr_diff : DifferentiableAt ℝ (fun τ ↦ Matrix.trace (F (k + 1) τ)) t :=
      (traceCLM.hasFDerivAt.comp_hasDerivAt t
        (hrec.diff_F (k + 1) hk1 t).hasDerivAt).differentiableAt
    have hV0_diff := differentiableAt_blockV0_apply hTr_diff (hrec.diff_H (k + 1) hk1 t)
      (hrec.diff_G (k + 1) hk1 t) (hrec.diff_F (k + 1) hk1 t)
    have hdiffVk1 : DifferentiableAt ℝ (fun τ ↦ laxVk p q H G F (k + 1) lam τ) t := by
      rw [hVk1_fn]; exact (hdiffVk.const_smul lam).add hV0_diff
    refine ⟨hdiffVk1, ?_⟩
    have hderivVk1 : deriv (fun τ ↦ laxVk p q H G F (k + 1) lam τ) t =
        lam • deriv (fun τ ↦ laxVk p q H G F k lam τ) t +
          blockV0 (Matrix.trace (deriv (F (k + 1)) t))
            (deriv (H (k + 1)) t) (deriv (G (k + 1)) t) (deriv (F (k + 1)) t) := by
      rw [hVk1_fn, ← deriv_trace_apply (hrec.diff_F (k + 1) hk1 t),
        ← deriv_blockV0_apply hTr_diff (hrec.diff_H (k + 1) hk1 t)
          (hrec.diff_G (k + 1) hk1 t) (hrec.diff_F (k + 1) hk1 t)]
      exact ((hdiffVk.hasDerivAt.const_smul lam).add hV0_diff.hasDerivAt).deriv
    set V0k1 := blockV0 (Matrix.trace (F (k + 1) t)) (H (k + 1) t) (G (k + 1) t) (F (k + 1) t)
    set U := matrixU lam (r t) (p t) (q t)
    have hsplit : Complex.I • (lam • deriv (fun τ ↦ laxVk p q H G F k lam τ) t +
          blockV0 (Matrix.trace (deriv (F (k + 1)) t))
            (deriv (H (k + 1)) t) (deriv (G (k + 1)) t) (deriv (F (k + 1)) t)) +
        (U * (lam • laxVk p q H G F k lam t + V0k1) -
          (lam • laxVk p q H G F k lam t + V0k1) * U) =
        lam • (Complex.I • deriv (fun τ ↦ laxVk p q H G F k lam τ) t +
          (U * laxVk p q H G F k lam t - laxVk p q H G F k lam t * U)) +
        (Complex.I • blockV0 (Matrix.trace (deriv (F (k + 1)) t))
          (deriv (H (k + 1)) t) (deriv (G (k + 1)) t) (deriv (F (k + 1)) t) +
          (U * V0k1 - V0k1 * U)) := by
      simp only [smul_add, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      rw [smul_comm Complex.I lam]
      abel
    rw [hderivVk1, laxVk_succ, hsplit, ih.2]
    have hUV0 : U * V0k1 - V0k1 * U =
        (-lam) • (matrixJ * V0k1 - V0k1 * matrixJ) +
        (matrixQ (p t) (q t) * V0k1 - V0k1 * matrixQ (p t) (q t)) +
        r t • (matrixJ * V0k1 - V0k1 * matrixJ) := by
      dsimp [U]
      rw [matrixU_def, matrixU0_def]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      abel
    rw [hUV0, commutator_matrixJ_blockV0, commutator_matrixQ_blockV0]
    have hcancel_lam : lam • blockV0 0 (H (k + 1) t) (-G (k + 1) t) 0 +
        (-lam) • blockV0 0 (H (k + 1) t) (-G (k + 1) t) 0 = 0 := by
      rw [← add_smul, add_neg_cancel, zero_smul]
    have hreassoc : lam • blockV0 0 (H (k + 1) t) (-G (k + 1) t) 0 +
        (Complex.I • blockV0 (Matrix.trace (deriv (F (k + 1)) t))
          (deriv (H (k + 1)) t) (deriv (G (k + 1)) t) (deriv (F (k + 1)) t) +
          ((-lam) • blockV0 0 (H (k + 1) t) (-G (k + 1) t) 0 +
            blockV0 (-(dotProduct (p t) (G (k + 1) t) + dotProduct (H (k + 1) t) (q t)))
              (((F (k + 1) t)ᵀ + Matrix.trace (F (k + 1) t) • 1) *ᵥ p t)
              ((F (k + 1) t + Matrix.trace (F (k + 1) t) • 1) *ᵥ q t)
              (-(Matrix.vecMulVec (G (k + 1) t) (p t) +
                Matrix.vecMulVec (q t) (H (k + 1) t))) +
            r t • blockV0 0 (H (k + 1) t) (-G (k + 1) t) 0)) =
        Complex.I • blockV0 (Matrix.trace (deriv (F (k + 1)) t))
          (deriv (H (k + 1)) t) (deriv (G (k + 1)) t) (deriv (F (k + 1)) t) +
          blockV0 (-(dotProduct (p t) (G (k + 1) t) + dotProduct (H (k + 1) t) (q t)))
            (((F (k + 1) t)ᵀ + Matrix.trace (F (k + 1) t) • 1) *ᵥ p t)
            ((F (k + 1) t + Matrix.trace (F (k + 1) t) • 1) *ᵥ q t)
            (-(Matrix.vecMulVec (G (k + 1) t) (p t) +
              Matrix.vecMulVec (q t) (H (k + 1) t))) +
          r t • blockV0 0 (H (k + 1) t) (-G (k + 1) t) 0 := by
      calc _ = (lam • blockV0 0 (H (k + 1) t) (-G (k + 1) t) 0 +
            (-lam) • blockV0 0 (H (k + 1) t) (-G (k + 1) t) 0) +
          (Complex.I • blockV0 (Matrix.trace (deriv (F (k + 1)) t))
            (deriv (H (k + 1)) t) (deriv (G (k + 1)) t) (deriv (F (k + 1)) t) +
            blockV0 (-(dotProduct (p t) (G (k + 1) t) + dotProduct (H (k + 1) t) (q t)))
              (((F (k + 1) t)ᵀ + Matrix.trace (F (k + 1) t) • 1) *ᵥ p t)
              ((F (k + 1) t + Matrix.trace (F (k + 1) t) • 1) *ᵥ q t)
              (-(Matrix.vecMulVec (G (k + 1) t) (p t) +
                Matrix.vecMulVec (q t) (H (k + 1) t))) +
            r t • blockV0 0 (H (k + 1) t) (-G (k + 1) t) 0) := by abel
        _ = _ := by rw [hcancel_lam, zero_add]
    rw [hreassoc, blockV0_smul, blockV0_smul, blockV0_add, blockV0_add]
    have hf_eq := hrec.f_deriv (k + 1) hk1 t
    have htr_eq : Complex.I * Matrix.trace (deriv (F (k + 1)) t) =
        dotProduct (p t) (G (k + 1) t) + dotProduct (H (k + 1) t) (q t) := by
      calc Complex.I * Matrix.trace (deriv (F (k + 1)) t)
          = Matrix.trace (Complex.I • deriv (F (k + 1)) t) := by
            rw [Matrix.trace_smul, smul_eq_mul]
        _ = Matrix.trace (Matrix.vecMulVec (G (k + 1) t) (p t) +
              Matrix.vecMulVec (q t) (H (k + 1) t)) := by rw [hf_eq]
        _ = dotProduct (p t) (G (k + 1) t) + dotProduct (H (k + 1) t) (q t) := by
            simp [Matrix.trace_add, Matrix.trace_vecMulVec, dotProduct_comm]
    have hF_slot : Complex.I • deriv (F (k + 1)) t +
        -(Matrix.vecMulVec (G (k + 1) t) (p t) + Matrix.vecMulVec (q t) (H (k + 1) t)) +
        0 = 0 := by rw [hf_eq]; abel
    have hH_slot : Complex.I • deriv (H (k + 1)) t +
        ((F (k + 1) t)ᵀ + Matrix.trace (F (k + 1) t) • 1) *ᵥ p t +
        r t • H (k + 1) t = H (k + 2) t := by rw [hrec.h_succ (k + 1) hk1 t]; abel
    have hG_slot : Complex.I • deriv (G (k + 1)) t +
        (F (k + 1) t + Matrix.trace (F (k + 1) t) • 1) *ᵥ q t +
        r t • -G (k + 1) t = -G (k + 2) t := by
      rw [hrec.g_succ (k + 1) hk1 t]
      simp only [neg_smul, smul_neg, sub_eq_add_neg, neg_add_rev, neg_neg]
      abel
    have hFf_slot : Complex.I * Matrix.trace (deriv (F (k + 1)) t) +
        -(dotProduct (p t) (G (k + 1) t) + dotProduct (H (k + 1) t) (q t)) +
        r t * 0 = 0 := by rw [htr_eq]; ring
    simp only [smul_zero]
    rw [hFf_slot, hH_slot, hG_slot, hF_slot]

/-- Compatibility of the linear Lax system `i \partial_t \Psi + U \Psi = 0` and
`i \partial_z \Psi + W_k \Psi = 0` on any $C^2$ vector eigenfunction `\Psi`: the zero-curvature
commutator annihilates `\Psi(t, z)`. -/
theorem lax_pair_compatibility_on_psi
    {p q : ℝ → ℝ → Fin 2 → ℂ} {r rk : ℝ → ℝ → ℂ}
    {H G : ℝ → ℕ → ℝ → Fin 2 → ℂ} {F : ℝ → ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {Ψ : ℝ → ℝ → Fin 3 → ℂ}
    (hrec : ∀ z, IsLaxRecurrence (fun t ↦ p t z) (fun t ↦ q t z) (fun t ↦ r t z)
      (H z) (G z) (F z))
    (k : ℕ) (lam : ℂ) (t z : ℝ)
    (hrk_t : DifferentiableAt ℝ (fun τ ↦ rk τ z) t)
    (hp_z : DifferentiableAt ℝ (fun ζ ↦ p t ζ) z)
    (hq_z : DifferentiableAt ℝ (fun ζ ↦ q t ζ) z)
    (hr_z : DifferentiableAt ℝ (fun ζ ↦ r t ζ) z)
    (hΨ : ContDiff ℝ 2 (Function.uncurry Ψ))
    (hlax1 : ∀ ζ, Complex.I • dt Ψ t ζ +
      matrixU lam (r t ζ) (p t ζ) (q t ζ) *ᵥ Ψ t ζ = 0)
    (hlax2 : ∀ τ, Complex.I • dz Ψ τ z +
      laxWk (fun τ' ↦ p τ' z) (fun τ' ↦ q τ' z)
        (fun τ' ↦ rk τ' z) (H z) (G z) (F z) k lam τ *ᵥ Ψ τ z = 0) :
    zeroCurvature p q r rk H G F k lam t z *ᵥ Ψ t z = 0 := by
  rw [zeroCurvature_def]
  set W : ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun τ ↦
    laxWk (fun τ' ↦ p τ' z) (fun τ' ↦ q τ' z) (fun τ' ↦ rk τ' z) (H z) (G z) (F z) k lam τ
  set U : ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun ζ ↦ matrixU lam (r t ζ) (p t ζ) (q t ζ)
  have hVk := (laxVk_t_evolution (hrec z) k lam t).1
  have hW_diff : DifferentiableAt ℝ W t := by
    have hW_fn : W = fun τ ↦
        laxVk (fun τ' ↦ p τ' z) (fun τ' ↦ q τ' z) (H z) (G z) (F z) k lam τ +
          rk τ z • matrixJ :=
      funext fun τ ↦ laxWk_def _ _ _ _ _ _ k lam τ
    rw [hW_fn]
    exact hVk.add (hrk_t.smul_const matrixJ)
  have hU_diff : DifferentiableAt ℝ U z := by
    have hU_fn : U = fun ζ ↦ (-lam) • matrixJ + matrixQ (p t ζ) (q t ζ) + r t ζ • matrixJ := by
      funext ζ; dsimp [U]; rw [matrixU_def, matrixU0_def]
    rw [hU_fn]
    exact ((differentiableAt_matrixQ_apply hp_z hq_z).const_add _).add (hr_z.smul_const matrixJ)
  have hΨ_t_diff : DifferentiableAt ℝ (fun τ ↦ Ψ τ z) t :=
    ((contDiff_t_of_uncurry (n := 2) hΨ z).differentiable (by norm_num)) t
  have hΨ_z_diff : DifferentiableAt ℝ (fun ζ ↦ Ψ t ζ) z :=
    ((contDiff_z_of_uncurry (n := 2) hΨ t).differentiable (by norm_num)) z
  have hdzΨ_t_diff : DifferentiableAt ℝ (fun τ ↦ dz Ψ τ z) t :=
    differentiable_dz_t_of_contDiff hΨ z t
  have hdtΨ_z_diff : DifferentiableAt ℝ (fun ζ ↦ dt Ψ t ζ) z :=
    differentiable_dt_z_of_contDiff hΨ t z
  have hd_lax2 : HasDerivAt (fun τ ↦ Complex.I • dz Ψ τ z + W τ *ᵥ Ψ τ z)
      (Complex.I • dt (dz Ψ) t z + (deriv W t *ᵥ Ψ t z + W t *ᵥ dt Ψ t z)) t := by
    rw [dt_def (dz Ψ) t z, dt_def Ψ t z]
    exact (hdzΨ_t_diff.hasDerivAt.const_smul Complex.I).add
      ((mulVec3CLM.hasFDerivAt.comp_hasDerivAt t hW_diff.hasDerivAt).clm_apply
        hΨ_t_diff.hasDerivAt)
  have hd_lax1 : HasDerivAt (fun ζ ↦ Complex.I • dt Ψ t ζ + U ζ *ᵥ Ψ t ζ)
      (Complex.I • dz (dt Ψ) t z + (deriv U z *ᵥ Ψ t z + U z *ᵥ dz Ψ t z)) z := by
    rw [dz_def (dt Ψ) t z, dz_def Ψ t z]
    exact (hdtΨ_z_diff.hasDerivAt.const_smul Complex.I).add
      ((mulVec3CLM.hasFDerivAt.comp_hasDerivAt z hU_diff.hasDerivAt).clm_apply
        hΨ_z_diff.hasDerivAt)
  have h_eq2 : Complex.I • dt (dz Ψ) t z + (deriv W t *ᵥ Ψ t z + W t *ᵥ dt Ψ t z) = 0 := by
    have hzero : (fun τ ↦ Complex.I • dz Ψ τ z + W τ *ᵥ Ψ τ z) = fun _ ↦ 0 := funext hlax2
    have hd0 : HasDerivAt (fun τ ↦ Complex.I • dz Ψ τ z + W τ *ᵥ Ψ τ z) 0 t := by
      rw [hzero]; exact hasDerivAt_const t 0
    exact hd_lax2.unique hd0
  have h_eq1 : Complex.I • dz (dt Ψ) t z + (deriv U z *ᵥ Ψ t z + U z *ᵥ dz Ψ t z) = 0 := by
    have hzero : (fun ζ ↦ Complex.I • dt Ψ t ζ + U ζ *ᵥ Ψ t ζ) = fun _ ↦ 0 := funext hlax1
    have hd0 : HasDerivAt (fun ζ ↦ Complex.I • dt Ψ t ζ + U ζ *ᵥ Ψ t ζ) 0 z := by
      rw [hzero]; exact hasDerivAt_const z 0
    exact hd_lax1.unique hd0
  have hdtΨ : dt Ψ t z = Complex.I • (U z *ᵥ Ψ t z) := by
    have h := congr_arg (fun v ↦ (-Complex.I) • v) (hlax1 z)
    simp only [smul_add, smul_smul, smul_zero] at h
    have h1 : (-Complex.I * Complex.I) = 1 := by simp
    rw [h1, one_smul] at h
    exact eq_of_sub_eq_zero (by simpa [neg_smul, sub_eq_add_neg] using h)
  have hdzΨ : dz Ψ t z = Complex.I • (W t *ᵥ Ψ t z) := by
    have h := congr_arg (fun v ↦ (-Complex.I) • v) (hlax2 t)
    simp only [smul_add, smul_smul, smul_zero] at h
    have h1 : (-Complex.I * Complex.I) = 1 := by simp
    rw [h1, one_smul] at h
    exact eq_of_sub_eq_zero (by simpa [neg_smul, sub_eq_add_neg] using h)
  rw [dt_dz_eq_dz_dt hΨ t z, hdtΨ] at h_eq2
  rw [hdzΨ] at h_eq1
  have hdiff_eq := congr_arg (fun v ↦ Complex.I • v) (congr_arg₂ (· - ·) h_eq2 h_eq1)
  simp only [sub_zero, smul_zero] at hdiff_eq
  change (Complex.I • deriv W t - Complex.I • deriv U z + U z * W t - W t * U z) *ᵥ Ψ t z = 0
  rw [← hdiff_eq]
  ext i
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination
    -(((W t * U z) *ᵥ Ψ t z) i - ((U z * W t) *ᵥ Ψ t z) i) * Complex.I_sq

/-- Block form of the zero-curvature matrix `i \partial_t W_k - i \partial_z U + U W_k - W_k U`
under the Lax recurrence. -/
theorem zeroCurvature_eq_blockV0
    {p q : ℝ → ℝ → Fin 2 → ℂ} {r rk : ℝ → ℝ → ℂ}
    {H G : ℝ → ℕ → ℝ → Fin 2 → ℂ} {F : ℝ → ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hrec : ∀ z, IsLaxRecurrence (fun t ↦ p t z) (fun t ↦ q t z) (fun t ↦ r t z)
      (H z) (G z) (F z))
    (k : ℕ) (lam : ℂ) (t z : ℝ)
    (hrk_t : DifferentiableAt ℝ (fun τ ↦ rk τ z) t)
    (hp_z : DifferentiableAt ℝ (fun ζ ↦ p t ζ) z)
    (hq_z : DifferentiableAt ℝ (fun ζ ↦ q t ζ) z)
    (hr_z : DifferentiableAt ℝ (fun ζ ↦ r t ζ) z) :
    zeroCurvature p q r rk H G F k lam t z =
      blockV0
        ((2 / 3 : ℂ) * Complex.I * (dz r t z - dt rk t z))
        (-(Complex.I • dz p t z - (H z (k + 1) t - rk t z • p t z)))
        (Complex.I • dz q t z - (G z (k + 1) t + rk t z • q t z))
        ((Complex.I * (dz r t z - dt rk t z)) •
          ((1 / 3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  rw [zeroCurvature_def]
  have hVk := laxVk_t_evolution (hrec z) k lam t
  have hWk_fn : (fun τ ↦ laxWk (fun τ' ↦ p τ' z) (fun τ' ↦ q τ' z)
      (fun τ' ↦ rk τ' z) (H z) (G z) (F z) k lam τ) =
      fun τ ↦ laxVk (fun τ' ↦ p τ' z) (fun τ' ↦ q τ' z) (H z) (G z) (F z) k lam τ +
        rk τ z • matrixJ :=
    funext fun τ ↦ laxWk_def _ _ _ _ _ _ k lam τ
  have hWk_deriv : deriv (fun τ ↦ laxWk (fun τ' ↦ p τ' z) (fun τ' ↦ q τ' z)
      (fun τ' ↦ rk τ' z) (H z) (G z) (F z) k lam τ) t =
      deriv (fun τ ↦ laxVk (fun τ' ↦ p τ' z) (fun τ' ↦ q τ' z)
        (H z) (G z) (F z) k lam τ) t + dt rk t z • matrixJ := by
    rw [hWk_fn, dt_def]
    exact (hVk.1.hasDerivAt.add (hrk_t.hasDerivAt.smul_const matrixJ)).deriv
  have hU_fn : (fun ζ ↦ matrixU lam (r t ζ) (p t ζ) (q t ζ)) =
      fun ζ ↦ (-lam) • matrixJ + matrixQ (p t ζ) (q t ζ) + r t ζ • matrixJ := by
    funext ζ; rw [matrixU_def, matrixU0_def]
  have hU_deriv : deriv (fun ζ ↦ matrixU lam (r t ζ) (p t ζ) (q t ζ)) z =
      matrixQ (dz p t z) (dz q t z) + dz r t z • matrixJ := by
    have hdiffQ := differentiableAt_matrixQ_apply hp_z hq_z
    rw [hU_fn, dz_def, dz_def, dz_def, ← deriv_matrixQ_apply hp_z hq_z]
    exact ((hdiffQ.hasDerivAt.const_add ((-lam) • matrixJ)).add
      (hr_z.hasDerivAt.smul_const matrixJ)).deriv
  set Vk := laxVk (fun τ' ↦ p τ' z) (fun τ' ↦ q τ' z) (H z) (G z) (F z) k lam t
  set U := matrixU lam (r t z) (p t z) (q t z)
  have hcomm_W : U * (Vk + rk t z • matrixJ) - (Vk + rk t z • matrixJ) * U =
      (U * Vk - Vk * U) - rk t z • (matrixJ * matrixQ (p t z) (q t z) -
        matrixQ (p t z) (q t z) * matrixJ) := by
    dsimp [U]
    rw [matrixU_def, matrixU0_def]
    ext ⟨i, hi⟩ ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, matrixJ_apply, matrixQ_apply,
        fin3_cases_one, fin3_cases_two] <;> ring
  rw [hWk_deriv, hU_deriv, laxWk_def, add_sub_assoc, hcomm_W]
  have hJQ : matrixJ * matrixQ (p t z) (q t z) - matrixQ (p t z) (q t z) * matrixJ =
      blockV0 0 (p t z) (q t z) 0 := by
    rw [matrixQ_eq_blockV0, commutator_matrixJ_blockV0, neg_neg]
  rw [hJQ]
  have hreassoc : Complex.I • (deriv (fun τ ↦ laxVk (fun τ' ↦ p τ' z) (fun τ' ↦ q τ' z)
        (H z) (G z) (F z) k lam τ) t + dt rk t z • matrixJ) -
      Complex.I • (matrixQ (dz p t z) (dz q t z) + dz r t z • matrixJ) +
      ((U * Vk - Vk * U) - rk t z • blockV0 0 (p t z) (q t z) 0) =
      (Complex.I • deriv (fun τ ↦ laxVk (fun τ' ↦ p τ' z) (fun τ' ↦ q τ' z)
        (H z) (G z) (F z) k lam τ) t + (U * Vk - Vk * U)) -
      Complex.I • matrixQ (dz p t z) (dz q t z) -
      rk t z • blockV0 0 (p t z) (q t z) 0 -
      (Complex.I * (dz r t z - dt rk t z)) • matrixJ := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hreassoc, hVk.2, matrixQ_eq_blockV0, matrixJ_eq_blockV0]
  simp only [blockV0_smul, sub_eq_add_neg, blockV0_neg, blockV0_add]
  congr 1
  · ring
  · ext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · ext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · ext ⟨i, hi⟩ ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;> simp <;> ring

/-- Equivalence between the Lax-pair zero-curvature condition and `IsHierarchyEquation`. -/
theorem zeroCurvature_eq_zero_iff_isHierarchyEquation
    {p q : ℝ → ℝ → Fin 2 → ℂ} {r rk : ℝ → ℝ → ℂ}
    {H G : ℝ → ℕ → ℝ → Fin 2 → ℂ} {F : ℝ → ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hrec : ∀ z, IsLaxRecurrence (fun t ↦ p t z) (fun t ↦ q t z) (fun t ↦ r t z)
      (H z) (G z) (F z))
    (hpq_z : ∀ t, Differentiable ℝ (fun z ↦ p t z) ∧ Differentiable ℝ (fun z ↦ q t z))
    (hrrk_t : ∀ z, Differentiable ℝ (fun t ↦ r t z) ∧ Differentiable ℝ (fun t ↦ rk t z))
    (hrrk_z : ∀ t, Differentiable ℝ (fun z ↦ r t z) ∧ Differentiable ℝ (fun z ↦ rk t z))
    (k : ℕ) :
    (∀ lam t z, zeroCurvature p q r rk H G F k lam t z = 0) ↔
      IsHierarchyEquation p q r rk H G k := by
  rw [isHierarchyEquation_def]
  have hpq_t : ∀ z, Differentiable ℝ (fun t ↦ p t z) ∧ Differentiable ℝ (fun t ↦ q t z) :=
    fun z ↦ ⟨(hrec z).diff_p, (hrec z).diff_q⟩
  constructor
  · intro hzc
    refine ⟨hpq_t, hpq_z, hrrk_t, hrrk_z, fun t z ↦ ?_⟩
    have h0 := hzc 0 t z
    rw [zeroCurvature_eq_blockV0 hrec k 0 t z ((hrrk_t z).2 t)
      ((hpq_z t).1 z) ((hpq_z t).2 z) ((hrrk_z t).1 z), blockV0_eq_zero_iff] at h0
    obtain ⟨hFf, hH, hG, _⟩ := h0
    have hmul : ((2 / 3 : ℂ) * Complex.I) * (dz r t z - dt rk t z) = 0 := by
      simpa [mul_assoc] using hFf
    have hne : (2 / 3 : ℂ) * Complex.I ≠ 0 := by norm_num [Complex.I_ne_zero]
    exact ⟨sub_eq_zero.mp (neg_eq_zero.mp hH), sub_eq_zero.mp hG,
      sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)⟩
  · rintro ⟨_, _, _, _, hpde⟩ lam t z
    obtain ⟨hp_eq, hq_eq, hr_eq⟩ := hpde t z
    rw [zeroCurvature_eq_blockV0 hrec k lam t z ((hrrk_t z).2 t)
      ((hpq_z t).1 z) ((hpq_z t).2 z) ((hrrk_z t).1 z),
      sub_eq_zero.mpr hr_eq, sub_eq_zero.mpr hp_eq, sub_eq_zero.mpr hq_eq]
    simp only [mul_zero, neg_zero, zero_smul]
    exact (blockV0_eq_zero_iff 0 0 0 0).mpr ⟨rfl, rfl, rfl, rfl⟩

/-- Explicit construction of a $C^2$ potential `\phi` satisfying `\partial_t \phi = r` and
`\partial_z \phi = r_k` from the compatibility equation `\partial_z r = \partial_t r_k`. -/
theorem exists_potential_of_dz_eq_dt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r rk : ℝ → ℝ → E}
    (hr : ContDiff ℝ 2 (Function.uncurry r))
    (hrk : ContDiff ℝ 2 (Function.uncurry rk))
    (hcompat : ∀ t z, dz r t z = dt rk t z) :
    let φ : ℝ → ℝ → E := fun t z ↦
      (∫ τ in (0 : ℝ)..t, r τ z) + (∫ ζ in (0 : ℝ)..z, rk 0 ζ)
    ContDiff ℝ 2 (Function.uncurry φ) ∧
      ∀ t z, dt φ t z = r t z ∧ dz φ t z = rk t z := by
  intro φ
  have h_uncurr : Function.uncurry φ = fun p : ℝ × ℝ ↦
      p.1 • (∫ s in (0 : ℝ)..1, r (p.1 * s) p.2) +
      p.2 • (∫ s in (0 : ℝ)..1, rk 0 (p.2 * s)) := by
    funext ⟨t, z⟩
    simp only [Function.uncurry_apply_pair, φ]
    congr 1
    · have h := (intervalIntegral.smul_integral_comp_mul_left
        (a := (0 : ℝ)) (b := (1 : ℝ)) (fun τ ↦ r τ z) t).symm
      simpa only [mul_zero, mul_one] using h
    · have h := (intervalIntegral.smul_integral_comp_mul_left
        (a := (0 : ℝ)) (b := (1 : ℝ)) (fun ζ ↦ rk 0 ζ) z).symm
      simpa only [mul_zero, mul_one] using h
  have hφ_cd : ContDiff ℝ 2 (Function.uncurry φ) := by
    rw [h_uncurr]
    have h1_arg : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ ↦ r (q.1.1 * q.2) q.1.2) :=
      hr.comp ((contDiff_fst.fst.mul contDiff_snd).prodMk contDiff_fst.snd)
    have h1 := contDiff_fst.smul
      (h1_arg.parametric_intervalIntegral
        (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := (1 : ℝ)))
    have h2_arg : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ ↦ rk 0 (q.1.2 * q.2)) :=
      hrk.comp (contDiff_const.prodMk (contDiff_fst.snd.mul contDiff_snd))
    have h2 := contDiff_snd.smul
      (h2_arg.parametric_intervalIntegral
        (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := (1 : ℝ)))
    exact h1.add h2
  refine ⟨hφ_cd, fun t z ↦ ⟨?_, ?_⟩⟩
  · rw [dt_def]
    have hr_cont : Continuous (fun τ ↦ r τ z) := (contDiff_t_of_uncurry (n := 2) hr z).continuous
    have hderiv1 : HasDerivAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, r u z) (r t z) t :=
      intervalIntegral.integral_hasDerivAt_right (hr_cont.intervalIntegrable 0 t)
        (hr_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t)) hr_cont.continuousAt
    have hderiv2 : HasDerivAt (fun _ : ℝ ↦ ∫ ζ in (0 : ℝ)..z, rk 0 ζ) 0 t :=
      hasDerivAt_const t _
    exact (hderiv1.add hderiv2).deriv.trans (add_zero _)
  · rw [dz_def]
    have hF_meas : ∀ᶠ ζ in nhds z,
        MeasureTheory.AEStronglyMeasurable (fun τ ↦ r τ ζ)
          (MeasureTheory.volume.restrict (Set.uIoc 0 t)) :=
      Filter.Eventually.of_forall fun ζ ↦
        (contDiff_t_of_uncurry (n := 2) hr ζ).continuous.aestronglyMeasurable
    have hF_int : IntervalIntegrable (fun τ ↦ r τ z) MeasureTheory.volume 0 t :=
      (contDiff_t_of_uncurry (n := 2) hr z).continuous.intervalIntegrable 0 t
    have hF'_meas : MeasureTheory.AEStronglyMeasurable (fun τ ↦ dz r τ z)
        (MeasureTheory.volume.restrict (Set.uIoc 0 t)) :=
      (differentiable_dz_t_of_contDiff hr z).continuous.aestronglyMeasurable
    have hdz_cont : Continuous (fun p : ℝ × ℝ ↦ dz r p.1 p.2) := by
      have hfd : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry r)) :=
        hr.fderiv_right (by norm_num)
      have hev : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry r) p (0, 1)) :=
        hfd.clm_apply contDiff_const
      have heq : (fun p : ℝ × ℝ ↦ dz r p.1 p.2) =
          fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry r) p (0, 1) :=
        funext fun ⟨τ, ζ⟩ ↦ dz_eq_fderiv_uncurry (hr.differentiable (by norm_num)) τ ζ
      rw [heq]
      exact hev.continuous
    obtain ⟨C, hC⟩ := (isCompact_uIcc.prod (isCompact_closedBall z 1)).exists_bound_of_continuousOn
      hdz_cont.continuousOn
    have h_bound : ∀ᵐ τ ∂MeasureTheory.volume,
        τ ∈ Set.uIoc 0 t → ∀ ζ ∈ Metric.ball z 1, ‖dz r τ ζ‖ ≤ C :=
      Filter.Eventually.of_forall fun τ hτ ζ hζ ↦
        hC (τ, ζ) ⟨Set.uIoc_subset_uIcc hτ, Metric.ball_subset_closedBall hζ⟩
    have h_diff : ∀ᵐ τ ∂MeasureTheory.volume,
        τ ∈ Set.uIoc 0 t → ∀ ζ ∈ Metric.ball z 1, HasDerivAt (fun u ↦ r τ u) (dz r τ ζ) ζ := by
      refine Filter.Eventually.of_forall fun τ _ ζ _ ↦ ?_
      rw [dz_def]
      exact (((contDiff_z_of_uncurry (n := 2) hr τ).differentiable (by norm_num)) ζ).hasDerivAt
    have hderiv1 : HasDerivAt (fun ζ ↦ ∫ τ in (0 : ℝ)..t, r τ ζ)
        (∫ τ in (0 : ℝ)..t, dz r τ z) z :=
      (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Metric.ball_mem_nhds z zero_lt_one) hF_meas hF_int hF'_meas
        h_bound (intervalIntegrable_const (μ := MeasureTheory.volume)) h_diff).2
    have hftc : ∫ τ in (0 : ℝ)..t, dz r τ z = rk t z - rk 0 z := by
      rw [intervalIntegral.integral_congr fun τ _ ↦ hcompat τ z]
      have hrk_t := contDiff_t_of_uncurry (n := 2) hrk z
      have hderiv_rk : ∀ τ ∈ Set.uIcc 0 t, HasDerivAt (fun s ↦ rk s z) (dt rk τ z) τ := by
        intro τ _; rw [dt_def]; exact ((hrk_t.differentiable (by norm_num)) τ).hasDerivAt
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_rk
        ((differentiable_dt_t_of_contDiff hrk z).continuous.intervalIntegrable 0 t)
    have hrk0_cont : Continuous (fun u ↦ rk 0 u) :=
      (contDiff_z_of_uncurry (n := 2) hrk 0).continuous
    have hderiv2 : HasDerivAt (fun ζ ↦ ∫ u in (0 : ℝ)..ζ, rk 0 u) (rk 0 z) z :=
      intervalIntegral.integral_hasDerivAt_right (hrk0_cont.intervalIntegrable 0 z)
        (hrk0_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds z)) hrk0_cont.continuousAt
    rw [hftc] at hderiv1
    exact (hderiv1.add hderiv2).deriv.trans (sub_add_cancel _ _)

end Papers.arxiv_2211_12895
