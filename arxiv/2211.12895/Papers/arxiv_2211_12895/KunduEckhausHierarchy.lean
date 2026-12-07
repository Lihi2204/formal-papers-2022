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

public import Papers.arxiv_2211_12895.Hierarchy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Vector Kundu–Eckhaus Hierarchy, Conservation Laws, and Manakov Reduction

Derives the explicit PDE forms of the first two evolutionary systems (`k = 1` vector derivative
nonlinear Schrödinger system and `k = 2` vector modified Korteweg–de Vries system), the matrix
and trace conservation laws `\partial_z F_1 = \partial_t F_{k+1}` and
`\partial_z (\mathrm{Tr}\, F_1) = \partial_t (\mathrm{Tr}\, F_{k+1})`, existence of conservation
potentials `\Phi` and `\widetilde{\phi}`, the Kundu–Eckhaus hierarchy specialization
`r = \alpha \mathrm{Tr}\, F_1`, `r_k = \alpha \mathrm{Tr}\, F_{k+1}`, and the diagonal
Kundu–Eckhaus and Manakov reductions for `arXiv:2211.12895v2` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.12895».isHierarchyEquation_one_iff` and
  `Papers.«arxiv-2211.12895».isHierarchyEquation_two_iff`: explicit PDE forms of the `k = 1`
  and `k = 2` evolutionary hierarchy systems.
* `Papers.«arxiv-2211.12895».dz_f_one_eq_dt_f_succ`,
  `Papers.«arxiv-2211.12895».dz_trace_f_one_eq_dt_trace_f_succ`, and
  `Papers.«arxiv-2211.12895».exists_conservation_potentials`: conservation laws and $C^2$
  potentials `\Phi` and `\widetilde{\phi}` for `F_1` and `\mathrm{Tr}\, F_1`.
* `Papers.«arxiv-2211.12895».dz_r_eq_dt_rk_of_kunduEckhaus_choice` and
  `Papers.«arxiv-2211.12895».isHierarchyEquation_kunduEckhaus_choice_iff`: automatic satisfaction
  of `\partial_z r = \partial_t r_k` under `r = \alpha \mathrm{Tr}\, F_1`,
  `r_k = \alpha \mathrm{Tr}\, F_{k+1}`.
* `Papers.«arxiv-2211.12895».isKunduEckhausSolution_of_isHierarchyEquation_one` and
  `Papers.«arxiv-2211.12895».isHierarchyEquation_one_kundu_iff`: equivalence of the `k = 1`
  Kundu–Eckhaus specialization with `IsKunduEckhausSolution`.
* `Papers.«arxiv-2211.12895».isKunduEckhausSolution_diagonal_iff`,
  `Papers.«arxiv-2211.12895».isManakovSolution_diagonal_iff`, and
  `Papers.«arxiv-2211.12895».isManakovSolution_isotropic_iff`: diagonal involution reductions of
  the vector Kundu–Eckhaus and Manakov systems.

## Source correspondence

* `manres.tex` (`arXiv:2211.12895v2`):
  * Introduction (`\label{eq.Man}`, lines 162–170): `isManakovSolution_isotropic_iff`.
  * Section 2 (`\label{eq.man}`–`\label{eq.mkdv}`, lines 362–383):
    `isHierarchyEquation_one_iff`, `isHierarchyEquation_two_iff`.
  * Section 2 (lines 384–395): `dz_f_one_eq_dt_f_succ`,
    `dz_trace_f_one_eq_dt_trace_f_succ`, `exists_conservation_potentials`.
  * Section 2 (`\label{eq.r.F}`–`\label{eq.man.new}`, lines 397–422):
    `dz_r_eq_dt_rk_of_kunduEckhaus_choice`, `isHierarchyEquation_kunduEckhaus_choice_iff`,
    `isKunduEckhausSolution_of_isHierarchyEquation_one`, `isHierarchyEquation_one_kundu_iff`,
    `isKunduEckhausSolution_diagonal_iff`, `isManakovSolution_diagonal_iff`.

## Formalization notes

* In `manres.tex` (lines 289 and 378), `\partial_r r` is a
  typographical error for `\partial_t r` (`dt r t z`); `isHierarchyEquation_two_iff` uses the
  corrected derivative `dt r t z`.
-/

public section

namespace Papers.arxiv_2211_12895

open Complex Matrix
open scoped Matrix.Norms.Elementwise

/-! ### Private Fin and calculus helpers -/

private lemma fin2_cases_one {α : Fin 2 → Sort*} (H0 : α 0) (Hs : ∀ i : Fin 1, α i.succ) :
    @Fin.cases 1 α H0 Hs 1 = Hs 0 :=
  rfl

private lemma I_pow_three : Complex.I ^ 3 = -Complex.I := by
  rw [pow_succ, Complex.I_sq]; ring

private lemma hasDerivAt_sq {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ ↦ f τ ^ 2) (2 * f t * f') t := by
  convert hf.pow 2 using 1
  push_cast
  ring

private noncomputable def traceCLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := fun r A ↦ Matrix.trace_smul r A }

private noncomputable def dotProductCLM : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ dotProduct u v
          map_add' := fun v₁ v₂ ↦ dotProduct_add u v₁ v₂
          map_smul' := fun r v ↦ dotProduct_smul r u v }
      map_add' := fun u₁ u₂ ↦ by ext v; exact add_dotProduct u₁ u₂ v
      map_smul' := fun r u ↦ by ext v; exact smul_dotProduct r u v }

private lemma deriv_trace_apply {A : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (hA : DifferentiableAt ℝ A t) :
    deriv (fun τ ↦ Matrix.trace (A τ)) t = Matrix.trace (deriv A t) :=
  (traceCLM.hasFDerivAt.comp_hasDerivAt t hA.hasDerivAt).deriv

private lemma hasDerivAt_vecMulVec {u v : ℝ → Fin 2 → ℂ} {u' v' : Fin 2 → ℂ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun τ ↦ Matrix.vecMulVec (u τ) (v τ))
      (Matrix.vecMulVec u' (v t) + Matrix.vecMulVec (u t) v') t := by
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  convert (hasDerivAt_pi.mp hu i).smul (hasDerivAt_pi.mp hv j) using 1
  · rfl
  · simp only [Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    ring

private lemma deriv_vecMulVec_apply {u v : ℝ → Fin 2 → ℂ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    deriv (fun τ ↦ Matrix.vecMulVec (u τ) (v τ)) t =
      Matrix.vecMulVec (deriv u t) (v t) + Matrix.vecMulVec (u t) (deriv v t) :=
  (hasDerivAt_vecMulVec hu.hasDerivAt hv.hasDerivAt).deriv

private lemma hasDerivAt_dotProduct {u v : ℝ → Fin 2 → ℂ} {u' v' : Fin 2 → ℂ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun τ ↦ dotProduct (u τ) (v τ)) (dotProduct u' (v t) + dotProduct (u t) v') t :=
  (dotProductCLM.hasFDerivAt.comp_hasDerivAt t hu).clm_apply hv

private lemma contDiff_t_of_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} {n : ℕ∞} (hf : ContDiff ℝ n (Function.uncurry f)) (z : ℝ) :
    ContDiff ℝ n (fun t ↦ f t z) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_z_of_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} {n : ℕ∞} (hf : ContDiff ℝ n (Function.uncurry f)) (t : ℝ) :
    ContDiff ℝ n (fun z ↦ f t z) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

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
  have hEq : (fun z ↦ dt f t z) = fun z ↦ fderiv ℝ (Function.uncurry f) (t, z) (1, 0) := by
    funext z
    rw [dt_def]
    have hdiff : DifferentiableAt ℝ (Function.uncurry f) (t, z) :=
      (hf.differentiable (by norm_num)) (t, z)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))).deriv
  rw [hEq]
  exact heval.differentiable one_ne_zero

private lemma differentiable_dtt_t_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : ContDiff ℝ 3 f) :
    Differentiable ℝ (fun t ↦ deriv (fun τ ↦ deriv f τ) t) := by
  have h2 : ContDiff ℝ 2 (deriv f) := hf.deriv'
  have h1 : ContDiff ℝ 1 (deriv (deriv f)) := h2.deriv'
  exact h1.differentiable one_ne_zero

/-! ### Explicit PDE forms of the `k = 1` and `k = 2` hierarchy systems -/

private lemma lax_h_two_eq {p q : ℝ → ℝ → Fin 2 → ℂ} {r : ℝ → ℝ → ℂ}
    {H G : ℝ → ℕ → ℝ → Fin 2 → ℂ} {F : ℝ → ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hrec : ∀ z, IsLaxRecurrence (fun t ↦ p t z) (fun t ↦ q t z) (fun t ↦ r t z)
      (H z) (G z) (F z))
    (hp_tt : ∀ z, Differentiable ℝ (fun t ↦ dt p t z))
    (hr_t : ∀ z, Differentiable ℝ (fun t ↦ r t z))
    (t z : ℝ) :
    H z 2 t =
      -dtt p t z + (2 * Complex.I * r t z) • dt p t z +
        (2 * dotProduct (p t z) (q t z) + r t z ^ 2 + Complex.I * dt r t z) • p t z := by
  have hz := hrec z
  rw [hz.h_succ 1 le_rfl t]
  have hH1_fn : H z 1 = fun τ ↦ Complex.I • dt p τ z + r τ z • p τ z := by
    funext τ; rw [hz.h_one τ, dt_def]
  have hdH1 : deriv (H z 1) t =
      Complex.I • dtt p t z + (r t z • dt p t z + dt r t z • p t z) := by
    rw [hH1_fn]
    have hd : HasDerivAt (fun τ ↦ Complex.I • dt p τ z + r τ z • p τ z) _ t :=
      ((hp_tt z t).hasDerivAt.const_smul Complex.I).add
        ((hr_t z t).hasDerivAt.smul (hz.diff_p t).hasDerivAt)
    rw [hd.deriv, ← dtt_def p t z, ← dt_def p t z, ← dt_def r t z]
  rw [hdH1, hz.h_one t, hz.f_one t, ← dt_def p t z]
  ext ⟨i, hi⟩
  interval_cases i <;>
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Matrix.trace_vecMulVec,
      Fin.sum_univ_two, ← mul_assoc] <;> ring

private lemma lax_g_two_eq {p q : ℝ → ℝ → Fin 2 → ℂ} {r : ℝ → ℝ → ℂ}
    {H G : ℝ → ℕ → ℝ → Fin 2 → ℂ} {F : ℝ → ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hrec : ∀ z, IsLaxRecurrence (fun t ↦ p t z) (fun t ↦ q t z) (fun t ↦ r t z)
      (H z) (G z) (F z))
    (hq_tt : ∀ z, Differentiable ℝ (fun t ↦ dt q t z))
    (hr_t : ∀ z, Differentiable ℝ (fun t ↦ r t z))
    (t z : ℝ) :
    G z 2 t =
      dtt q t z + (2 * Complex.I * r t z) • dt q t z -
        (2 * dotProduct (p t z) (q t z) + r t z ^ 2 - Complex.I * dt r t z) • q t z := by
  have hz := hrec z
  rw [hz.g_succ 1 le_rfl t]
  have hG1_fn : G z 1 = fun τ ↦ Complex.I • dt q τ z - r τ z • q τ z := by
    funext τ; rw [hz.g_one τ, dt_def]
  have hdG1 : deriv (G z 1) t =
      Complex.I • dtt q t z - (r t z • dt q t z + dt r t z • q t z) := by
    rw [hG1_fn]
    have hd : HasDerivAt (fun τ ↦ Complex.I • dt q τ z - r τ z • q τ z) _ t :=
      ((hq_tt z t).hasDerivAt.const_smul Complex.I).sub
        ((hr_t z t).hasDerivAt.smul (hz.diff_q t).hasDerivAt)
    rw [hd.deriv, ← dtt_def q t z, ← dt_def q t z, ← dt_def r t z]
  rw [hdG1, hz.g_one t, hz.f_one t, ← dt_def q t z]
  ext ⟨i, hi⟩
  interval_cases i <;>
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Matrix.trace_vecMulVec,
      Fin.sum_univ_two] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- Explicit PDE form of the `k = 1` evolutionary hierarchy system (vector derivative nonlinear
Schrödinger system with functional parameters `r` and `r_1`). -/
theorem isHierarchyEquation_one_iff
    {p q : ℝ → ℝ → Fin 2 → ℂ} {r r₁ : ℝ → ℝ → ℂ}
    {H G : ℝ → ℕ → ℝ → Fin 2 → ℂ} {F : ℝ → ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hrec : ∀ z, IsLaxRecurrence (fun t ↦ p t z) (fun t ↦ q t z) (fun t ↦ r t z)
      (H z) (G z) (F z))
    (hpq_tt : ∀ z, Differentiable ℝ (fun t ↦ dt p t z) ∧ Differentiable ℝ (fun t ↦ dt q t z)) :
    IsHierarchyEquation p q r r₁ H G 1 ↔
      (∀ t, Differentiable ℝ (fun z ↦ p t z) ∧ Differentiable ℝ (fun z ↦ q t z)) ∧
      (∀ z, Differentiable ℝ (fun t ↦ r t z) ∧ Differentiable ℝ (fun t ↦ r₁ t z)) ∧
      (∀ t, Differentiable ℝ (fun z ↦ r t z) ∧ Differentiable ℝ (fun z ↦ r₁ t z)) ∧
      (∀ t z,
        Complex.I • dz p t z =
          -dtt p t z + (2 * Complex.I * r t z) • dt p t z +
            (2 * dotProduct (p t z) (q t z) + r t z ^ 2 +
              Complex.I * dt r t z - r₁ t z) • p t z ∧
        Complex.I • dz q t z =
          dtt q t z + (2 * Complex.I * r t z) • dt q t z -
            (2 * dotProduct (p t z) (q t z) + r t z ^ 2 -
              Complex.I * dt r t z - r₁ t z) • q t z ∧
        dz r t z = dt r₁ t z) := by
  rw [isHierarchyEquation_def]
  have hpq_t : ∀ z, Differentiable ℝ (fun t ↦ p t z) ∧ Differentiable ℝ (fun t ↦ q t z) :=
    fun z ↦ ⟨(hrec z).diff_p, (hrec z).diff_q⟩
  constructor
  · rintro ⟨_, hpq_z, hrr_t, hrr_z, hpde⟩
    refine ⟨hpq_z, hrr_t, hrr_z, fun t z ↦ ?_⟩
    obtain ⟨hp_eq, hq_eq, hr_eq⟩ := hpde t z
    rw [lax_h_two_eq hrec (fun z' ↦ (hpq_tt z').1) (fun z' ↦ (hrr_t z').1) t z] at hp_eq
    rw [lax_g_two_eq hrec (fun z' ↦ (hpq_tt z').2) (fun z' ↦ (hrr_t z').1) t z] at hq_eq
    refine ⟨?_, ?_, hr_eq⟩
    · rw [hp_eq]; simp only [sub_smul, add_smul]; abel
    · rw [hq_eq]; simp only [sub_smul, add_smul]; abel
  · rintro ⟨hpq_z, hrr_t, hrr_z, hpde⟩
    refine ⟨hpq_t, hpq_z, hrr_t, hrr_z, fun t z ↦ ?_⟩
    obtain ⟨hp_eq, hq_eq, hr_eq⟩ := hpde t z
    rw [lax_h_two_eq hrec (fun z' ↦ (hpq_tt z').1) (fun z' ↦ (hrr_t z').1) t z,
      lax_g_two_eq hrec (fun z' ↦ (hpq_tt z').2) (fun z' ↦ (hrr_t z').1) t z]
    refine ⟨?_, ?_, hr_eq⟩
    · rw [hp_eq]; simp only [sub_smul, add_smul]; abel
    · rw [hq_eq]; simp only [sub_smul, add_smul]; abel

private lemma lax_h_three_eq {p q : ℝ → ℝ → Fin 2 → ℂ} {r : ℝ → ℝ → ℂ}
    {H G : ℝ → ℕ → ℝ → Fin 2 → ℂ} {F : ℝ → ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hrec : ∀ z, IsLaxRecurrence (fun t ↦ p t z) (fun t ↦ q t z) (fun t ↦ r t z)
      (H z) (G z) (F z))
    (hpq_t : ∀ z, ContDiff ℝ 3 (fun t ↦ p t z) ∧ ContDiff ℝ 3 (fun t ↦ q t z))
    (hr_t : ∀ z, ContDiff ℝ 2 (fun t ↦ r t z))
    (hF2 : ∀ t z, F z 2 t =
      (2 * r t z) • Matrix.vecMulVec (q t z) (p t z) +
        Complex.I • (Matrix.vecMulVec (q t z) (dt p t z) -
          Matrix.vecMulVec (dt q t z) (p t z)))
    (t z : ℝ) :
    H z 3 t =
      -Complex.I • dttt p t z - (3 * r t z) • dtt p t z +
        (3 * Complex.I * (dotProduct (p t z) (q t z) + r t z ^ 2 + Complex.I * dt r t z)) •
          dt p t z +
        (3 * Complex.I * dotProduct (dt p t z) (q t z) + r t z ^ 3 +
          6 * r t z * dotProduct (p t z) (q t z) + 3 * Complex.I * r t z * dt r t z -
          dtt r t z) • p t z := by
  have hz := hrec z
  have hp_cd := (hpq_t z).1
  have hq_cd := (hpq_t z).2
  have hr_cd := hr_t z
  have hp_d := hp_cd.differentiable (by norm_num)
  have hq_d := hq_cd.differentiable (by norm_num)
  have hr_d := hr_cd.differentiable (by norm_num)
  have hp_dt_d : ∀ z', Differentiable ℝ (fun τ ↦ dt p τ z') := by
    intro z'
    have he : (fun τ ↦ dt p τ z') = deriv (fun s ↦ p s z') := funext fun τ ↦ dt_def p τ z'
    have hcd2 : ContDiff ℝ 2 (deriv (fun s ↦ p s z')) := (hpq_t z').1.deriv'
    rw [he]; exact hcd2.differentiable (by norm_num)
  have hr_dt_d : Differentiable ℝ (fun τ ↦ dt r τ z) := by
    have he : (fun τ ↦ dt r τ z) = deriv (fun s ↦ r s z) := funext fun τ ↦ dt_def r τ z
    have hcd1 : ContDiff ℝ 1 (deriv (fun s ↦ r s z)) := hr_cd.deriv'
    rw [he]; exact hcd1.differentiable one_ne_zero
  have hp_dtt_d : Differentiable ℝ (fun τ ↦ dtt p τ z) := by
    have he : (fun τ ↦ dtt p τ z) = fun τ ↦ deriv (fun s ↦ deriv (fun u ↦ p u z) s) τ := by
      funext τ; rw [dtt_def]; congr 1; funext s; exact dt_def p s z
    rw [he]; exact differentiable_dtt_t_of_contDiff hp_cd
  have hH2_fn : H z 2 = fun τ ↦ -dtt p τ z + (2 * Complex.I * r τ z) • dt p τ z +
      (2 * dotProduct (p τ z) (q τ z) + r τ z ^ 2 + Complex.I * dt r τ z) • p τ z :=
    funext fun τ ↦ lax_h_two_eq hrec hp_dt_d
      (fun z' ↦ (hr_t z').differentiable (by norm_num)) τ z
  have hd_pq := hasDerivAt_dotProduct (hp_d t).hasDerivAt (hq_d t).hasDerivAt
  have hd_coeff : HasDerivAt
      (fun τ ↦ 2 * dotProduct (p τ z) (q τ z) + r τ z ^ 2 + Complex.I * dt r τ z)
      (2 * (dotProduct (dt p t z) (q t z) + dotProduct (p t z) (dt q t z)) +
        2 * r t z * dt r t z + Complex.I * dtt r t z) t := by
    rw [dt_def p t z, dt_def q t z, dt_def r t z, dtt_def r t z]
    exact (((hd_pq.const_mul 2).add (hasDerivAt_sq (hr_d t).hasDerivAt)).add
      ((hr_dt_d t).hasDerivAt.const_mul Complex.I))
  have hdH2 : deriv (H z 2) t = -dttt p t z +
      ((2 * Complex.I * r t z) • dtt p t z + (2 * Complex.I * dt r t z) • dt p t z) +
      ((2 * dotProduct (p t z) (q t z) + r t z ^ 2 + Complex.I * dt r t z) • dt p t z +
        (2 * (dotProduct (dt p t z) (q t z) + dotProduct (p t z) (dt q t z)) +
          2 * r t z * dt r t z + Complex.I * dtt r t z) • p t z) := by
    rw [hH2_fn]
    have hd_all : HasDerivAt
        (fun τ ↦ -dtt p τ z + (2 * Complex.I * r τ z) • dt p τ z +
          (2 * dotProduct (p τ z) (q τ z) + r τ z ^ 2 + Complex.I * dt r τ z) • p τ z) _ t :=
      (((hp_dtt_d t).hasDerivAt.neg.add
        (((hr_d t).hasDerivAt.const_mul (2 * Complex.I)).smul (hp_dt_d z t).hasDerivAt)).add
        (hd_coeff.smul (hp_d t).hasDerivAt))
    rw [hd_all.deriv, ← dttt_def p t z, ← dtt_def p t z, ← dt_def r t z, ← dt_def p t z]
  rw [hz.h_succ 2 (by omega) t, hdH2, hH2_fn, hF2 t z]
  ext ⟨i, hi⟩
  interval_cases i <;>
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_vecMulVec, Fin.sum_univ_two, ← mul_assoc] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

private lemma lax_g_three_eq {p q : ℝ → ℝ → Fin 2 → ℂ} {r : ℝ → ℝ → ℂ}
    {H G : ℝ → ℕ → ℝ → Fin 2 → ℂ} {F : ℝ → ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hrec : ∀ z, IsLaxRecurrence (fun t ↦ p t z) (fun t ↦ q t z) (fun t ↦ r t z)
      (H z) (G z) (F z))
    (hpq_t : ∀ z, ContDiff ℝ 3 (fun t ↦ p t z) ∧ ContDiff ℝ 3 (fun t ↦ q t z))
    (hr_t : ∀ z, ContDiff ℝ 2 (fun t ↦ r t z))
    (hF2 : ∀ t z, F z 2 t =
      (2 * r t z) • Matrix.vecMulVec (q t z) (p t z) +
        Complex.I • (Matrix.vecMulVec (q t z) (dt p t z) -
          Matrix.vecMulVec (dt q t z) (p t z)))
    (t z : ℝ) :
    G z 3 t =
      -Complex.I • dttt q t z + (3 * r t z) • dtt q t z +
        (3 * Complex.I * (dotProduct (p t z) (q t z) + r t z ^ 2 - Complex.I * dt r t z)) •
          dt q t z +
        (3 * Complex.I * dotProduct (p t z) (dt q t z) - r t z ^ 3 -
          6 * r t z * dotProduct (p t z) (q t z) + 3 * Complex.I * r t z * dt r t z +
          dtt r t z) • q t z := by
  have hz := hrec z
  have hp_cd := (hpq_t z).1
  have hq_cd := (hpq_t z).2
  have hr_cd := hr_t z
  have hp_d := hp_cd.differentiable (by norm_num)
  have hq_d := hq_cd.differentiable (by norm_num)
  have hr_d := hr_cd.differentiable (by norm_num)
  have hq_dt_d : ∀ z', Differentiable ℝ (fun τ ↦ dt q τ z') := by
    intro z'
    have he : (fun τ ↦ dt q τ z') = deriv (fun s ↦ q s z') := funext fun τ ↦ dt_def q τ z'
    have hcd2 : ContDiff ℝ 2 (deriv (fun s ↦ q s z')) := (hpq_t z').2.deriv'
    rw [he]; exact hcd2.differentiable (by norm_num)
  have hr_dt_d : Differentiable ℝ (fun τ ↦ dt r τ z) := by
    have he : (fun τ ↦ dt r τ z) = deriv (fun s ↦ r s z) := funext fun τ ↦ dt_def r τ z
    have hcd1 : ContDiff ℝ 1 (deriv (fun s ↦ r s z)) := hr_cd.deriv'
    rw [he]; exact hcd1.differentiable one_ne_zero
  have hq_dtt_d : Differentiable ℝ (fun τ ↦ dtt q τ z) := by
    have he : (fun τ ↦ dtt q τ z) = fun τ ↦ deriv (fun s ↦ deriv (fun u ↦ q u z) s) τ := by
      funext τ; rw [dtt_def]; congr 1; funext s; exact dt_def q s z
    rw [he]; exact differentiable_dtt_t_of_contDiff hq_cd
  have hG2_fn : G z 2 = fun τ ↦ dtt q τ z + (2 * Complex.I * r τ z) • dt q τ z -
      (2 * dotProduct (p τ z) (q τ z) + r τ z ^ 2 - Complex.I * dt r τ z) • q τ z :=
    funext fun τ ↦ lax_g_two_eq hrec hq_dt_d
      (fun z' ↦ (hr_t z').differentiable (by norm_num)) τ z
  have hd_pq := hasDerivAt_dotProduct (hp_d t).hasDerivAt (hq_d t).hasDerivAt
  have hd_coeff : HasDerivAt
      (fun τ ↦ 2 * dotProduct (p τ z) (q τ z) + r τ z ^ 2 - Complex.I * dt r τ z)
      (2 * (dotProduct (dt p t z) (q t z) + dotProduct (p t z) (dt q t z)) +
        2 * r t z * dt r t z - Complex.I * dtt r t z) t := by
    rw [dt_def p t z, dt_def q t z, dt_def r t z, dtt_def r t z]
    exact (((hd_pq.const_mul 2).add (hasDerivAt_sq (hr_d t).hasDerivAt)).sub
      ((hr_dt_d t).hasDerivAt.const_mul Complex.I))
  have hdG2 : deriv (G z 2) t = dttt q t z +
      ((2 * Complex.I * r t z) • dtt q t z + (2 * Complex.I * dt r t z) • dt q t z) -
      ((2 * dotProduct (p t z) (q t z) + r t z ^ 2 - Complex.I * dt r t z) • dt q t z +
        (2 * (dotProduct (dt p t z) (q t z) + dotProduct (p t z) (dt q t z)) +
          2 * r t z * dt r t z - Complex.I * dtt r t z) • q t z) := by
    rw [hG2_fn]
    have hd_all : HasDerivAt
        (fun τ ↦ dtt q τ z + (2 * Complex.I * r τ z) • dt q τ z -
          (2 * dotProduct (p τ z) (q τ z) + r τ z ^ 2 - Complex.I * dt r τ z) • q τ z) _ t :=
      (((hq_dtt_d t).hasDerivAt.add
        (((hr_d t).hasDerivAt.const_mul (2 * Complex.I)).smul (hq_dt_d z t).hasDerivAt)).sub
        (hd_coeff.smul (hq_d t).hasDerivAt))
    rw [hd_all.deriv, ← dttt_def q t z, ← dtt_def q t z, ← dt_def r t z, ← dt_def q t z]
  rw [hz.g_succ 2 (by omega) t, hdG2, hG2_fn, hF2 t z]
  ext ⟨i, hi⟩
  interval_cases i <;>
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_vecMulVec, Fin.sum_univ_two, ← mul_assoc] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- Explicit PDE form of the `k = 2` evolutionary hierarchy system (vector modified Korteweg–de
Vries system with functional parameters `r` and `r_2`). -/
theorem isHierarchyEquation_two_iff
    {p q : ℝ → ℝ → Fin 2 → ℂ} {r r₂ : ℝ → ℝ → ℂ}
    {H G : ℝ → ℕ → ℝ → Fin 2 → ℂ} {F : ℝ → ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hrec : ∀ z, IsLaxRecurrence (fun t ↦ p t z) (fun t ↦ q t z) (fun t ↦ r t z)
      (H z) (G z) (F z))
    (hpq_t : ∀ z, ContDiff ℝ 3 (fun t ↦ p t z) ∧ ContDiff ℝ 3 (fun t ↦ q t z))
    (hr_t : ∀ z, ContDiff ℝ 2 (fun t ↦ r t z))
    (hF2 : ∀ t z, F z 2 t =
      (2 * r t z) • Matrix.vecMulVec (q t z) (p t z) +
        Complex.I • (Matrix.vecMulVec (q t z) (dt p t z) -
          Matrix.vecMulVec (dt q t z) (p t z))) :
    IsHierarchyEquation p q r r₂ H G 2 ↔
      (∀ t, Differentiable ℝ (fun z ↦ p t z) ∧ Differentiable ℝ (fun z ↦ q t z)) ∧
      (∀ z, Differentiable ℝ (fun t ↦ r t z) ∧ Differentiable ℝ (fun t ↦ r₂ t z)) ∧
      (∀ t, Differentiable ℝ (fun z ↦ r t z) ∧ Differentiable ℝ (fun z ↦ r₂ t z)) ∧
      (∀ t z,
        let pq := dotProduct (p t z) (q t z)
        let pt := dt p t z
        let ptt := dtt p t z
        let pttt := dttt p t z
        let qt := dt q t z
        let qtt := dtt q t z
        let qttt := dttt q t z
        let rt := dt r t z
        let rtt := dtt r t z
        dz p t z =
          -pttt + (3 * Complex.I * r t z) • ptt +
            (3 * (pq + r t z ^ 2 + Complex.I * rt)) • pt +
            (3 * dotProduct pt (q t z) - Complex.I * r t z ^ 3 -
              6 * Complex.I * r t z * pq + 3 * r t z * rt +
              Complex.I * rtt + Complex.I * r₂ t z) • p t z ∧
        dz q t z =
          -qttt - (3 * Complex.I * r t z) • qtt +
            (3 * (pq + r t z ^ 2 - Complex.I * rt)) • qt +
            (3 * dotProduct (p t z) qt + Complex.I * r t z ^ 3 +
              6 * Complex.I * r t z * pq + 3 * r t z * rt -
              Complex.I * rtt - Complex.I * r₂ t z) • q t z ∧
        dz r t z = dt r₂ t z) := by
  rw [isHierarchyEquation_def]
  have hpq_diff : ∀ z, Differentiable ℝ (fun t ↦ p t z) ∧ Differentiable ℝ (fun t ↦ q t z) :=
    fun z ↦ ⟨(hrec z).diff_p, (hrec z).diff_q⟩
  have h_mulI : ∀ u v : Fin 2 → ℂ, Complex.I • u = v ↔ u = (-Complex.I) • v := by
    intro u v
    constructor
    · intro h
      calc u = (-Complex.I * Complex.I) • u := by simp
        _ = (-Complex.I) • (Complex.I • u) := by rw [smul_smul]
        _ = (-Complex.I) • v := by rw [h]
    · intro h
      calc Complex.I • u = Complex.I • ((-Complex.I) • v) := by rw [h]
        _ = (Complex.I * -Complex.I) • v := by rw [smul_smul]
        _ = v := by simp
  have h_p_rhs : ∀ t z, (-Complex.I) • (H z 3 t - r₂ t z • p t z) =
      -dttt p t z + (3 * Complex.I * r t z) • dtt p t z +
        (3 * (dotProduct (p t z) (q t z) + r t z ^ 2 + Complex.I * dt r t z)) • dt p t z +
        (3 * dotProduct (dt p t z) (q t z) - Complex.I * r t z ^ 3 -
          6 * Complex.I * r t z * dotProduct (p t z) (q t z) + 3 * r t z * dt r t z +
          Complex.I * dtt r t z + Complex.I * r₂ t z) • p t z := by
    intro t z
    rw [lax_h_three_eq hrec hpq_t hr_t hF2 t z]
    ext ⟨i, hi⟩
    interval_cases i <;> simp <;> ring_nf <;> simp only [Complex.I_sq, I_pow_three] <;> ring
  have h_q_rhs : ∀ t z, (-Complex.I) • (G z 3 t + r₂ t z • q t z) =
      -dttt q t z - (3 * Complex.I * r t z) • dtt q t z +
        (3 * (dotProduct (p t z) (q t z) + r t z ^ 2 - Complex.I * dt r t z)) • dt q t z +
        (3 * dotProduct (p t z) (dt q t z) + Complex.I * r t z ^ 3 +
          6 * Complex.I * r t z * dotProduct (p t z) (q t z) + 3 * r t z * dt r t z -
          Complex.I * dtt r t z - Complex.I * r₂ t z) • q t z := by
    intro t z
    rw [lax_g_three_eq hrec hpq_t hr_t hF2 t z]
    ext ⟨i, hi⟩
    interval_cases i <;> simp <;> ring_nf <;> simp only [Complex.I_sq, I_pow_three] <;> ring
  constructor
  · rintro ⟨_, hpq_z, hrr_t, hrr_z, hpde⟩
    refine ⟨hpq_z, hrr_t, hrr_z, fun t z ↦ ?_⟩
    obtain ⟨hp_eq, hq_eq, hr_eq⟩ := hpde t z
    rw [h_mulI, h_p_rhs] at hp_eq
    rw [h_mulI, h_q_rhs] at hq_eq
    exact ⟨hp_eq, hq_eq, hr_eq⟩
  · rintro ⟨hpq_z, hrr_t, hrr_z, hpde⟩
    refine ⟨hpq_diff, hpq_z, hrr_t, hrr_z, fun t z ↦ ?_⟩
    obtain ⟨hp_eq, hq_eq, hr_eq⟩ := hpde t z
    exact ⟨(h_mulI _ _).mpr (hp_eq.trans (h_p_rhs t z).symm),
      (h_mulI _ _).mpr (hq_eq.trans (h_q_rhs t z).symm), hr_eq⟩

/-! ### Matrix and trace conservation laws and potentials -/

private lemma dz_f_one_eq_dt_f_succ_of_evol
    {p q : ℝ → ℝ → Fin 2 → ℂ} {r rk : ℝ → ℝ → ℂ}
    {H G : ℝ → ℕ → ℝ → Fin 2 → ℂ} {F : ℝ → ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {k : ℕ}
    (hrec : ∀ z, IsLaxRecurrence (fun t ↦ p t z) (fun t ↦ q t z) (fun t ↦ r t z)
      (H z) (G z) (F z))
    (t z : ℝ)
    (hp_z : DifferentiableAt ℝ (fun ζ ↦ p t ζ) z)
    (hq_z : DifferentiableAt ℝ (fun ζ ↦ q t ζ) z)
    (hp_eq : Complex.I • dz p t z = H z (k + 1) t - rk t z • p t z)
    (hq_eq : Complex.I • dz q t z = G z (k + 1) t + rk t z • q t z) :
    dz (fun t z ↦ F z 1 t) t z = dt (fun t z ↦ F z (k + 1) t) t z := by
  have hF1_fn : (fun ζ ↦ F ζ 1 t) = fun ζ ↦ Matrix.vecMulVec (q t ζ) (p t ζ) :=
    funext fun ζ ↦ (hrec ζ).f_one t
  have hdzF1 : dz (fun t z ↦ F z 1 t) t z =
      Matrix.vecMulVec (dz q t z) (p t z) + Matrix.vecMulVec (q t z) (dz p t z) := by
    rw [dz_def, hF1_fn, dz_def q t z, dz_def p t z]
    exact deriv_vecMulVec_apply hq_z hp_z
  have hdtFk1 : Complex.I • dt (fun t z ↦ F z (k + 1) t) t z =
      Matrix.vecMulVec (G z (k + 1) t) (p t z) + Matrix.vecMulVec (q t z) (H z (k + 1) t) := by
    rw [dt_def]; exact (hrec z).f_deriv (k + 1) (by omega) t
  have hI_lhs : Complex.I • dz (fun t z ↦ F z 1 t) t z =
      Matrix.vecMulVec (G z (k + 1) t) (p t z) + Matrix.vecMulVec (q t z) (H z (k + 1) t) := by
    rw [hdzF1, smul_add]
    ext i j
    have hqi : Complex.I * dz q t z i = G z (k + 1) t i + rk t z * q t z i := by
      simpa using congr_fun hq_eq i
    have hpj : Complex.I * dz p t z j = H z (k + 1) t j - rk t z * p t z j := by
      simpa using congr_fun hp_eq j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    calc Complex.I * (dz q t z i * p t z j) + Complex.I * (q t z i * dz p t z j)
        = (Complex.I * dz q t z i) * p t z j + q t z i * (Complex.I * dz p t z j) := by ring
      _ = (G z (k + 1) t i + rk t z * q t z i) * p t z j +
            q t z i * (H z (k + 1) t j - rk t z * p t z j) := by rw [hqi, hpj]
      _ = G z (k + 1) t i * p t z j + q t z i * H z (k + 1) t j := by ring
  calc dz (fun t z ↦ F z 1 t) t z
      = (-Complex.I * Complex.I) • dz (fun t z ↦ F z 1 t) t z := by simp
    _ = (-Complex.I) • (Complex.I • dz (fun t z ↦ F z 1 t) t z) := by rw [smul_smul]
    _ = (-Complex.I) • (Complex.I • dt (fun t z ↦ F z (k + 1) t) t z) := by
        rw [hI_lhs, hdtFk1]
    _ = (-Complex.I * Complex.I) • dt (fun t z ↦ F z (k + 1) t) t z := by rw [smul_smul]
    _ = dt (fun t z ↦ F z (k + 1) t) t z := by simp

private lemma dz_trace_f_one_eq_dt_trace_f_succ_of_evol
    {p q : ℝ → ℝ → Fin 2 → ℂ} {r rk : ℝ → ℝ → ℂ}
    {H G : ℝ → ℕ → ℝ → Fin 2 → ℂ} {F : ℝ → ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {k : ℕ}
    (hrec : ∀ z, IsLaxRecurrence (fun t ↦ p t z) (fun t ↦ q t z) (fun t ↦ r t z)
      (H z) (G z) (F z))
    (t z : ℝ)
    (hp_z : DifferentiableAt ℝ (fun ζ ↦ p t ζ) z)
    (hq_z : DifferentiableAt ℝ (fun ζ ↦ q t ζ) z)
    (hp_eq : Complex.I • dz p t z = H z (k + 1) t - rk t z • p t z)
    (hq_eq : Complex.I • dz q t z = G z (k + 1) t + rk t z • q t z) :
    dz (fun t z ↦ Matrix.trace (F z 1 t)) t z =
      dt (fun t z ↦ Matrix.trace (F z (k + 1) t)) t z := by
  have hF1_diff : DifferentiableAt ℝ (fun ζ ↦ F ζ 1 t) z := by
    have hF1_fn : (fun ζ ↦ F ζ 1 t) = fun ζ ↦ Matrix.vecMulVec (q t ζ) (p t ζ) :=
      funext fun ζ ↦ (hrec ζ).f_one t
    rw [hF1_fn]
    exact (hasDerivAt_vecMulVec hq_z.hasDerivAt hp_z.hasDerivAt).differentiableAt
  have hFk1_diff : DifferentiableAt ℝ (fun τ ↦ F z (k + 1) τ) t :=
    (hrec z).diff_F (k + 1) (by omega) t
  have hF_eq := dz_f_one_eq_dt_f_succ_of_evol hrec t z hp_z hq_z hp_eq hq_eq
  rw [dz_def, dt_def] at hF_eq ⊢
  exact (deriv_trace_apply hF1_diff).trans
    ((congr_arg Matrix.trace hF_eq).trans (deriv_trace_apply hFk1_diff).symm)

/-- Matrix conservation law `\partial_z F_1 = \partial_t F_{k+1}` along the hierarchy. -/
theorem dz_f_one_eq_dt_f_succ
    {p q : ℝ → ℝ → Fin 2 → ℂ} {r rk : ℝ → ℝ → ℂ}
    {H G : ℝ → ℕ → ℝ → Fin 2 → ℂ} {F : ℝ → ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {k : ℕ}
    (hrec : ∀ z, IsLaxRecurrence (fun t ↦ p t z) (fun t ↦ q t z) (fun t ↦ r t z)
      (H z) (G z) (F z))
    (hhier : IsHierarchyEquation p q r rk H G k) (t z : ℝ) :
    dz (fun t z ↦ F z 1 t) t z = dt (fun t z ↦ F z (k + 1) t) t z := by
  rw [isHierarchyEquation_def] at hhier
  obtain ⟨_, hpq_z, _, _, hpde⟩ := hhier
  obtain ⟨hp_eq, hq_eq, _⟩ := hpde t z
  exact dz_f_one_eq_dt_f_succ_of_evol hrec t z ((hpq_z t).1 z) ((hpq_z t).2 z) hp_eq hq_eq

/-- Scalar trace conservation law `\partial_z (\mathrm{Tr}\, F_1) = \partial_t (\mathrm{Tr}\,
F_{k+1})` along the hierarchy. -/
theorem dz_trace_f_one_eq_dt_trace_f_succ
    {p q : ℝ → ℝ → Fin 2 → ℂ} {r rk : ℝ → ℝ → ℂ}
    {H G : ℝ → ℕ → ℝ → Fin 2 → ℂ} {F : ℝ → ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {k : ℕ}
    (hrec : ∀ z, IsLaxRecurrence (fun t ↦ p t z) (fun t ↦ q t z) (fun t ↦ r t z)
      (H z) (G z) (F z))
    (hhier : IsHierarchyEquation p q r rk H G k) (t z : ℝ) :
    dz (fun t z ↦ Matrix.trace (F z 1 t)) t z =
      dt (fun t z ↦ Matrix.trace (F z (k + 1) t)) t z := by
  rw [isHierarchyEquation_def] at hhier
  obtain ⟨_, hpq_z, _, _, hpde⟩ := hhier
  obtain ⟨hp_eq, hq_eq, _⟩ := hpde t z
  exact dz_trace_f_one_eq_dt_trace_f_succ_of_evol hrec t z ((hpq_z t).1 z) ((hpq_z t).2 z)
    hp_eq hq_eq

/-- Existence of matrix and scalar conservation potentials `\Phi` and `\widetilde{\phi}`
satisfying `\partial_t \Phi = F_1`, `\partial_z \Phi = F_{k+1}`, `\partial_t \widetilde{\phi} =
\mathrm{Tr}\, F_1`, and `\partial_z \widetilde{\phi} = \mathrm{Tr}\, F_{k+1}`. -/
theorem exists_conservation_potentials
    {p q : ℝ → ℝ → Fin 2 → ℂ} {r rk : ℝ → ℝ → ℂ}
    {H G : ℝ → ℕ → ℝ → Fin 2 → ℂ} {F : ℝ → ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {k : ℕ}
    (hp : ContDiff ℝ 2 (Function.uncurry p))
    (hq : ContDiff ℝ 2 (Function.uncurry q))
    (hrec : ∀ z, IsLaxRecurrence (fun t ↦ p t z) (fun t ↦ q t z) (fun t ↦ r t z)
      (H z) (G z) (F z))
    (hFk1 : ContDiff ℝ 2 (Function.uncurry (fun t z ↦ F z (k + 1) t)))
    (hhier : IsHierarchyEquation p q r rk H G k) :
    ∃ (Φ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (wtphi : ℝ → ℝ → ℂ),
      ContDiff ℝ 2 (Function.uncurry Φ) ∧
      ContDiff ℝ 2 (Function.uncurry wtphi) ∧
      (∀ t z, dt Φ t z = F z 1 t ∧ dz Φ t z = F z (k + 1) t) ∧
      (∀ t z, dt wtphi t z = Matrix.trace (F z 1 t) ∧
        dz wtphi t z = Matrix.trace (F z (k + 1) t)) := by
  have hcs : CompleteSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → ℂ))
  have hF1_cd : ContDiff ℝ 2 (Function.uncurry (fun t z ↦ F z 1 t)) := by
    have heq : Function.uncurry (fun t z ↦ F z 1 t) =
        fun x : ℝ × ℝ ↦ Matrix.vecMulVec (Function.uncurry q x) (Function.uncurry p x) :=
      funext fun ⟨t, z⟩ ↦ (hrec z).f_one t
    rw [heq]
    exact contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦
      (contDiff_pi.mp hq i).mul (contDiff_pi.mp hp j)
  let Φ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t z ↦
    (∫ τ in (0 : ℝ)..t, F z 1 τ) + (∫ ζ in (0 : ℝ)..z, F ζ (k + 1) 0)
  obtain ⟨hΦ_cd, hΦ_deriv⟩ := @exists_potential_of_dz_eq_dt _ _ _ hcs _ _
    hF1_cd hFk1 (dz_f_one_eq_dt_f_succ hrec hhier)
  let wtphi : ℝ → ℝ → ℂ := fun t z ↦ Matrix.trace (Φ t z)
  have hwt_cd : ContDiff ℝ 2 (Function.uncurry wtphi) := traceCLM.contDiff.comp hΦ_cd
  refine ⟨Φ, wtphi, hΦ_cd, hwt_cd, hΦ_deriv, fun t z ↦ ?_⟩
  obtain ⟨ht_eq, hz_eq⟩ := hΦ_deriv t z
  rw [dt_def] at ht_eq
  rw [dz_def] at hz_eq
  have hΦ_t_diff : DifferentiableAt ℝ (fun τ ↦ Φ τ z) t :=
    ((contDiff_t_of_uncurry (n := 2) hΦ_cd z).differentiable (by norm_num)) t
  have hΦ_z_diff : DifferentiableAt ℝ (fun ζ ↦ Φ t ζ) z :=
    ((contDiff_z_of_uncurry (n := 2) hΦ_cd t).differentiable (by norm_num)) z
  exact ⟨by rw [dt_def]; exact (deriv_trace_apply hΦ_t_diff).trans (congr_arg Matrix.trace ht_eq),
    by rw [dz_def]; exact (deriv_trace_apply hΦ_z_diff).trans (congr_arg Matrix.trace hz_eq)⟩

/-! ### Kundu–Eckhaus hierarchy specialization and Manakov reductions -/

/-- Under the Kundu–Eckhaus parameter choice `r = \alpha \mathrm{Tr}\, F_1` and
`r_k = \alpha \mathrm{Tr}\, F_{k+1}`, the evolutionary equations for `p` and `q` automatically
imply the compatibility condition `\partial_z r = \partial_t r_k`. -/
theorem dz_r_eq_dt_rk_of_kunduEckhaus_choice
    (α : ℂ) {p q : ℝ → ℝ → Fin 2 → ℂ}
    {H G : ℝ → ℕ → ℝ → Fin 2 → ℂ} {F : ℝ → ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {k : ℕ}
    (hrec : ∀ z, IsLaxRecurrence (fun t ↦ p t z) (fun t ↦ q t z)
      (fun t ↦ α * Matrix.trace (F z 1 t)) (H z) (G z) (F z))
    (t z : ℝ)
    (hp_z : DifferentiableAt ℝ (fun ζ ↦ p t ζ) z)
    (hq_z : DifferentiableAt ℝ (fun ζ ↦ q t ζ) z)
    (hp_eq : Complex.I • dz p t z =
      H z (k + 1) t - (α * Matrix.trace (F z (k + 1) t)) • p t z)
    (hq_eq : Complex.I • dz q t z =
      G z (k + 1) t + (α * Matrix.trace (F z (k + 1) t)) • q t z) :
    dz (fun τ ζ ↦ α * Matrix.trace (F ζ 1 τ)) t z =
      dt (fun τ ζ ↦ α * Matrix.trace (F ζ (k + 1) τ)) t z := by
  have htr_z : DifferentiableAt ℝ (fun ζ ↦ Matrix.trace (F ζ 1 t)) z := by
    have hfn : (fun ζ ↦ Matrix.trace (F ζ 1 t)) = fun ζ ↦ dotProduct (p t ζ) (q t ζ) := by
      funext ζ
      rw [(hrec ζ).f_one t, Matrix.trace_vecMulVec, dotProduct_comm]
    rw [hfn]
    exact (hasDerivAt_dotProduct hp_z.hasDerivAt hq_z.hasDerivAt).differentiableAt
  have htr_t : DifferentiableAt ℝ (fun τ ↦ Matrix.trace (F z (k + 1) τ)) t :=
    (traceCLM.hasFDerivAt.comp_hasDerivAt t
      ((hrec z).diff_F (k + 1) (by omega) t).hasDerivAt).differentiableAt
  have hdz : dz (fun τ ζ ↦ α * Matrix.trace (F ζ 1 τ)) t z =
      α * dz (fun τ ζ ↦ Matrix.trace (F ζ 1 τ)) t z := by
    rw [dz_def, dz_def]
    exact (htr_z.hasDerivAt.const_mul α).deriv
  have hdt : dt (fun τ ζ ↦ α * Matrix.trace (F ζ (k + 1) τ)) t z =
      α * dt (fun τ ζ ↦ Matrix.trace (F ζ (k + 1) τ)) t z := by
    rw [dt_def, dt_def]
    exact (htr_t.hasDerivAt.const_mul α).deriv
  rw [hdz, hdt, dz_trace_f_one_eq_dt_trace_f_succ_of_evol
    (r := fun τ ζ ↦ α * Matrix.trace (F ζ 1 τ))
    (rk := fun τ ζ ↦ α * Matrix.trace (F ζ (k + 1) τ))
    hrec t z hp_z hq_z hp_eq hq_eq]

/-- Characterization of the `k`-th Kundu–Eckhaus hierarchy system (`r = \alpha \mathrm{Tr}\, F_1`,
`r_k = \alpha \mathrm{Tr}\, F_{k+1}`): `IsHierarchyEquation` reduces to the two evolutionary
equations for `p` and `q` since `\partial_z r = \partial_t r_k` holds automatically. -/
theorem isHierarchyEquation_kunduEckhaus_choice_iff
    (α : ℂ) {p q : ℝ → ℝ → Fin 2 → ℂ}
    {H G : ℝ → ℕ → ℝ → Fin 2 → ℂ} {F : ℝ → ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (k : ℕ)
    (hrec : ∀ z, IsLaxRecurrence (fun t ↦ p t z) (fun t ↦ q t z)
      (fun t ↦ α * Matrix.trace (F z 1 t)) (H z) (G z) (F z)) :
    let r : ℝ → ℝ → ℂ := fun t z ↦ α * Matrix.trace (F z 1 t)
    let rk : ℝ → ℝ → ℂ := fun t z ↦ α * Matrix.trace (F z (k + 1) t)
    IsHierarchyEquation p q r rk H G k ↔
      (∀ t, Differentiable ℝ (fun z ↦ p t z) ∧ Differentiable ℝ (fun z ↦ q t z)) ∧
      (∀ t, Differentiable ℝ (fun z ↦ rk t z)) ∧
      (∀ t z,
        Complex.I • dz p t z = H z (k + 1) t - rk t z • p t z ∧
        Complex.I • dz q t z = G z (k + 1) t + rk t z • q t z) := by
  intro r rk
  rw [isHierarchyEquation_def]
  constructor
  · rintro ⟨_, hpq_z, _, hrr_z, hpde⟩
    exact ⟨hpq_z, fun t ↦ (hrr_z t).2, fun t z ↦ ⟨(hpde t z).1, (hpde t z).2.1⟩⟩
  · rintro ⟨hpq_z, hrk_z, hpde⟩
    have hpq_t : ∀ z, Differentiable ℝ (fun t ↦ p t z) ∧ Differentiable ℝ (fun t ↦ q t z) :=
      fun z ↦ ⟨(hrec z).diff_p, (hrec z).diff_q⟩
    have hrr_t : ∀ z, Differentiable ℝ (fun t ↦ r t z) ∧ Differentiable ℝ (fun t ↦ rk t z) := by
      intro z
      have h1 : Differentiable ℝ (fun t ↦ Matrix.trace (F z 1 t)) := fun t ↦
        (traceCLM.hasFDerivAt.comp_hasDerivAt t
          ((hrec z).diff_F 1 le_rfl t).hasDerivAt).differentiableAt
      have hk1 : Differentiable ℝ (fun t ↦ Matrix.trace (F z (k + 1) t)) := fun t ↦
        (traceCLM.hasFDerivAt.comp_hasDerivAt t
          ((hrec z).diff_F (k + 1) (by omega) t).hasDerivAt).differentiableAt
      exact ⟨h1.const_mul α, hk1.const_mul α⟩
    have hr_z : ∀ t, Differentiable ℝ (fun z ↦ r t z) := by
      intro t
      have hfn : (fun z ↦ r t z) = fun z ↦ α * dotProduct (p t z) (q t z) := by
        funext z
        dsimp [r]
        rw [(hrec z).f_one t, Matrix.trace_vecMulVec, dotProduct_comm]
      rw [hfn]
      have hd : Differentiable ℝ (fun z ↦ dotProduct (p t z) (q t z)) := fun z ↦
        (hasDerivAt_dotProduct ((hpq_z t).1 z).hasDerivAt
          ((hpq_z t).2 z).hasDerivAt).differentiableAt
      exact hd.const_mul α
    refine ⟨hpq_t, hpq_z, hrr_t, fun t ↦ ⟨hr_z t, hrk_z t⟩, fun t z ↦ ?_⟩
    obtain ⟨hp_eq, hq_eq⟩ := hpde t z
    exact ⟨hp_eq, hq_eq, dz_r_eq_dt_rk_of_kunduEckhaus_choice α hrec t z
      ((hpq_z t).1 z) ((hpq_z t).2 z) hp_eq hq_eq⟩

private lemma kundu_dt_r_eq (α : ℂ) {p q : ℝ → ℝ → Fin 2 → ℂ}
    (hp : ContDiff ℝ 2 (Function.uncurry p)) (hq : ContDiff ℝ 2 (Function.uncurry q))
    (t z : ℝ) :
    dt (fun τ ζ ↦ α * dotProduct (p τ ζ) (q τ ζ)) t z =
      α * (dotProduct (q t z) (dt p t z) + dotProduct (p t z) (dt q t z)) := by
  rw [dt_def]
  have hp_d : DifferentiableAt ℝ (fun τ ↦ p τ z) t :=
    ((contDiff_t_of_uncurry (n := 2) hp z).differentiable (by norm_num)) t
  have hq_d : DifferentiableAt ℝ (fun τ ↦ q τ z) t :=
    ((contDiff_t_of_uncurry (n := 2) hq z).differentiable (by norm_num)) t
  have hd_pq := hasDerivAt_dotProduct hp_d.hasDerivAt hq_d.hasDerivAt
  rw [(hd_pq.const_mul α).deriv, dt_def p t z, dt_def q t z,
    dotProduct_comm (deriv (fun τ ↦ p τ z) t) (q t z)]

private lemma kundu_p_coeff_eq (α : ℂ) {p q : ℝ → ℝ → Fin 2 → ℂ}
    (hp : ContDiff ℝ 2 (Function.uncurry p)) (hq : ContDiff ℝ 2 (Function.uncurry q))
    (t z : ℝ) :
    let r : ℝ → ℝ → ℂ := fun τ ζ ↦ α * dotProduct (p τ ζ) (q τ ζ)
    let r₁ : ℝ → ℝ → ℂ := fun τ ζ ↦ 2 * α ^ 2 * dotProduct (p τ ζ) (q τ ζ) ^ 2 +
      Complex.I * α * (dotProduct (q τ ζ) (dt p τ ζ) - dotProduct (p τ ζ) (dt q τ ζ))
    2 * dotProduct (p t z) (q t z) + r t z ^ 2 + Complex.I * dt r t z - r₁ t z =
      2 * dotProduct (p t z) (q t z) - α ^ 2 * dotProduct (p t z) (q t z) ^ 2 +
        2 * Complex.I * α * dotProduct (p t z) (dt q t z) := by
  dsimp only
  rw [kundu_dt_r_eq α hp hq t z]
  ring

private lemma kundu_q_coeff_eq (α : ℂ) {p q : ℝ → ℝ → Fin 2 → ℂ}
    (hp : ContDiff ℝ 2 (Function.uncurry p)) (hq : ContDiff ℝ 2 (Function.uncurry q))
    (t z : ℝ) :
    let r : ℝ → ℝ → ℂ := fun τ ζ ↦ α * dotProduct (p τ ζ) (q τ ζ)
    let r₁ : ℝ → ℝ → ℂ := fun τ ζ ↦ 2 * α ^ 2 * dotProduct (p τ ζ) (q τ ζ) ^ 2 +
      Complex.I * α * (dotProduct (q τ ζ) (dt p τ ζ) - dotProduct (p τ ζ) (dt q τ ζ))
    2 * dotProduct (p t z) (q t z) + r t z ^ 2 - Complex.I * dt r t z - r₁ t z =
      2 * dotProduct (p t z) (q t z) - α ^ 2 * dotProduct (p t z) (q t z) ^ 2 -
        2 * Complex.I * α * dotProduct (dt p t z) (q t z) := by
  dsimp only
  rw [kundu_dt_r_eq α hp hq t z, dotProduct_comm (q t z) (dt p t z)]
  ring

/-- Solutions of the `k = 1` hierarchy system with `r = \alpha (p^t q)` and
`r_1 = 2 \alpha^2 (p^t q)^2 + i \alpha (q^t \partial_t p - p^t \partial_t q)` solve the vector
Kundu–Eckhaus equation. -/
theorem isKunduEckhausSolution_of_isHierarchyEquation_one
    {α : ℂ} {p q : ℝ → ℝ → Fin 2 → ℂ}
    {H G : ℝ → ℕ → ℝ → Fin 2 → ℂ} {F : ℝ → ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hp : ContDiff ℝ 2 (Function.uncurry p))
    (hq : ContDiff ℝ 2 (Function.uncurry q))
    (hrec : ∀ z, IsLaxRecurrence (fun t ↦ p t z) (fun t ↦ q t z)
      (fun t ↦ α * dotProduct (p t z) (q t z)) (H z) (G z) (F z))
    (hhier : IsHierarchyEquation p q
      (fun t z ↦ α * dotProduct (p t z) (q t z))
      (fun t z ↦ 2 * α ^ 2 * dotProduct (p t z) (q t z) ^ 2 +
        Complex.I * α * (dotProduct (q t z) (dt p t z) - dotProduct (p t z) (dt q t z)))
      H G 1) :
    IsKunduEckhausSolution α p q := by
  have hpq_tt : ∀ z, Differentiable ℝ (fun t ↦ dt p t z) ∧ Differentiable ℝ (fun t ↦ dt q t z) :=
    fun z ↦ ⟨differentiable_dt_t_of_contDiff hp z, differentiable_dt_t_of_contDiff hq z⟩
  rw [isHierarchyEquation_one_iff hrec hpq_tt] at hhier
  obtain ⟨_, _, _, hpde⟩ := hhier
  rw [isKunduEckhausSolution_def]
  refine ⟨hp, hq, fun t z ↦ ?_⟩
  obtain ⟨hp_eq, hq_eq, _⟩ := hpde t z
  refine ⟨?_, ?_⟩
  · rw [hp_eq, kundu_p_coeff_eq α hp hq t z, ← mul_assoc (2 * Complex.I) α _]
  · rw [hq_eq, kundu_q_coeff_eq α hp hq t z, ← mul_assoc (2 * Complex.I) α _]

/-- Full equivalence between the `k = 1` hierarchy system with `r = \alpha (p^t q)`,
`r_1 = 2 \alpha^2 (p^t q)^2 + i \alpha (q^t \partial_t p - p^t \partial_t q)` and the vector
Kundu–Eckhaus equation for $C^2$ potentials `(p, q)`. -/
theorem isHierarchyEquation_one_kundu_iff
    {α : ℂ} {p q : ℝ → ℝ → Fin 2 → ℂ}
    {H G : ℝ → ℕ → ℝ → Fin 2 → ℂ} {F : ℝ → ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hp : ContDiff ℝ 2 (Function.uncurry p))
    (hq : ContDiff ℝ 2 (Function.uncurry q))
    (hrec : ∀ z, IsLaxRecurrence (fun t ↦ p t z) (fun t ↦ q t z)
      (fun t ↦ α * dotProduct (p t z) (q t z)) (H z) (G z) (F z)) :
    IsHierarchyEquation p q
      (fun t z ↦ α * dotProduct (p t z) (q t z))
      (fun t z ↦ 2 * α ^ 2 * dotProduct (p t z) (q t z) ^ 2 +
        Complex.I * α * (dotProduct (q t z) (dt p t z) - dotProduct (p t z) (dt q t z)))
      H G 1 ↔
    IsKunduEckhausSolution α p q := by
  refine ⟨isKunduEckhausSolution_of_isHierarchyEquation_one hp hq hrec, fun hke ↦ ?_⟩
  set r : ℝ → ℝ → ℂ := fun t z ↦ α * dotProduct (p t z) (q t z)
  set r₁ : ℝ → ℝ → ℂ := fun t z ↦ 2 * α ^ 2 * dotProduct (p t z) (q t z) ^ 2 +
    Complex.I * α * (dotProduct (q t z) (dt p t z) - dotProduct (p t z) (dt q t z))
  have hpq_tt : ∀ z, Differentiable ℝ (fun t ↦ dt p t z) ∧ Differentiable ℝ (fun t ↦ dt q t z) :=
    fun z ↦ ⟨differentiable_dt_t_of_contDiff hp z, differentiable_dt_t_of_contDiff hq z⟩
  rw [isHierarchyEquation_one_iff hrec hpq_tt]
  rw [isKunduEckhausSolution_def] at hke
  obtain ⟨_, _, hpde⟩ := hke
  have hpq_z : ∀ t, Differentiable ℝ (fun z ↦ p t z) ∧ Differentiable ℝ (fun z ↦ q t z) :=
    fun t ↦ ⟨(contDiff_z_of_uncurry (n := 2) hp t).differentiable (by norm_num),
      (contDiff_z_of_uncurry (n := 2) hq t).differentiable (by norm_num)⟩
  have hrr_t : ∀ z, Differentiable ℝ (fun t ↦ r t z) ∧ Differentiable ℝ (fun t ↦ r₁ t z) := by
    intro z
    have hp_d := (hrec z).diff_p
    have hq_d := (hrec z).diff_q
    have hd_pq : Differentiable ℝ (fun t ↦ dotProduct (p t z) (q t z)) := fun t ↦
      (hasDerivAt_dotProduct (hp_d t).hasDerivAt (hq_d t).hasDerivAt).differentiableAt
    have hd_qpt : Differentiable ℝ (fun t ↦ dotProduct (q t z) (dt p t z)) := fun t ↦
      (hasDerivAt_dotProduct (hq_d t).hasDerivAt ((hpq_tt z).1 t).hasDerivAt).differentiableAt
    have hd_pqt : Differentiable ℝ (fun t ↦ dotProduct (p t z) (dt q t z)) := fun t ↦
      (hasDerivAt_dotProduct (hp_d t).hasDerivAt ((hpq_tt z).2 t).hasDerivAt).differentiableAt
    exact ⟨hd_pq.const_mul α, ((hd_pq.pow 2).const_mul (2 * α ^ 2)).add
      ((hd_qpt.sub hd_pqt).const_mul (Complex.I * α))⟩
  have hrr_z : ∀ t, Differentiable ℝ (fun z ↦ r t z) ∧ Differentiable ℝ (fun z ↦ r₁ t z) := by
    intro t
    have hp_d := (hpq_z t).1
    have hq_d := (hpq_z t).2
    have hp_dt_z := differentiable_dt_z_of_contDiff hp t
    have hq_dt_z := differentiable_dt_z_of_contDiff hq t
    have hd_pq : Differentiable ℝ (fun z ↦ dotProduct (p t z) (q t z)) := fun z ↦
      (hasDerivAt_dotProduct (hp_d z).hasDerivAt (hq_d z).hasDerivAt).differentiableAt
    have hd_qpt : Differentiable ℝ (fun z ↦ dotProduct (q t z) (dt p t z)) := fun z ↦
      (hasDerivAt_dotProduct (hq_d z).hasDerivAt (hp_dt_z z).hasDerivAt).differentiableAt
    have hd_pqt : Differentiable ℝ (fun z ↦ dotProduct (p t z) (dt q t z)) := fun z ↦
      (hasDerivAt_dotProduct (hp_d z).hasDerivAt (hq_dt_z z).hasDerivAt).differentiableAt
    exact ⟨hd_pq.const_mul α, ((hd_pq.pow 2).const_mul (2 * α ^ 2)).add
      ((hd_qpt.sub hd_pqt).const_mul (Complex.I * α))⟩
  refine ⟨hpq_z, hrr_t, hrr_z, fun t z ↦ ?_⟩
  obtain ⟨hp_ke, hq_ke⟩ := hpde t z
  refine ⟨?_, ?_, ?_⟩
  · rw [hp_ke, kundu_p_coeff_eq α hp hq t z, ← mul_assoc (2 * Complex.I) α _]
  · rw [hq_ke, kundu_q_coeff_eq α hp hq t z, ← mul_assoc (2 * Complex.I) α _]
  · have hp_dt := (hrec z).diff_p t
    have hq_dt := (hrec z).diff_q t
    have hp_dtt := (hpq_tt z).1 t
    have hq_dtt := (hpq_tt z).2 t
    have hp_dz := (hpq_z t).1 z
    have hq_dz := (hpq_z t).2 z
    have hdz_r : dz r t z =
        α * (dotProduct (dz p t z) (q t z) + dotProduct (p t z) (dz q t z)) := by
      rw [dz_def]
      have hd_pq := hasDerivAt_dotProduct hp_dz.hasDerivAt hq_dz.hasDerivAt
      rw [(hd_pq.const_mul α).deriv, dz_def p t z, dz_def q t z]
    have hdt_r1 : dt r₁ t z =
        4 * α ^ 2 * dotProduct (p t z) (q t z) *
          (dotProduct (dt p t z) (q t z) + dotProduct (p t z) (dt q t z)) +
        Complex.I * α * (dotProduct (dtt p t z) (q t z) - dotProduct (p t z) (dtt q t z)) := by
      rw [dt_def]
      have hd_pq := hasDerivAt_dotProduct hp_dt.hasDerivAt hq_dt.hasDerivAt
      have hd_qpt := hasDerivAt_dotProduct hq_dt.hasDerivAt hp_dtt.hasDerivAt
      have hd_pqt := hasDerivAt_dotProduct hp_dt.hasDerivAt hq_dtt.hasDerivAt
      have hd_r1 : HasDerivAt (fun τ ↦ r₁ τ z) _ t :=
        (((hasDerivAt_sq hd_pq).const_mul (2 * α ^ 2)).add
          ((hd_qpt.sub hd_pqt).const_mul (Complex.I * α)))
      rw [hd_r1.deriv, ← dt_def p t z, ← dt_def q t z, ← dtt_def p t z, ← dtt_def q t z,
        dotProduct_comm (dt q t z) (dt p t z), dotProduct_comm (q t z) (dtt p t z)]
      ring
    have hI_dz : Complex.I * dz r t z =
        Complex.I * (4 * α ^ 2 * dotProduct (p t z) (q t z) *
          (dotProduct (dt p t z) (q t z) + dotProduct (p t z) (dt q t z)) +
          Complex.I * α * (dotProduct (dtt p t z) (q t z) - dotProduct (p t z) (dtt q t z))) := by
      calc Complex.I * dz r t z
          = α * (dotProduct (Complex.I • dz p t z) (q t z) +
              dotProduct (p t z) (Complex.I • dz q t z)) := by
            rw [hdz_r, smul_dotProduct, dotProduct_smul]
            ring
        _ = α * (dotProduct
              (-dtt p t z + (2 * Complex.I * α * dotProduct (p t z) (q t z)) • dt p t z +
                (2 * dotProduct (p t z) (q t z) - α ^ 2 * dotProduct (p t z) (q t z) ^ 2 +
                  2 * Complex.I * α * dotProduct (p t z) (dt q t z)) • p t z) (q t z) +
              dotProduct (p t z)
              (dtt q t z + (2 * Complex.I * α * dotProduct (p t z) (q t z)) • dt q t z -
                (2 * dotProduct (p t z) (q t z) - α ^ 2 * dotProduct (p t z) (q t z) ^ 2 -
                  2 * Complex.I * α * dotProduct (dt p t z) (q t z)) • q t z)) := by
            rw [hp_ke, hq_ke]
        _ = Complex.I * (4 * α ^ 2 * (p t z ⬝ᵥ q t z) *
                (dt p t z ⬝ᵥ q t z + p t z ⬝ᵥ dt q t z)) +
              (Complex.I * Complex.I) * α * (dtt p t z ⬝ᵥ q t z - p t z ⬝ᵥ dtt q t z) := by
            simp only [add_dotProduct, dotProduct_add, dotProduct_sub,
              neg_dotProduct, smul_dotProduct, dotProduct_smul, Complex.I_mul_I]
            ring
        _ = _ := by ring
    rw [hdt_r1]
    exact mul_left_cancel₀ Complex.I_ne_zero hI_dz

/-- Under the diagonal involution reduction `q = \mathrm{diag}(\sigma_1, \sigma_2) p^\ast`
(`\sigma_1, \sigma_2 \in \mathbb{R}`) and real coupling `\alpha \in \mathbb{R}`,
`IsKunduEckhausSolution (\alpha : \mathbb{C}) p q` is equivalent to `p \in C^2` together with the
single vector Kundu–Eckhaus equation for `p`. -/
theorem isKunduEckhausSolution_diagonal_iff (α σ₁ σ₂ : ℝ) (p q : ℝ → ℝ → Fin 2 → ℂ)
    (hred : IsDiagonalReduction σ₁ σ₂ p q) :
    IsKunduEckhausSolution (α : ℂ) p q ↔
      ContDiff ℝ 2 (Function.uncurry p) ∧
      ∀ t z,
        let nsq : ℂ := (σ₁ : ℂ) * (Complex.normSq (p t z 0) : ℂ) +
          (σ₂ : ℂ) * (Complex.normSq (p t z 1) : ℂ)
        let pqt : ℂ := (σ₁ : ℂ) * p t z 0 * star (dt p t z 0) +
          (σ₂ : ℂ) * p t z 1 * star (dt p t z 1)
        Complex.I • dz p t z =
          -dtt p t z + (2 * Complex.I * (α : ℂ) * nsq) • dt p t z +
            (2 * nsq - (α : ℂ) ^ 2 * nsq ^ 2 + 2 * Complex.I * (α : ℂ) * pqt) • p t z := by
  rw [isKunduEckhausSolution_def, isDiagonalReduction_def] at *
  let sVec : (Fin 2 → ℂ) → (Fin 2 → ℂ) :=
    fun v i ↦ Fin.cases ((σ₁ : ℂ) * star (v 0)) (fun _ ↦ (σ₂ : ℂ) * star (v 1)) i
  let S : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := sVec
        map_add' := fun u v ↦ by
          ext ⟨i, hi⟩; interval_cases i <;> simp [sVec, fin2_cases_one] <;> ring
        map_smul' := fun r v ↦ by
          ext ⟨i, hi⟩; interval_cases i <;>
            simp [sVec, fin2_cases_one, Algebra.smul_def, Complex.conj_ofReal] <;> ring }
  have hS_apply : ∀ v, S v = sVec v := fun _ ↦ rfl
  have hq_eq : ∀ t z, q t z = S (p t z) := by
    intro t z
    ext ⟨i, hi⟩
    interval_cases i
    · exact (hred t z).1
    · exact (hred t z).2
  have hpq_eq : ∀ t z, dotProduct (p t z) (q t z) =
      (σ₁ : ℂ) * (Complex.normSq (p t z 0) : ℂ) +
      (σ₂ : ℂ) * (Complex.normSq (p t z 1) : ℂ) := by
    intro t z
    simp only [dotProduct, Fin.sum_univ_two, (hred t z).1, (hred t z).2, Complex.star_def]
    rw [← mul_assoc, mul_comm (p t z 0) (σ₁ : ℂ), mul_assoc, Complex.mul_conj,
      ← mul_assoc, mul_comm (p t z 1) (σ₂ : ℂ), mul_assoc, Complex.mul_conj]
  have hS_conj : ∀ (c : ℂ) (v : Fin 2 → ℂ), S (c • v) = star c • S v := by
    intro c v
    ext ⟨i, hi⟩
    interval_cases i <;> simp [hS_apply, sVec, fin2_cases_one] <;> ring
  have hdt_q_of_hp : ∀ (hp : ContDiff ℝ 2 (Function.uncurry p)) (t z : ℝ),
      dt q t z = S (dt p t z) := by
    intro hp t z
    have hfn : (fun s ↦ q s z) = fun s ↦ S (p s z) := funext fun s ↦ hq_eq s z
    have hp_t := ((contDiff_t_of_uncurry (n := 2) hp z).differentiable (by norm_num)) t
    rw [dt_def q t z, hfn, dt_def p t z]
    exact (S.hasFDerivAt.comp_hasDerivAt t hp_t.hasDerivAt).deriv
  have hpqt_eq : ∀ (hp : ContDiff ℝ 2 (Function.uncurry p)) (t z : ℝ),
      dotProduct (p t z) (dt q t z) =
        (σ₁ : ℂ) * p t z 0 * star (dt p t z 0) +
        (σ₂ : ℂ) * p t z 1 * star (dt p t z 1) := by
    intro hp t z
    rw [hdt_q_of_hp hp t z, hS_apply]
    simp only [dotProduct, Fin.sum_univ_two, sVec, Fin.cases_zero, fin2_cases_one]
    ring
  constructor
  · rintro ⟨hp, _, hpde⟩
    refine ⟨hp, fun t z ↦ ?_⟩
    obtain ⟨hp_eq, _⟩ := hpde t z
    dsimp only at hp_eq ⊢
    rw [hpq_eq t z, hpqt_eq hp t z] at hp_eq
    exact hp_eq
  · rintro ⟨hp, hpde⟩
    have hq : ContDiff ℝ 2 (Function.uncurry q) := by
      have hfun : Function.uncurry q = fun x : ℝ × ℝ ↦ S (Function.uncurry p x) :=
        funext fun ⟨t, z⟩ ↦ hq_eq t z
      rw [hfun]
      exact S.contDiff.comp hp
    refine ⟨hp, hq, fun t z ↦ ?_⟩
    have hp_eq : Complex.I • dz p t z =
        -dtt p t z + (2 * Complex.I * (α : ℂ) * dotProduct (p t z) (q t z)) • dt p t z +
          (2 * dotProduct (p t z) (q t z) - (α : ℂ) ^ 2 * dotProduct (p t z) (q t z) ^ 2 +
            2 * Complex.I * (α : ℂ) * dotProduct (p t z) (dt q t z)) • p t z := by
      have h0 := hpde t z
      dsimp only at h0
      rw [← hpq_eq t z, ← hpqt_eq hp t z] at h0
      exact h0
    refine ⟨hp_eq, ?_⟩
    have hp_z_diff := ((contDiff_z_of_uncurry (n := 2) hp t).differentiable (by norm_num)) z
    have hp_dt_diff := differentiable_dt_t_of_contDiff hp z t
    have hdz_q : dz q t z = S (dz p t z) := by
      have hfn : (fun ζ ↦ q t ζ) = fun ζ ↦ S (p t ζ) := funext (hq_eq t)
      rw [dz_def q t z, hfn, dz_def p t z]
      exact (S.hasFDerivAt.comp_hasDerivAt z hp_z_diff.hasDerivAt).deriv
    have hdtt_q : dtt q t z = S (dtt p t z) := by
      have hfn_dt : (fun τ ↦ dt q τ z) = fun τ ↦ S (dt p τ z) :=
        funext fun τ ↦ hdt_q_of_hp hp τ z
      rw [dtt_def q t z, hfn_dt, dtt_def p t z]
      exact (S.hasFDerivAt.comp_hasDerivAt t hp_dt_diff.hasDerivAt).deriv
    have hpq_star : star (dotProduct (p t z) (q t z)) = dotProduct (p t z) (q t z) := by
      rw [hpq_eq t z]
      simp [Complex.conj_ofReal]
    have hpqt_star : star (dotProduct (p t z) (dt q t z)) = dotProduct (dt p t z) (q t z) := by
      rw [hpqt_eq hp t z]
      simp only [dotProduct, Fin.sum_univ_two, (hred t z).1, (hred t z).2,
        star_add, star_mul', star_star]
      have hσ1 : star (σ₁ : ℂ) = (σ₁ : ℂ) := Complex.conj_ofReal σ₁
      have hσ2 : star (σ₂ : ℂ) = (σ₂ : ℂ) := Complex.conj_ofReal σ₂
      rw [hσ1, hσ2]
      ring
    have hα_star : star (α : ℂ) = (α : ℂ) := Complex.conj_ofReal α
    have hI_star : star Complex.I = -Complex.I := Complex.conj_I
    have hS_app := congr_arg (fun v ↦ -S v) hp_eq
    rw [hS_conj, S.map_add, S.map_add, S.map_neg, hS_conj, hS_conj,
      ← hdz_q, ← hdtt_q, ← hdt_q_of_hp hp t z, ← hq_eq t z] at hS_app
    have hc1 : star (2 * Complex.I * (α : ℂ) * dotProduct (p t z) (q t z)) =
        -(2 * Complex.I * (α : ℂ) * dotProduct (p t z) (q t z)) := by
      simp only [star_mul', star_ofNat, hI_star, hα_star, hpq_star]; ring
    have hc2 : star (2 * dotProduct (p t z) (q t z) -
          (α : ℂ) ^ 2 * dotProduct (p t z) (q t z) ^ 2 +
          2 * Complex.I * (α : ℂ) * dotProduct (p t z) (dt q t z)) =
        2 * dotProduct (p t z) (q t z) - (α : ℂ) ^ 2 * dotProduct (p t z) (q t z) ^ 2 -
          2 * Complex.I * (α : ℂ) * dotProduct (dt p t z) (q t z) := by
      simp only [star_add, star_sub, star_mul', star_pow, star_ofNat, hI_star, hα_star,
        hpq_star, hpqt_star]
      ring
    rw [hI_star, hc1, hc2] at hS_app
    simp only [neg_smul, neg_add_rev, neg_neg, sub_eq_add_neg] at hS_app ⊢
    rw [hS_app]
    abel

/-- Under the diagonal involution reduction `q = \mathrm{diag}(\sigma_1, \sigma_2) p^\ast`
(`\sigma_1, \sigma_2 \in \mathbb{R}`), `IsManakovSolution p q` is equivalent to `p \in C^2`
together with the vector Manakov PDE
`\partial_z p = i \partial_t^2 p - 2 i (\sigma_1 |p_1|^2 + \sigma_2 |p_2|^2) p`. -/
theorem isManakovSolution_diagonal_iff (σ₁ σ₂ : ℝ) (p q : ℝ → ℝ → Fin 2 → ℂ)
    (hred : IsDiagonalReduction σ₁ σ₂ p q) :
    IsManakovSolution p q ↔
      ContDiff ℝ 2 (Function.uncurry p) ∧
      ∀ t z, dz p t z = Complex.I • dtt p t z -
        (2 * Complex.I * ((σ₁ : ℂ) * (Complex.normSq (p t z 0) : ℂ) +
          (σ₂ : ℂ) * (Complex.normSq (p t z 1) : ℂ))) • p t z := by
  rw [isManakovSolution_def]
  have hke := isKunduEckhausSolution_diagonal_iff 0 σ₁ σ₂ p q hred
  simp only [Complex.ofReal_zero] at hke
  rw [hke]
  have h_mulI : ∀ u v : Fin 2 → ℂ, Complex.I • u = v ↔ u = (-Complex.I) • v := by
    intro u v
    constructor
    · intro h
      calc u = (-Complex.I * Complex.I) • u := by simp
        _ = (-Complex.I) • (Complex.I • u) := by rw [smul_smul]
        _ = (-Complex.I) • v := by rw [h]
    · intro h
      calc Complex.I • u = Complex.I • ((-Complex.I) • v) := by rw [h]
        _ = (Complex.I * -Complex.I) • v := by rw [smul_smul]
        _ = v := by simp
  refine and_congr_right fun _ ↦ forall_congr' fun t ↦ forall_congr' fun z ↦ ?_
  simp only [mul_zero, zero_mul, zero_smul, zero_pow (by norm_num : 2 ≠ 0), add_zero, sub_zero]
  rw [h_mulI]
  have hrhs : (-Complex.I) • (-dtt p t z +
        (2 * ((σ₁ : ℂ) * (Complex.normSq (p t z 0) : ℂ) +
          (σ₂ : ℂ) * (Complex.normSq (p t z 1) : ℂ))) • p t z) =
      Complex.I • dtt p t z -
        (2 * Complex.I * ((σ₁ : ℂ) * (Complex.normSq (p t z 0) : ℂ) +
          (σ₂ : ℂ) * (Complex.normSq (p t z 1) : ℂ))) • p t z := by
    ext ⟨i, hi⟩
    interval_cases i <;> simp <;> ring
  rw [hrhs]

/-- Isotropic diagonal reduction `q = \sigma p^\ast` (`\sigma \in \mathbb{R}`) of the Manakov
system, yielding the component equations
`\partial_z p_j = i \partial_t^2 p_j - 2 i \sigma (|p_1|^2 + |p_2|^2) p_j` (`j = 1, 2`). -/
theorem isManakovSolution_isotropic_iff (σ : ℝ) (p q : ℝ → ℝ → Fin 2 → ℂ)
    (hred : IsDiagonalReduction σ σ p q) :
    IsManakovSolution p q ↔
      ContDiff ℝ 2 (Function.uncurry p) ∧
      ∀ t z,
        dz p t z 0 = Complex.I * dtt p t z 0 -
          2 * Complex.I * (σ : ℂ) *
            ((Complex.normSq (p t z 0) : ℂ) + (Complex.normSq (p t z 1) : ℂ)) * p t z 0 ∧
        dz p t z 1 = Complex.I * dtt p t z 1 -
          2 * Complex.I * (σ : ℂ) *
            ((Complex.normSq (p t z 0) : ℂ) + (Complex.normSq (p t z 1) : ℂ)) * p t z 1 := by
  rw [isManakovSolution_diagonal_iff σ σ p q hred]
  refine and_congr_right fun _ ↦ forall_congr' fun t ↦ forall_congr' fun z ↦ ?_
  constructor
  · intro h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
    exact ⟨by rw [h0]; ring, by rw [h1]; ring⟩
  · rintro ⟨h0, h1⟩
    ext ⟨i, hi⟩
    interval_cases i
    · simp only [Fin.zero_eta, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [h0]; ring
    · simp only [Fin.mk_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [h1]; ring

end Papers.arxiv_2211_12895
