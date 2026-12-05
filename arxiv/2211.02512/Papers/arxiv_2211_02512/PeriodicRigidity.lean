module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Tsygvintsev, "On some collinear
   configurations in the planar three-body problem", arXiv:2211.02512 (v1),
   https://arxiv.org/abs/2211.02512v1, DOI: https://doi.org/10.1088/1361-6544/ad073d. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02512.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Periodic Rigidity and Existence of Syzygies in the Planar Three-Body Problem

Formalization of Section 3 of Alexei Tsygvintsev's *On some collinear configurations in the planar
three-body problem* (`arxiv29sep.tex`), establishing that every
$\theta$-rigid periodic solution of the planar Newtonian three-body problem admits a syzygy.

## Main declarations

- `Papers.arxiv_2211_02512.wintnerBodyArea`,
  `Papers.arxiv_2211_02512.wintnerBodyArea_def`,
  `Papers.arxiv_2211_02512.wintnerBodyArea_apply`,
  `Papers.arxiv_2211_02512.wintnerBodyArea_eq_mul_sq`,
  `Papers.arxiv_2211_02512.sum_wintnerBodyArea_div_mass_eq_angularMomentumComplex`,
  `Papers.arxiv_2211_02512.wintnerBodyArea_periodic`,
  `Papers.arxiv_2211_02512.continuousOn_wintnerBodyArea_of_isNewtonianSolutionOn`:
  body-wise Wintner–Conley oriented areas $S_k(t) = X_k \dot Y_k - \dot X_k Y_k$, their angular
  momentum decomposition $I = \sum_{k=0}^2 S_k(t) / m_k$, and periodicity/continuity properties.
- `Papers.arxiv_2211_02512.hasDerivAt_wintnerBodyArea`,
  `Papers.arxiv_2211_02512.hasDerivAt_wintnerBodyArea_zero`,
  `Papers.arxiv_2211_02512.hasDerivAt_wintnerBodyArea_one`,
  `Papers.arxiv_2211_02512.hasDerivAt_wintnerBodyArea_two`:
  first-order area equations $\dot S_k = m_k \Delta_1 (\rho_{k+2} - \rho_{k+1})$ when the total
  mass moment vanishes.
- `Papers.arxiv_2211_02512.thetaRigiditySum`,
  `Papers.arxiv_2211_02512.thetaRigiditySum_def`,
  `Papers.arxiv_2211_02512.thetaRigiditySum_apply`,
  `Papers.arxiv_2211_02512.thetaRigiditySum_add_const`,
  `Papers.arxiv_2211_02512.thetaRigiditySum_periodic`,
  `Papers.arxiv_2211_02512.continuousOn_thetaRigiditySum_of_isNewtonianSolutionOn`,
  `Papers.arxiv_2211_02512.hasDerivAt_sum_theta_div_mass_mul_wintnerBodyArea`:
  rigidity sum $S_\theta(z)$ and the integrated identity
  $\frac{d}{dt} \sum_k \frac{\theta_k S_k}{m_k} = \Delta_1 S_\theta$.
- `Papers.arxiv_2211_02512.IsThetaRigidWith`,
  `Papers.arxiv_2211_02512.IsThetaRigid`,
  `Papers.arxiv_2211_02512.isThetaRigidWith_iff_of_exists_pos`,
  `Papers.arxiv_2211_02512.isThetaRigidWith_add_const_iff`,
  `Papers.arxiv_2211_02512.isThetaRigid_add_const_iff`,
  `Papers.arxiv_2211_02512.isThetaRigidWith_unitTwo_of_invCubeDist_lt`,
  `Papers.arxiv_2211_02512.isThetaRigidWith_unitTwo_of_dist_lt`:
  $\theta$-rigidity predicates, translation invariance, and distance comparison criteria.
- `Papers.arxiv_2211_02512.exists_mem_Ico_isSyzygy_of_periodic_of_isThetaRigid`,
  `Papers.arxiv_2211_02512.exists_isSyzygy_of_periodic_of_isThetaRigid`:
  existence of a syzygy on $[0, \tau)$ for every $\theta$-rigid $\tau$-periodic Newtonian
  three-body solution.

## Source correspondence

From `arxiv29sep.tex`, Section 2 (line 349) and Section 3
(lines 471–527):
- Angular momentum decomposition (line 349):
  `sum_wintnerBodyArea_div_mass_eq_angularMomentumComplex`.
- `Def \ref{DEF22}`, `\eqref{theta}`: `IsThetaRigidWith`, `IsThetaRigid`, `thetaRigiditySum`.
- `\eqref{ineq23}`: `isThetaRigidWith_unitTwo_of_invCubeDist_lt`,
  `isThetaRigidWith_unitTwo_of_dist_lt`.
- `\eqref{systemof3}`: `hasDerivAt_wintnerBodyArea`, `hasDerivAt_wintnerBodyArea_zero`,
  `hasDerivAt_wintnerBodyArea_one`, `hasDerivAt_wintnerBodyArea_two`.
- `\eqref{INT}`: `hasDerivAt_sum_theta_div_mass_mul_wintnerBodyArea`.
- `Thm \ref{Theorem2}`: `exists_mem_Ico_isSyzygy_of_periodic_of_isThetaRigid`,
  `exists_isSyzygy_of_periodic_of_isThetaRigid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_02512

open Dynamics PaperLib.Dynamics

/-! ### Body-wise Wintner–Conley oriented areas and area ODEs -/

section BodyAreas

/-- Body-wise Wintner–Conley oriented area $S_k(t) = X_k(t) \dot Y_k(t) - \dot X_k(t) Y_k(t)$ for
body $k \in \mathrm{Fin}\, 3$ along $z : \mathbb{R} \to \mathrm{Fin}\, 3 \to \mathbb{C}$. -/
noncomputable def wintnerBodyArea (m : Fin 3 → ℝ) (z : ℝ → Fin 3 → ℂ) (t : ℝ) (k : Fin 3) : ℝ :=
  complexAreaCLM (wintnerCoord m (z t) k)
    (wintnerCoord m (fun j ↦ deriv (fun u ↦ z u j) t) k)

lemma wintnerBodyArea_def (m : Fin 3 → ℝ) (z : ℝ → Fin 3 → ℂ) (t : ℝ) (k : Fin 3) :
    wintnerBodyArea m z t k =
      complexAreaCLM (wintnerCoord m (z t) k)
        (wintnerCoord m (fun j ↦ deriv (fun u ↦ z u j) t) k) := by rfl

@[simp, grind =]
lemma wintnerBodyArea_apply (m : Fin 3 → ℝ) (z : ℝ → Fin 3 → ℂ) (t : ℝ) (k : Fin 3) :
    wintnerBodyArea m z t k =
      complexAreaCLM (wintnerCoord m (z t) k)
        (wintnerCoord m (fun j ↦ deriv (fun u ↦ z u j) t) k) := by rfl

/-- Mass-squared factorization $S_k(t) = m_k^2 \omega(z_k(t), \dot z_k(t))$ of `wintnerBodyArea`.
-/
theorem wintnerBodyArea_eq_mul_sq (m : Fin 3 → ℝ) (z : ℝ → Fin 3 → ℂ) (t : ℝ) (k : Fin 3) :
    wintnerBodyArea m z t k = m k ^ 2 * complexAreaCLM (z t k) (deriv (fun u ↦ z u k) t) := by
  simp only [wintnerBodyArea_def, wintnerCoord_apply, map_smul, smul_apply, smul_eq_mul]
  ring

/-- Exact angular momentum formula $I = \sum_{k=0}^2 S_k(t) / m_k$ expressing
`Dynamics.angularMomentumComplex` via `wintnerBodyArea` when all masses are nonzero. -/
theorem sum_wintnerBodyArea_div_mass_eq_angularMomentumComplex {m : Fin 3 → ℝ}
    (hm : ∀ k, m k ≠ 0) (z : ℝ → Fin 3 → ℂ) (t : ℝ) :
    ∑ k : Fin 3, wintnerBodyArea m z t k / m k =
      angularMomentumComplex m (z t) (fun k ↦ deriv (fun u ↦ z u k) t) := by
  rw [angularMomentumComplex_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmk : m k ≠ 0 := hm k
  rw [wintnerBodyArea_eq_mul_sq, complexAreaCLM_apply]
  field_simp [hmk]

private lemma periodic_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {τ : ℝ} (hf : Function.Periodic f τ) : Function.Periodic (deriv f) τ :=
  fun t ↦ by
    rw [← deriv_comp_add_const f τ t, hf.funext]

/-- Any $\tau$-periodic trajectory $z$ induces $\tau$-periodic body oriented areas
$t \mapsto S_k(t)$. -/
theorem wintnerBodyArea_periodic (m : Fin 3 → ℝ) {z : ℝ → Fin 3 → ℂ} {τ : ℝ}
    (hz : Function.Periodic z τ) (k : Fin 3) :
    Function.Periodic (fun t ↦ wintnerBodyArea m z t k) τ := fun t ↦ by
  have hzk : Function.Periodic (fun u ↦ z u k) τ := fun u ↦ congr_fun (hz u) k
  dsimp only
  rw [wintnerBodyArea_eq_mul_sq, wintnerBodyArea_eq_mul_sq, congr_fun (hz t) k,
    periodic_deriv hzk t]

private lemma hasDerivAt_wintnerBodyArea_newtonianGrad {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ}
    {I : Set ℝ} (hsol : IsNewtonianSolutionOn m z I) {t : ℝ} (ht : t ∈ I) (k : Fin 3) :
    HasDerivAt (fun s ↦ wintnerBodyArea m z s k)
      (m k ^ 2 * complexAreaCLM (z t k) (newtonianGrad m (z t) k)) t := by
  have hbilin := complexAreaCLM.hasDerivAt_of_bilinear
    (fun _ ↦ (hsol.differentiableAt ht k).hasDerivAt)
    (fun _ ↦ hsol.hasDerivAt_deriv ht k)
  rw [complexAreaCLM_self, add_zero] at hbilin
  exact (hbilin.const_mul (m k ^ 2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ wintnerBodyArea_eq_mul_sq m z s k)

/-- Continuity of $t \mapsto S_k(t)$ on $I$ along any Newtonian three-body solution on $I$. -/
theorem continuousOn_wintnerBodyArea_of_isNewtonianSolutionOn {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ}
    {I : Set ℝ} (hsol : IsNewtonianSolutionOn m z I) (k : Fin 3) :
    ContinuousOn (fun s ↦ wintnerBodyArea m z s k) I := fun _ ht ↦
  (hasDerivAt_wintnerBodyArea_newtonianGrad hsol ht k).continuousAt.continuousWithinAt

private lemma complexAreaCLM_wintnerCoord_pairs {m : Fin 3 → ℝ} {q : Fin 3 → ℂ}
    (hP : linearMomentum m q = 0) :
    complexAreaCLM (wintnerCoord m q 0) (wintnerCoord m q 1) = posAreaDet m q ∧
      complexAreaCLM (wintnerCoord m q 1) (wintnerCoord m q 2) = posAreaDet m q ∧
      complexAreaCLM (wintnerCoord m q 2) (wintnerCoord m q 0) = posAreaDet m q := by
  have h01 : complexAreaCLM (wintnerCoord m q 0) (wintnerCoord m q 1) = posAreaDet m q := by
    simp only [posAreaDet_eq_complexAreaCLM, wintnerCoord_apply, map_smul, smul_apply, smul_eq_mul]
    ring
  have h2 : wintnerCoord m q 2 = -(wintnerCoord m q 0 + wintnerCoord m q 1) :=
    wintnerCoord_two_eq_neg hP
  refine ⟨h01, ?_, ?_⟩
  · rw [h2, map_neg, map_add, complexAreaCLM_self, add_zero, complexAreaCLM_swap, neg_neg, h01]
  · rw [h2, map_neg, neg_apply, map_add, add_apply, complexAreaCLM_self, zero_add,
      complexAreaCLM_swap, neg_neg, h01]

private lemma mul_sq_complexAreaCLM_smul_sub (m : Fin 3 → ℝ) (q : Fin 3 → ℂ) (c : ℝ)
    (i j : Fin 3) :
    m i ^ 2 * complexAreaCLM (q i) ((m j * c) • (q j - q i)) =
      m i * c * complexAreaCLM (wintnerCoord m q i) (wintnerCoord m q j) := by
  simp only [wintnerCoord_apply, map_smul, map_sub, smul_apply, smul_eq_mul,
    complexAreaCLM_self, sub_zero]
  ring

/-- Unified first-order area ODE for `wintnerBodyArea` along any Newtonian three-body solution at
any $t \in I$ with `linearMomentum m (z t) = 0`. -/
theorem hasDerivAt_wintnerBodyArea {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m z I) {t : ℝ} (ht : t ∈ I) (hP : linearMomentum m (z t) = 0)
    (k : Fin 3) :
    HasDerivAt (fun s ↦ wintnerBodyArea m z s k)
      (m k * posAreaDet m (z t) *
        (![invCubeDist (z t) 2 - invCubeDist (z t) 1,
           invCubeDist (z t) 0 - invCubeDist (z t) 2,
           invCubeDist (z t) 1 - invCubeDist (z t) 0] k)) t := by
  obtain ⟨_, _, hg0, hg1, hg2⟩ := (isNewtonianSolutionOn_fin_three_complex_iff m z I).mp hsol t ht
  obtain ⟨h01, h12, h20⟩ := complexAreaCLM_wintnerCoord_pairs hP
  have h10 :
      complexAreaCLM (wintnerCoord m (z t) 1) (wintnerCoord m (z t) 0) = -posAreaDet m (z t) := by
    rw [complexAreaCLM_swap, h01]
  have h02 :
      complexAreaCLM (wintnerCoord m (z t) 0) (wintnerCoord m (z t) 2) = -posAreaDet m (z t) := by
    rw [complexAreaCLM_swap, h20]
  have h21 :
      complexAreaCLM (wintnerCoord m (z t) 2) (wintnerCoord m (z t) 1) = -posAreaDet m (z t) := by
    rw [complexAreaCLM_swap, h12]
  refine (hasDerivAt_wintnerBodyArea_newtonianGrad hsol ht k).congr_deriv ?_
  match k with
  | 0 =>
    have hgrad := (hsol.hasDerivAt_deriv ht 0).unique hg0
    rw [hgrad, sub_eq_add_neg, ← smul_neg, neg_sub, map_add, mul_add,
      mul_sq_complexAreaCLM_smul_sub, mul_sq_complexAreaCLM_smul_sub, h01, h02]
    change _ = m 0 * posAreaDet m (z t) * (invCubeDist (z t) 2 - invCubeDist (z t) 1)
    ring
  | 1 =>
    have hgrad := (hsol.hasDerivAt_deriv ht 1).unique hg1
    rw [hgrad, sub_eq_add_neg, ← smul_neg, neg_sub, map_add, mul_add,
      mul_sq_complexAreaCLM_smul_sub, mul_sq_complexAreaCLM_smul_sub, h12, h10]
    change _ = m 1 * posAreaDet m (z t) * (invCubeDist (z t) 0 - invCubeDist (z t) 2)
    ring
  | 2 =>
    have hgrad := (hsol.hasDerivAt_deriv ht 2).unique hg2
    rw [hgrad, sub_eq_add_neg, ← smul_neg, neg_sub, map_add, mul_add,
      mul_sq_complexAreaCLM_smul_sub, mul_sq_complexAreaCLM_smul_sub, h20, h21]
    change _ = m 2 * posAreaDet m (z t) * (invCubeDist (z t) 1 - invCubeDist (z t) 0)
    ring

/-- Body-0 area ODE $\dot S_0 = m_0 \Delta_1 (\rho_2 - \rho_1)$ at any $t \in I$ with
`linearMomentum m (z t) = 0`. -/
theorem hasDerivAt_wintnerBodyArea_zero {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m z I) {t : ℝ} (ht : t ∈ I) (hP : linearMomentum m (z t) = 0) :
    HasDerivAt (fun s ↦ wintnerBodyArea m z s 0)
      (m 0 * posAreaDet m (z t) * (invCubeDist (z t) 2 - invCubeDist (z t) 1)) t := by
  simpa using hasDerivAt_wintnerBodyArea hsol ht hP 0

/-- Body-1 area ODE $\dot S_1 = m_1 \Delta_1 (\rho_0 - \rho_2)$ at any $t \in I$ with
`linearMomentum m (z t) = 0`. -/
theorem hasDerivAt_wintnerBodyArea_one {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m z I) {t : ℝ} (ht : t ∈ I) (hP : linearMomentum m (z t) = 0) :
    HasDerivAt (fun s ↦ wintnerBodyArea m z s 1)
      (m 1 * posAreaDet m (z t) * (invCubeDist (z t) 0 - invCubeDist (z t) 2)) t := by
  simpa using hasDerivAt_wintnerBodyArea hsol ht hP 1

/-- Body-2 area ODE $\dot S_2 = m_2 \Delta_1 (\rho_1 - \rho_0)$ at any $t \in I$ with
`linearMomentum m (z t) = 0`. -/
theorem hasDerivAt_wintnerBodyArea_two {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m z I) {t : ℝ} (ht : t ∈ I) (hP : linearMomentum m (z t) = 0) :
    HasDerivAt (fun s ↦ wintnerBodyArea m z s 2)
      (m 2 * posAreaDet m (z t) * (invCubeDist (z t) 1 - invCubeDist (z t) 0)) t := by
  simpa using hasDerivAt_wintnerBodyArea hsol ht hP 2

end BodyAreas

/-! ### $\theta$-rigidity sum, integral identity, and $\theta$-rigidity predicates -/

section ThetaRigidity

/-- The $\theta$-weighted inverse-cubed-distance difference
$S_\theta(z) = \theta_0(\rho_2 - \rho_1) + \theta_1(\rho_0 - \rho_2) + \theta_2(\rho_1 - \rho_0)$.
-/
noncomputable def thetaRigiditySum (θ : Fin 3 → ℝ) (z : Fin 3 → ℂ) : ℝ :=
  θ 0 * (invCubeDist z 2 - invCubeDist z 1) +
    θ 1 * (invCubeDist z 0 - invCubeDist z 2) +
    θ 2 * (invCubeDist z 1 - invCubeDist z 0)

lemma thetaRigiditySum_def (θ : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    thetaRigiditySum θ z =
      θ 0 * (invCubeDist z 2 - invCubeDist z 1) +
        θ 1 * (invCubeDist z 0 - invCubeDist z 2) +
        θ 2 * (invCubeDist z 1 - invCubeDist z 0) := by rfl

@[simp, grind =]
lemma thetaRigiditySum_apply (θ : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    thetaRigiditySum θ z =
      θ 0 * (invCubeDist z 2 - invCubeDist z 1) +
        θ 1 * (invCubeDist z 0 - invCubeDist z 2) +
        θ 2 * (invCubeDist z 1 - invCubeDist z 0) := by rfl

lemma thetaRigiditySum_zero (z : Fin 3 → ℂ) : thetaRigiditySum 0 z = 0 := by
  simp

lemma invCubeDist_add_const (z : Fin 3 → ℂ) (c : ℂ) :
    invCubeDist (fun k ↦ z k + c) = invCubeDist z := by
  ext k
  fin_cases k <;> simp [invCubeDist_apply_zero, invCubeDist_apply_one, invCubeDist_apply_two]

/-- Translation invariance of `thetaRigiditySum` under shifting all positions by a common vector
$c \in \mathbb{C}$. -/
theorem thetaRigiditySum_add_const (θ : Fin 3 → ℝ) (z : Fin 3 → ℂ) (c : ℂ) :
    thetaRigiditySum θ (fun k ↦ z k + c) = thetaRigiditySum θ z := by
  rw [thetaRigiditySum_def, invCubeDist_add_const, thetaRigiditySum_def]

/-- Periodicity of $t \mapsto S_\theta(z(t))$ when $z$ is $\tau$-periodic. -/
theorem thetaRigiditySum_periodic (θ : Fin 3 → ℝ) {z : ℝ → Fin 3 → ℂ} {τ : ℝ}
    (hz : Function.Periodic z τ) :
    Function.Periodic (fun t ↦ thetaRigiditySum θ (z t)) τ := fun t ↦ by
  dsimp only
  rw [hz t]

/-- Continuity of $t \mapsto S_\theta(z(t))$ on $I$ along any Newtonian three-body solution on $I$.
-/
theorem continuousOn_thetaRigiditySum_of_isNewtonianSolutionOn (θ : Fin 3 → ℝ) {m : Fin 3 → ℝ}
    {z : ℝ → Fin 3 → ℂ} {I : Set ℝ} (hsol : IsNewtonianSolutionOn m z I) :
    ContinuousOn (fun s ↦ thetaRigiditySum θ (z s)) I := by
  have hc (k : Fin 3) := continuousOn_invCubeDist_of_isNewtonianSolutionOn hsol k
  exact ((((continuousOn_const.mul ((hc 2).sub (hc 1))).add
    (continuousOn_const.mul ((hc 0).sub (hc 2)))).add
    (continuousOn_const.mul ((hc 1).sub (hc 0))))).congr fun s _ ↦
      (thetaRigiditySum_def θ (z s)).symm

/-- Fundamental differential identity $\frac{d}{dt} \sum_{k=0}^2 \frac{\theta_k S_k(t)}{m_k} =
\Delta_1(t) S_\theta(z(t))$ along a Newtonian three-body solution when all masses are nonzero and
`linearMomentum m (z t) = 0`. -/
theorem hasDerivAt_sum_theta_div_mass_mul_wintnerBodyArea (θ : Fin 3 → ℝ) {m : Fin 3 → ℝ}
    (hm : ∀ k, m k ≠ 0) {z : ℝ → Fin 3 → ℂ} {I : Set ℝ} (hsol : IsNewtonianSolutionOn m z I)
    {t : ℝ} (ht : t ∈ I) (hP : linearMomentum m (z t) = 0) :
    HasDerivAt (fun s ↦ ∑ k : Fin 3, (θ k / m k) * wintnerBodyArea m z s k)
      (posAreaDet m (z t) * thetaRigiditySum θ (z t)) t := by
  have hterm : ∀ k : Fin 3,
      HasDerivAt (fun s ↦ (θ k / m k) * wintnerBodyArea m z s k)
        (θ k * posAreaDet m (z t) *
          (![invCubeDist (z t) 2 - invCubeDist (z t) 1,
             invCubeDist (z t) 0 - invCubeDist (z t) 2,
             invCubeDist (z t) 1 - invCubeDist (z t) 0] k)) t := fun k ↦ by
    refine ((hasDerivAt_wintnerBodyArea hsol ht hP k).const_mul (θ k / m k)).congr_deriv ?_
    have hmk : m k ≠ 0 := hm k
    field_simp [hmk]
  refine (HasDerivAt.fun_sum fun k _ ↦ hterm k).congr_deriv ?_
  rw [Fin.sum_univ_three, thetaRigiditySum_def]
  change θ 0 * posAreaDet m (z t) * (invCubeDist (z t) 2 - invCubeDist (z t) 1) +
      θ 1 * posAreaDet m (z t) * (invCubeDist (z t) 0 - invCubeDist (z t) 2) +
      θ 2 * posAreaDet m (z t) * (invCubeDist (z t) 1 - invCubeDist (z t) 0) =
    posAreaDet m (z t) * _
  ring

/-- A trajectory $z : \mathbb{R} \to \mathrm{Fin}\, 3 \to \mathbb{C}$ is **$\theta$-rigid with
respect to $\theta \in \mathbb{R}^3$** if $\theta \ne 0$, $S_\theta(z(t)) \ge 0$ for all
$t \in \mathbb{R}$, and $S_\theta(z(t_0)) > 0$ for at least one $t_0 \in \mathbb{R}$. -/
def IsThetaRigidWith (θ : Fin 3 → ℝ) (z : ℝ → Fin 3 → ℂ) : Prop :=
  θ ≠ 0 ∧ (∀ t : ℝ, 0 ≤ thetaRigiditySum θ (z t)) ∧ (∃ t₀ : ℝ, 0 < thetaRigiditySum θ (z t₀))

lemma isThetaRigidWith_def (θ : Fin 3 → ℝ) (z : ℝ → Fin 3 → ℂ) :
    IsThetaRigidWith θ z =
      (θ ≠ 0 ∧ (∀ t : ℝ, 0 ≤ thetaRigiditySum θ (z t)) ∧
        (∃ t₀ : ℝ, 0 < thetaRigiditySum θ (z t₀))) := by rfl

@[simp, grind =]
lemma isThetaRigidWith_iff {θ : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ} :
    IsThetaRigidWith θ z ↔
      θ ≠ 0 ∧ (∀ t : ℝ, 0 ≤ thetaRigiditySum θ (z t)) ∧
        (∃ t₀ : ℝ, 0 < thetaRigiditySum θ (z t₀)) := by rfl

/-- Characterization of `IsThetaRigidWith` omitting the redundant condition $\theta \ne 0$, which
follows automatically from strict positivity of `thetaRigiditySum` at some $t_0$. -/
theorem isThetaRigidWith_iff_of_exists_pos {θ : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ} :
    IsThetaRigidWith θ z ↔
      (∀ t : ℝ, 0 ≤ thetaRigiditySum θ (z t)) ∧ (∃ t₀ : ℝ, 0 < thetaRigiditySum θ (z t₀)) := by
  rw [isThetaRigidWith_iff]
  refine ⟨fun ⟨_, hle, hpos⟩ ↦ ⟨hle, hpos⟩, fun ⟨hle, t₀, ht₀⟩ ↦ ⟨fun h0 ↦ ?_, hle, t₀, ht₀⟩⟩
  rw [h0, thetaRigiditySum_zero] at ht₀
  exact lt_irrefl 0 ht₀

/-- Translation invariance of `IsThetaRigidWith` under shifting all trajectories by a common vector
$c \in \mathbb{C}$. -/
theorem isThetaRigidWith_add_const_iff (θ : Fin 3 → ℝ) (z : ℝ → Fin 3 → ℂ) (c : ℂ) :
    IsThetaRigidWith θ (fun t k ↦ z t k + c) ↔ IsThetaRigidWith θ z := by
  simp only [isThetaRigidWith_iff, thetaRigiditySum_add_const]

/-- A trajectory $z : \mathbb{R} \to \mathrm{Fin}\, 3 \to \mathbb{C}$ is **$\theta$-rigid** if it
is `IsThetaRigidWith θ z` for some $\theta : \mathrm{Fin}\, 3 \to \mathbb{R}$. -/
def IsThetaRigid (z : ℝ → Fin 3 → ℂ) : Prop :=
  ∃ θ : Fin 3 → ℝ, IsThetaRigidWith θ z

lemma isThetaRigid_def (z : ℝ → Fin 3 → ℂ) :
    IsThetaRigid z = ∃ θ : Fin 3 → ℝ, IsThetaRigidWith θ z := by rfl

@[simp, grind =]
lemma isThetaRigid_iff {z : ℝ → Fin 3 → ℂ} :
    IsThetaRigid z ↔ ∃ θ : Fin 3 → ℝ, IsThetaRigidWith θ z := by rfl

/-- Translation invariance of `IsThetaRigid` under shifting all trajectories by a common vector
$c \in \mathbb{C}$. -/
theorem isThetaRigid_add_const_iff (z : ℝ → Fin 3 → ℂ) (c : ℂ) :
    IsThetaRigid (fun t k ↦ z t k + c) ↔ IsThetaRigid z := by
  simp only [isThetaRigid_iff, isThetaRigidWith_add_const_iff]

/-- Rigidity criterion from inverse-cubed-distance comparison: if $\rho_0(t) < \rho_1(t)$ for all
$t \in \mathbb{R}$, then $z$ is $\theta$-rigid with weight vector `![0, 0, 1]`. -/
theorem isThetaRigidWith_unitTwo_of_invCubeDist_lt {z : ℝ → Fin 3 → ℂ}
    (hlt : ∀ t : ℝ, invCubeDist (z t) 0 < invCubeDist (z t) 1) :
    IsThetaRigidWith ![0, 0, 1] z := by
  refine isThetaRigidWith_iff_of_exists_pos.mpr ⟨fun t ↦ ?_, ⟨0, ?_⟩⟩
  · rw [thetaRigiditySum_def]
    change 0 ≤ 0 * _ + 0 * _ + 1 * (invCubeDist (z t) 1 - invCubeDist (z t) 0)
    linarith [hlt t]
  · rw [thetaRigiditySum_def]
    change 0 < 0 * _ + 0 * _ + 1 * (invCubeDist (z 0) 1 - invCubeDist (z 0) 0)
    linarith [hlt 0]

/-- Rigidity criterion from mutual-distance comparison: if $z_0(t) \ne z_2(t)$ and
$\|z_0(t) - z_2(t)\| < \|z_2(t) - z_1(t)\|$ for all $t \in \mathbb{R}$, then $z$ is $\theta$-rigid
with weight vector `![0, 0, 1]`. -/
theorem isThetaRigidWith_unitTwo_of_dist_lt {z : ℝ → Fin 3 → ℂ}
    (hne : ∀ t : ℝ, z t 0 ≠ z t 2) (hlt : ∀ t : ℝ, ‖z t 0 - z t 2‖ < ‖z t 2 - z t 1‖) :
    IsThetaRigidWith ![0, 0, 1] z := by
  refine isThetaRigidWith_unitTwo_of_invCubeDist_lt fun t ↦ ?_
  rw [invCubeDist_apply_zero, invCubeDist_apply_one]
  have hpos : 0 < ‖z t 0 - z t 2‖ := norm_sub_pos_iff.mpr (hne t)
  have hpow : ‖z t 0 - z t 2‖ ^ 3 < ‖z t 2 - z t 1‖ ^ 3 :=
    pow_lt_pow_left₀ (hlt t) hpos.le (by decide)
  exact one_div_lt_one_div_of_lt (pow_pos hpos 3) hpow

end ThetaRigidity

/-! ### Existence of syzygies for $\theta$-rigid periodic solutions -/

section PeriodicSyzygy

private lemma isSyzygy_add_const_iff (q : Fin 3 → ℂ) (c : ℂ) :
    IsSyzygy (fun k ↦ q k + c) ↔ IsSyzygy q := by
  rw [isSyzygy_iff, isSyzygy_iff,
    collinear_iff_of_mem (Set.mem_range_self (0 : Fin 3)),
    collinear_iff_of_mem (Set.mem_range_self (0 : Fin 3))]
  refine exists_congr fun v ↦ ⟨fun h p ⟨k, hk⟩ ↦ ?_, fun h p ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨r, hr⟩ := h (q k + c) ⟨k, rfl⟩
    refine ⟨r, ?_⟩
    rw [← hk, vadd_eq_add]
    rw [vadd_eq_add] at hr
    linear_combination hr
  · obtain ⟨r, hr⟩ := h (q k) ⟨k, rfl⟩
    refine ⟨r, ?_⟩
    rw [← hk, vadd_eq_add]
    rw [vadd_eq_add] at hr
    linear_combination hr

private lemma isNewtonianSolutionOn_add_const {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ}
    (hsol : IsNewtonianSolutionOn m z Set.univ) (c : ℂ) :
    IsNewtonianSolutionOn m (fun t k ↦ z t k + c) Set.univ := by
  rw [isNewtonianSolutionOn_iff]
  intro t ht
  refine ⟨(isCollisionFree_add_const_iff c).mpr (hsol.isCollisionFree ht), fun k ↦ ?_⟩
  refine ⟨(hsol.differentiableAt ht k).add_const c, ?_⟩
  rw [newtonianGrad_add_const]
  refine (hsol.hasDerivAt_deriv ht k).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  exact deriv_add_const c

/-- Every $\theta$-rigid $\tau$-periodic Newtonian three-body solution on $\mathbb{R}$ with
nonzero masses, nonzero total mass, and period $\tau > 0$ encounters a syzygy at some time
$t_0 \in [0, \tau)$. -/
theorem exists_mem_Ico_isSyzygy_of_periodic_of_isThetaRigid {m : Fin 3 → ℝ} (hm : ∀ k, m k ≠ 0)
    (hM : totalMass m ≠ 0) {z : ℝ → Fin 3 → ℂ} {τ : ℝ} (hτ : 0 < τ) (hper : Function.Periodic z τ)
    (hsol : IsNewtonianSolutionOn m z Set.univ) (hrigid : IsThetaRigid z) :
    ∃ t₀ ∈ Set.Ico 0 τ, IsSyzygy (z t₀) := by
  let c : ℂ := -barycenter m (z 0)
  let z' : ℝ → Fin 3 → ℂ := fun t k ↦ z t k + c
  have hper' : Function.Periodic z' τ := fun t ↦ funext fun k ↦ by
    dsimp only [z']
    rw [congr_fun (hper t) k]
  have hsol' : IsNewtonianSolutionOn m z' Set.univ := isNewtonianSolutionOn_add_const hsol c
  have hP0 : linearMomentum m (z' 0) = 0 := by
    rw [linearMomentum_def]
    simpa only [z', c, ← sub_eq_add_neg] using sum_smul_sub_barycenter hM (z 0)
  have hPd0 : linearMomentum m (fun k ↦ deriv (fun u ↦ z' u k) 0) = 0 := by
    have heq := linearMomentum_pos_eq_of_isNewtonianSolutionOn Set.ordConnected_univ hsol'
      (Set.mem_univ τ) (Set.mem_univ 0)
    rw [hper'.eq, hP0, sub_zero, zero_add] at heq
    exact (smul_eq_zero.mp heq.symm).resolve_left hτ.ne'
  have hP' : ∀ t : ℝ, linearMomentum m (z' t) = 0 := fun t ↦
    linearMomentum_pos_eq_zero_of_isNewtonianSolutionOn Set.ordConnected_univ hsol'
      (Set.mem_univ t) (Set.mem_univ 0) hP0 hPd0
  have hrigid' : IsThetaRigid z' := (isThetaRigid_add_const_iff z c).mpr hrigid
  obtain ⟨θ, _, hle_all, t₁, ht₁⟩ := isThetaRigid_iff.mp hrigid'
  by_contra hnosyz
  push Not at hnosyz
  have hnosyz' : ∀ t ∈ Set.Icc 0 τ, ¬ IsSyzygy (z' t) := fun t ht ↦ by
    dsimp only [z']
    rw [isSyzygy_add_const_iff]
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · rw [hper.eq]
      exact hnosyz 0 ⟨le_rfl, hτ⟩
    · exact hnosyz t ⟨ht.1, hlt⟩
  have hdet_ne : ∀ t ∈ Set.Icc 0 τ, posAreaDet m (z' t) ≠ 0 := fun t ht ↦
    ((posAreaDet_eq_zero_iff_isSyzygy hm hM (hP' t)).not).mpr (hnosyz' t ht)
  have hcont_det : ContinuousOn (fun s ↦ posAreaDet m (z' s)) (Set.Icc 0 τ) :=
    (continuousOn_posAreaDet_of_isNewtonianSolutionOn hsol').mono (Set.subset_univ _)
  have hsign : ∃ σ : ℝ, ∀ t ∈ Set.Icc 0 τ, 0 < σ * posAreaDet m (z' t) := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 τ := ⟨le_rfl, hτ.le⟩
    rcases lt_or_gt_of_ne (hdet_ne 0 h0_mem) with h0_neg | h0_pos
    · refine ⟨-1, fun t ht ↦ ?_⟩
      have ht_neg : posAreaDet m (z' t) < 0 := by
        by_contra hge
        push Not at hge
        have hpos_t : 0 < posAreaDet m (z' t) := lt_of_le_of_ne hge (hdet_ne t ht).symm
        obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht.1
          (hcont_det.mono (Set.Icc_subset_Icc_right ht.2)) ⟨h0_neg.le, hpos_t.le⟩
        exact hdet_ne s ⟨hs.1, hs.2.trans ht.2⟩ hs0
      linarith
    · refine ⟨1, fun t ht ↦ ?_⟩
      have ht_pos : 0 < posAreaDet m (z' t) := by
        by_contra hle
        push Not at hle
        have hneg_t : posAreaDet m (z' t) < 0 := lt_of_le_of_ne hle (hdet_ne t ht)
        obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.1
          (hcont_det.mono (Set.Icc_subset_Icc_right ht.2)) ⟨hneg_t.le, h0_pos.le⟩
        exact hdet_ne s ⟨hs.1, hs.2.trans ht.2⟩ hs0
      linarith
  obtain ⟨σ, hσ⟩ := hsign
  let t₁' : ℝ := t₁ - ⌊t₁ / τ⌋ * τ
  have ht₁'_Ico : t₁' ∈ Set.Ico 0 τ :=
    ⟨Int.sub_floor_div_mul_nonneg t₁ hτ, Int.sub_floor_div_mul_lt t₁ hτ⟩
  have ht₁'_Icc : t₁' ∈ Set.Icc 0 τ := ⟨ht₁'_Ico.1, ht₁'_Ico.2.le⟩
  have ht₁'_pos : 0 < thetaRigiditySum θ (z' t₁') := by
    dsimp only [t₁']
    rwa [(thetaRigiditySum_periodic θ hper').sub_int_mul_eq ⌊t₁ / τ⌋]
  let g : ℝ → ℝ := fun s ↦ σ * ∑ k : Fin 3, (θ k / m k) * wintnerBodyArea m z' s k
  let f : ℝ → ℝ := fun s ↦ σ * (posAreaDet m (z' s) * thetaRigiditySum θ (z' s))
  have hf_cont : ContinuousOn f (Set.uIcc 0 τ) :=
    (continuousOn_const.mul ((continuousOn_posAreaDet_of_isNewtonianSolutionOn hsol').mul
      (continuousOn_thetaRigiditySum_of_isNewtonianSolutionOn θ hsol'))).mono (Set.subset_univ _)
  have hint_eq : ∫ s in (0 : ℝ)..τ, f s = g τ - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hasDerivAt_sum_theta_div_mass_mul_wintnerBodyArea θ hm hsol'
        (Set.mem_univ s) (hP' s)).const_mul σ)
      hf_cont.intervalIntegrable
  have hg_per : g τ = g 0 := by
    dsimp only [g]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(wintnerBodyArea_periodic m hper' k).eq]
  have hint_zero : ∫ s in (0 : ℝ)..τ, f s = 0 := by
    rw [hint_eq, hg_per, sub_self]
  have hf_cont_Icc : ContinuousOn f (Set.Icc 0 τ) := by
    rwa [← Set.uIcc_of_le hτ.le]
  have hint_pos : 0 < ∫ s in (0 : ℝ)..τ, f s :=
    intervalIntegral.integral_pos hτ hf_cont_Icc
      (fun s hs ↦ by
        dsimp only [f]
        rw [← mul_assoc]
        exact mul_nonneg (hσ s ⟨hs.1.le, hs.2⟩).le (hle_all s))
      ⟨t₁', ht₁'_Icc, by
        dsimp only [f]
        rw [← mul_assoc]
        exact mul_pos (hσ t₁' ht₁'_Icc) ht₁'_pos⟩
  exact (hint_zero ▸ hint_pos).false

/-- Every $\theta$-rigid $\tau$-periodic Newtonian three-body solution on $\mathbb{R}$ with
nonzero masses, nonzero total mass, and period $\tau > 0$ encounters a syzygy at some time
$t_0 \in \mathbb{R}$. -/
theorem exists_isSyzygy_of_periodic_of_isThetaRigid {m : Fin 3 → ℝ} (hm : ∀ k, m k ≠ 0)
    (hM : totalMass m ≠ 0) {z : ℝ → Fin 3 → ℂ} {τ : ℝ} (hτ : 0 < τ) (hper : Function.Periodic z τ)
    (hsol : IsNewtonianSolutionOn m z Set.univ) (hrigid : IsThetaRigid z) :
    ∃ t₀ : ℝ, IsSyzygy (z t₀) :=
  let ⟨t₀, _, ht₀⟩ := exists_mem_Ico_isSyzygy_of_periodic_of_isThetaRigid hm hM hτ hper hsol hrigid
  ⟨t₀, ht₀⟩

end PeriodicSyzygy

end Papers.arxiv_2211_02512
