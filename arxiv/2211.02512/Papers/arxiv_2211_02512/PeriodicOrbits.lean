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

public import Papers.arxiv_2211_02512.PeriodicRigidity

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Euler Collinear and Lagrange Equilateral Periodic Orbit Witnesses

Explicit periodic orbit solutions of the planar Newtonian three-body problem illustrating the
$\theta$-rigidity and syzygy theory in Section 3 of Alexei Tsygvintsev's *On some collinear
configurations in the planar three-body problem* (`arxiv29sep.tex`).

## Main declarations

- `Papers.arxiv_2211_02512.eulerCollinearOrbit`,
  `Papers.arxiv_2211_02512.eulerCollinearOrbit_def`,
  `Papers.arxiv_2211_02512.eulerCollinearOrbit_zero`,
  `Papers.arxiv_2211_02512.eulerCollinearOrbit_one`,
  `Papers.arxiv_2211_02512.eulerCollinearOrbit_two`,
  `Papers.arxiv_2211_02512.periodic_eulerCollinearOrbit`,
  `Papers.arxiv_2211_02512.isNewtonianSolutionOn_eulerCollinearOrbit`,
  `Papers.arxiv_2211_02512.isThetaRigidWith_eulerCollinearOrbit`,
  `Papers.arxiv_2211_02512.isSyzygy_eulerCollinearOrbit`,
  `Papers.arxiv_2211_02512.periodicRigidity_euler_witness`:
  the Euler collinear rotating periodic orbit with equal masses $4/5$ and period $2\pi$, its
  $\theta$-rigidity and syzygy properties, and a joint-hypothesis non-vacuity witness for
  `exists_mem_Ico_isSyzygy_of_periodic_of_isThetaRigid`.
- `Papers.arxiv_2211_02512.lagrangeEquilateralConfig`,
  `Papers.arxiv_2211_02512.lagrangeEquilateralConfig_def`,
  `Papers.arxiv_2211_02512.lagrangeEquilateralConfig_zero`,
  `Papers.arxiv_2211_02512.lagrangeEquilateralConfig_one`,
  `Papers.arxiv_2211_02512.lagrangeEquilateralConfig_two`,
  `Papers.arxiv_2211_02512.lagrangeEquilateralOrbit`,
  `Papers.arxiv_2211_02512.lagrangeEquilateralOrbit_def`,
  `Papers.arxiv_2211_02512.lagrangeEquilateralOrbit_apply`,
  `Papers.arxiv_2211_02512.periodic_lagrangeEquilateralOrbit`,
  `Papers.arxiv_2211_02512.isNewtonianSolutionOn_lagrangeEquilateralOrbit`,
  `Papers.arxiv_2211_02512.not_isThetaRigid_lagrangeEquilateralOrbit`,
  `Papers.arxiv_2211_02512.deriv_lagrangeEquilateralOrbit`,
  `Papers.arxiv_2211_02512.linearMomentum_lagrangeEquilateralOrbit`,
  `Papers.arxiv_2211_02512.linearMomentum_deriv_lagrangeEquilateralOrbit`,
  `Papers.arxiv_2211_02512.newtonianEnergy_lagrangeEquilateralOrbit`,
  `Papers.arxiv_2211_02512.angularMomentumComplex_lagrangeEquilateralOrbit`,
  `Papers.arxiv_2211_02512.posAreaDet_lagrangeEquilateralOrbit`,
  `Papers.arxiv_2211_02512.posAreaDet_deriv_lagrangeEquilateralOrbit`,
  `Papers.arxiv_2211_02512.not_isSyzygy_lagrangeEquilateralOrbit`:
  the Lagrange equilateral rotating periodic orbit with equal masses $\sqrt{3}$ and period $2\pi$,
  its conserved invariants ($P = 0$, $H = -3\sqrt{3}/2$, $J_{\mathbb{C}} = 3\sqrt{3}$,
  $\Delta_1 = \Delta_2 = 3\sqrt{3}/2$), failure of $\theta$-rigidity, and absence of syzygies.

## Source correspondence

From `arxiv29sep.tex`, Section 3
(lines 488–490, `Thm \ref{Theorem2}`):
- Euler collinear periodic orbit witness: `eulerCollinearOrbit`,
  `isNewtonianSolutionOn_eulerCollinearOrbit`, `isThetaRigidWith_eulerCollinearOrbit`,
  `isSyzygy_eulerCollinearOrbit`, `periodicRigidity_euler_witness`.
- Lagrange equilateral periodic orbit counterexample to $\theta$-rigidity and syzygies:
  `lagrangeEquilateralConfig`, `lagrangeEquilateralOrbit`,
  `isNewtonianSolutionOn_lagrangeEquilateralOrbit`, `not_isThetaRigid_lagrangeEquilateralOrbit`,
  `not_isSyzygy_lagrangeEquilateralOrbit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_02512

open Dynamics PaperLib.Dynamics

/-! ### Euler collinear and Lagrange equilateral periodic orbit witnesses -/

section Witnesses

private lemma hasDerivAt_cexp_I_mul (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) (Complex.I * (1 : ℂ)) t :=
    ((hasDerivAt_id t).ofReal_comp).const_mul Complex.I
  simpa only [mul_one, mul_comm (Complex.exp _)] using hlin.cexp

private lemma norm_cexp_I_mul (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I t

private lemma periodic_cexp_I_mul :
    Function.Periodic (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) (2 * Real.pi) :=
  fun t ↦ by
    push_cast
    rw [mul_add, Complex.exp_add,
      show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I, mul_one]

/-- Euler collinear rotating three-body periodic orbit
$t \mapsto ![0, -e^{it}, e^{it}]$ with equal masses $4 / 5$ and period $2\pi$. -/
noncomputable def eulerCollinearOrbit (t : ℝ) : Fin 3 → ℂ :=
  ![0, -Complex.exp (Complex.I * (t : ℂ)), Complex.exp (Complex.I * (t : ℂ))]

lemma eulerCollinearOrbit_def (t : ℝ) :
    eulerCollinearOrbit t =
      ![0, -Complex.exp (Complex.I * (t : ℂ)), Complex.exp (Complex.I * (t : ℂ))] := by rfl

@[simp, grind =]
lemma eulerCollinearOrbit_zero (t : ℝ) : eulerCollinearOrbit t 0 = 0 := by rfl

@[simp, grind =]
lemma eulerCollinearOrbit_one (t : ℝ) :
    eulerCollinearOrbit t 1 = -Complex.exp (Complex.I * (t : ℂ)) := by rfl

@[simp, grind =]
lemma eulerCollinearOrbit_two (t : ℝ) :
    eulerCollinearOrbit t 2 = Complex.exp (Complex.I * (t : ℂ)) := by rfl

/-- Periodicity of `eulerCollinearOrbit` with period $2\pi$. -/
theorem periodic_eulerCollinearOrbit : Function.Periodic eulerCollinearOrbit (2 * Real.pi) :=
  fun t ↦ by
    have h := periodic_cexp_I_mul t
    dsimp only at h
    ext k
    match k with
    | 0 => rfl
    | 1 => rw [eulerCollinearOrbit_one, eulerCollinearOrbit_one, h]
    | 2 => rw [eulerCollinearOrbit_two, eulerCollinearOrbit_two, h]

/-- `eulerCollinearOrbit` is a global Newtonian three-body solution on $\mathbb{R}$ for equal
masses $m_k = 4 / 5$. -/
theorem isNewtonianSolutionOn_eulerCollinearOrbit :
    IsNewtonianSolutionOn (fun _ : Fin 3 ↦ (4 / 5 : ℝ)) eulerCollinearOrbit Set.univ := by
  refine isNewtonianSolutionOn_iff.mpr fun t _ ↦ ?_
  have hne21 : eulerCollinearOrbit t 2 ≠ eulerCollinearOrbit t 1 := fun h ↦ by
    have hsum : Complex.exp (Complex.I * (t : ℂ)) * 2 = 0 := by
      have h0 : eulerCollinearOrbit t 2 - eulerCollinearOrbit t 1 = 0 := sub_eq_zero.mpr h
      simp only [eulerCollinearOrbit_two, eulerCollinearOrbit_one, sub_neg_eq_add] at h0
      linear_combination h0
    rcases mul_eq_zero.mp hsum with hexp | h2
    · exact Complex.exp_ne_zero _ hexp
    · norm_num at h2
  have hne10 : eulerCollinearOrbit t 1 ≠ eulerCollinearOrbit t 0 := by
    rw [eulerCollinearOrbit_one, eulerCollinearOrbit_zero, ne_eq, neg_eq_zero]
    exact Complex.exp_ne_zero _
  have hne20 : eulerCollinearOrbit t 2 ≠ eulerCollinearOrbit t 0 := by
    rw [eulerCollinearOrbit_two, eulerCollinearOrbit_zero]
    exact Complex.exp_ne_zero _
  have hcf : IsCollisionFree (eulerCollinearOrbit t) := isCollisionFree_iff.mpr fun a b hab ↦ by
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact hne10.symm
    · exact hne20.symm
    · exact hne10
    · exact absurd rfl hab
    · exact hne21.symm
    · exact hne20
    · exact hne21
    · exact absurd rfl hab
  have hd0 : ∀ s : ℝ, HasDerivAt (fun u ↦ eulerCollinearOrbit u 0) 0 s :=
    fun s ↦ hasDerivAt_const s (0 : ℂ)
  have hd1 : ∀ s : ℝ, HasDerivAt (fun u ↦ eulerCollinearOrbit u 1)
      (-(Complex.I * Complex.exp (Complex.I * (s : ℂ)))) s :=
    fun s ↦ (hasDerivAt_cexp_I_mul s).neg
  have hd2 : ∀ s : ℝ, HasDerivAt (fun u ↦ eulerCollinearOrbit u 2)
      (Complex.I * Complex.exp (Complex.I * (s : ℂ))) s :=
    hasDerivAt_cexp_I_mul
  have hn21 : ‖eulerCollinearOrbit t 2 - eulerCollinearOrbit t 1‖ = 2 := by
    rw [eulerCollinearOrbit_two, eulerCollinearOrbit_one, sub_neg_eq_add, ← two_smul ℝ,
      norm_smul, Real.norm_of_nonneg zero_le_two, norm_cexp_I_mul, mul_one]
  have hn02 : ‖eulerCollinearOrbit t 0 - eulerCollinearOrbit t 2‖ = 1 := by
    rw [eulerCollinearOrbit_zero, eulerCollinearOrbit_two, zero_sub, norm_neg, norm_cexp_I_mul]
  have hn10 : ‖eulerCollinearOrbit t 1 - eulerCollinearOrbit t 0‖ = 1 := by
    rw [eulerCollinearOrbit_one, eulerCollinearOrbit_zero, sub_zero, norm_neg, norm_cexp_I_mul]
  refine ⟨hcf, fun k ↦ ?_⟩
  match k with
  | 0 =>
    refine ⟨(hd0 t).differentiableAt, ?_⟩
    have hdd : HasDerivAt (fun s ↦ deriv (fun u ↦ eulerCollinearOrbit u 0) s) 0 t := by
      have hev : (fun s : ℝ ↦ deriv (fun u ↦ eulerCollinearOrbit u 0) s) = 0 :=
        funext fun s ↦ (hd0 s).deriv
      rw [hev]
      exact hasDerivAt_const t (0 : ℂ)
    refine hdd.congr_deriv ?_
    rw [newtonianGrad_apply, show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide,
      Finset.sum_pair (by decide), norm_sub_rev (eulerCollinearOrbit t 0) (eulerCollinearOrbit t 1),
      hn10, hn02]
    simp only [eulerCollinearOrbit_zero, eulerCollinearOrbit_one, eulerCollinearOrbit_two,
      Complex.real_smul]
    push_cast
    ring
  | 1 =>
    refine ⟨(hd1 t).differentiableAt, ?_⟩
    have hdd : HasDerivAt (fun s ↦ deriv (fun u ↦ eulerCollinearOrbit u 1) s)
        (Complex.exp (Complex.I * (t : ℂ))) t := by
      have hev : (fun s : ℝ ↦ deriv (fun u ↦ eulerCollinearOrbit u 1) s) =
          fun s : ℝ ↦ -(Complex.I * Complex.exp (Complex.I * (s : ℂ))) :=
        funext fun s ↦ (hd1 s).deriv
      rw [hev]
      have h' := ((hasDerivAt_cexp_I_mul t).const_mul Complex.I).neg
      refine h'.congr_deriv ?_
      calc -(Complex.I * (Complex.I * Complex.exp (Complex.I * (t : ℂ))))
          = -((Complex.I * Complex.I) * Complex.exp (Complex.I * (t : ℂ))) := by ring
        _ = Complex.exp (Complex.I * (t : ℂ)) := by rw [Complex.I_mul_I]; ring
    refine hdd.congr_deriv ?_
    rw [newtonianGrad_apply, show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide,
      Finset.sum_pair (by decide), hn10,
      norm_sub_rev (eulerCollinearOrbit t 1) (eulerCollinearOrbit t 2), hn21]
    simp only [eulerCollinearOrbit_zero, eulerCollinearOrbit_one, eulerCollinearOrbit_two,
      Complex.real_smul]
    push_cast
    ring
  | 2 =>
    refine ⟨(hd2 t).differentiableAt, ?_⟩
    have hdd : HasDerivAt (fun s ↦ deriv (fun u ↦ eulerCollinearOrbit u 2) s)
        (-Complex.exp (Complex.I * (t : ℂ))) t := by
      have hev : (fun s : ℝ ↦ deriv (fun u ↦ eulerCollinearOrbit u 2) s) =
          fun s : ℝ ↦ Complex.I * Complex.exp (Complex.I * (s : ℂ)) :=
        funext fun s ↦ (hd2 s).deriv
      rw [hev]
      have h' := (hasDerivAt_cexp_I_mul t).const_mul Complex.I
      refine h'.congr_deriv ?_
      calc Complex.I * (Complex.I * Complex.exp (Complex.I * (t : ℂ)))
          = (Complex.I * Complex.I) * Complex.exp (Complex.I * (t : ℂ)) := by ring
        _ = -Complex.exp (Complex.I * (t : ℂ)) := by rw [Complex.I_mul_I]; ring
    refine hdd.congr_deriv ?_
    rw [newtonianGrad_apply, show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide,
      Finset.sum_pair (by decide), norm_sub_rev (eulerCollinearOrbit t 2) (eulerCollinearOrbit t 0),
      hn02, hn21]
    simp only [eulerCollinearOrbit_zero, eulerCollinearOrbit_one, eulerCollinearOrbit_two,
      Complex.real_smul]
    push_cast
    ring

/-- `eulerCollinearOrbit` satisfies the strict distance rigidity inequality
$\|z_0(t) - z_2(t)\| = 1 < 2 = \|z_2(t) - z_1(t)\|$ ($1 / 8 < 1$ for inverse-cubed distances) and
hence `IsThetaRigidWith ![0, 0, 1]`. -/
theorem isThetaRigidWith_eulerCollinearOrbit : IsThetaRigidWith ![0, 0, 1] eulerCollinearOrbit := by
  refine isThetaRigidWith_unitTwo_of_dist_lt (fun t ↦ ?_) (fun t ↦ ?_)
  · rw [eulerCollinearOrbit_zero, eulerCollinearOrbit_two]
    exact (Complex.exp_ne_zero _).symm
  · have hn02 : ‖eulerCollinearOrbit t 0 - eulerCollinearOrbit t 2‖ = 1 := by
      rw [eulerCollinearOrbit_zero, eulerCollinearOrbit_two, zero_sub, norm_neg, norm_cexp_I_mul]
    have hn21 : ‖eulerCollinearOrbit t 2 - eulerCollinearOrbit t 1‖ = 2 := by
      rw [eulerCollinearOrbit_two, eulerCollinearOrbit_one, sub_neg_eq_add, ← two_smul ℝ,
        norm_smul, Real.norm_of_nonneg zero_le_two, norm_cexp_I_mul, mul_one]
    rw [hn02, hn21]
    norm_num

/-- Every configuration along `eulerCollinearOrbit` is a syzygy. -/
theorem isSyzygy_eulerCollinearOrbit (t : ℝ) : IsSyzygy (eulerCollinearOrbit t) := by
  rw [isSyzygy_iff, collinear_iff_of_mem (Set.mem_range_self (0 : Fin 3))]
  refine ⟨Complex.exp (Complex.I * (t : ℂ)), fun p ⟨k, hk⟩ ↦ hk ▸ ?_⟩
  fin_cases k
  · exact ⟨0, by simp⟩
  · exact ⟨-1, by simp⟩
  · exact ⟨1, by simp⟩

/-- Joint-hypothesis non-vacuity witness for the periodic rigidity theorem: `eulerCollinearOrbit`
with equal masses $4/5$ and period $2\pi$ satisfies all hypotheses of
`exists_mem_Ico_isSyzygy_of_periodic_of_isThetaRigid` and attains a syzygy on $[0, 2\pi)$. -/
theorem periodicRigidity_euler_witness :
    let m : Fin 3 → ℝ := fun _ ↦ (4 / 5 : ℝ)
    (∀ k, m k ≠ 0) ∧ totalMass m ≠ 0 ∧ (0 : ℝ) < 2 * Real.pi ∧
      Function.Periodic eulerCollinearOrbit (2 * Real.pi) ∧
      IsNewtonianSolutionOn m eulerCollinearOrbit Set.univ ∧
      IsThetaRigid eulerCollinearOrbit ∧
      ∃ t₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), IsSyzygy (eulerCollinearOrbit t₀) := by
  dsimp only
  refine ⟨fun _ ↦ by norm_num, ?_, by positivity, periodic_eulerCollinearOrbit,
    isNewtonianSolutionOn_eulerCollinearOrbit,
    isThetaRigid_iff.mpr ⟨![0, 0, 1], isThetaRigidWith_eulerCollinearOrbit⟩,
    ⟨0, ⟨le_rfl, by positivity⟩, isSyzygy_eulerCollinearOrbit 0⟩⟩
  rw [totalMass_def, Fin.sum_univ_three]
  norm_num

/-- Base equilateral triangle configuration $(1, -1/2 + i\sqrt{3}/2, -1/2 - i\sqrt{3}/2)$ in
$\mathbb{C}$. -/
noncomputable def lagrangeEquilateralConfig : Fin 3 → ℂ :=
  ![1, -1 / 2 + (Real.sqrt 3 / 2 : ℝ) * Complex.I, -1 / 2 - (Real.sqrt 3 / 2 : ℝ) * Complex.I]

lemma lagrangeEquilateralConfig_def :
    lagrangeEquilateralConfig =
      ![1, -1 / 2 + (Real.sqrt 3 / 2 : ℝ) * Complex.I,
        -1 / 2 - (Real.sqrt 3 / 2 : ℝ) * Complex.I] := by rfl

@[simp, grind =]
lemma lagrangeEquilateralConfig_zero : lagrangeEquilateralConfig 0 = 1 := by rfl

@[simp, grind =]
lemma lagrangeEquilateralConfig_one :
    lagrangeEquilateralConfig 1 = -1 / 2 + (Real.sqrt 3 / 2 : ℝ) * Complex.I := by rfl

@[simp, grind =]
lemma lagrangeEquilateralConfig_two :
    lagrangeEquilateralConfig 2 = -1 / 2 - (Real.sqrt 3 / 2 : ℝ) * Complex.I := by rfl

/-- Lagrange equilateral rotating periodic orbit
$t \mapsto (e^{it} \zeta_k)_{k \in \mathrm{Fin}\, 3}$ with equal masses $\sqrt{3}$ and period
$2\pi$. -/
noncomputable def lagrangeEquilateralOrbit (t : ℝ) (k : Fin 3) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ)) * lagrangeEquilateralConfig k

lemma lagrangeEquilateralOrbit_def (t : ℝ) (k : Fin 3) :
    lagrangeEquilateralOrbit t k =
      Complex.exp (Complex.I * (t : ℂ)) * lagrangeEquilateralConfig k := by rfl

@[simp, grind =]
lemma lagrangeEquilateralOrbit_apply (t : ℝ) (k : Fin 3) :
    lagrangeEquilateralOrbit t k =
      Complex.exp (Complex.I * (t : ℂ)) * lagrangeEquilateralConfig k := by rfl

private lemma lagrangeEquilateralConfig_norm_sub (j k : Fin 3) (hjk : j ≠ k) :
    ‖lagrangeEquilateralConfig j - lagrangeEquilateralConfig k‖ = Real.sqrt 3 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm_eq : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = 3 → ‖z‖ = Real.sqrt 3 := fun z hz ↦ by
    rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq, hz]
  fin_cases j <;> fin_cases k <;>
    first
    | exact absurd rfl hjk
    | exact hnorm_eq _ (by simp [-Real.sq_sqrt]; ring_nf; norm_num [hsq])

private lemma lagrangeEquilateralOrbit_norm_sub (t : ℝ) {j k : Fin 3} (hjk : j ≠ k) :
    ‖lagrangeEquilateralOrbit t j - lagrangeEquilateralOrbit t k‖ = Real.sqrt 3 := by
  rw [lagrangeEquilateralOrbit_apply, lagrangeEquilateralOrbit_apply, ← mul_sub, norm_mul,
    norm_cexp_I_mul, one_mul, lagrangeEquilateralConfig_norm_sub j k hjk]

/-- Periodicity of `lagrangeEquilateralOrbit` with period $2\pi$. -/
theorem periodic_lagrangeEquilateralOrbit :
    Function.Periodic lagrangeEquilateralOrbit (2 * Real.pi) := fun t ↦ by
  have h := periodic_cexp_I_mul t
  dsimp only at h
  ext k
  rw [lagrangeEquilateralOrbit_apply, lagrangeEquilateralOrbit_apply, h]

private lemma lagrangeEquilateralConfig_sum_eq_zero :
    lagrangeEquilateralConfig 0 + lagrangeEquilateralConfig 1 +
      lagrangeEquilateralConfig 2 = 0 := by
  rw [lagrangeEquilateralConfig_zero, lagrangeEquilateralConfig_one,
    lagrangeEquilateralConfig_two]
  ring

/-- `lagrangeEquilateralOrbit` is a global Newtonian three-body solution on $\mathbb{R}$ for
equal masses $m_k = \sqrt{3}$. -/
theorem isNewtonianSolutionOn_lagrangeEquilateralOrbit :
    IsNewtonianSolutionOn (fun _ : Fin 3 ↦ Real.sqrt 3) lagrangeEquilateralOrbit Set.univ := by
  refine isNewtonianSolutionOn_iff.mpr fun t _ ↦ ?_
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := hsqrt_pos.ne'
  have hcf : IsCollisionFree (lagrangeEquilateralOrbit t) :=
    isCollisionFree_iff.mpr fun a b hab ↦ fun heq ↦ by
      have h0 : ‖lagrangeEquilateralOrbit t a - lagrangeEquilateralOrbit t b‖ = 0 := by
        rw [heq, sub_self, norm_zero]
      rw [lagrangeEquilateralOrbit_norm_sub t hab] at h0
      exact hsqrt_ne h0
  have hd : ∀ (k : Fin 3) (s : ℝ), HasDerivAt (fun u ↦ lagrangeEquilateralOrbit u k)
      ((Complex.I * Complex.exp (Complex.I * (s : ℂ))) * lagrangeEquilateralConfig k) s :=
    fun k s ↦ (hasDerivAt_cexp_I_mul s).mul_const (lagrangeEquilateralConfig k)
  have hpow3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [Real.sq_sqrt (by norm_num)]
  refine ⟨hcf, fun k ↦ ⟨(hd k t).differentiableAt, ?_⟩⟩
  have hdd : HasDerivAt (fun s ↦ deriv (fun u ↦ lagrangeEquilateralOrbit u k) s)
      (-lagrangeEquilateralOrbit t k) t := by
    have hev : (fun s : ℝ ↦ deriv (fun u ↦ lagrangeEquilateralOrbit u k) s) =
        fun s : ℝ ↦ (Complex.I * Complex.exp (Complex.I * (s : ℂ))) *
          lagrangeEquilateralConfig k :=
      funext fun s ↦ (hd k s).deriv
    rw [hev]
    have h' := ((hasDerivAt_cexp_I_mul t).const_mul Complex.I).mul_const
      (lagrangeEquilateralConfig k)
    refine h'.congr_deriv ?_
    rw [lagrangeEquilateralOrbit_apply]
    calc (Complex.I * (Complex.I * Complex.exp (Complex.I * (t : ℂ)))) *
          lagrangeEquilateralConfig k
        = (Complex.I * Complex.I) * Complex.exp (Complex.I * (t : ℂ)) *
            lagrangeEquilateralConfig k := by ring
      _ = -(Complex.exp (Complex.I * (t : ℂ)) * lagrangeEquilateralConfig k) := by
          rw [Complex.I_mul_I]; ring
  refine hdd.congr_deriv ?_
  rw [newtonianGrad_apply]
  have hcoeff : ∀ j ∈ Finset.univ.erase k,
      Real.sqrt 3 / ‖lagrangeEquilateralOrbit t k - lagrangeEquilateralOrbit t j‖ ^ 3 =
        (1 / 3 : ℝ) := fun j hj ↦ by
    rw [lagrangeEquilateralOrbit_norm_sub t (Finset.ne_of_mem_erase hj).symm, hpow3]
    field_simp [hsqrt_ne]
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [hcoeff j hj], ← Finset.smul_sum,
    ← zero_add (∑ j ∈ Finset.univ.erase k,
      (lagrangeEquilateralOrbit t j - lagrangeEquilateralOrbit t k)),
    ← sub_self (lagrangeEquilateralOrbit t k),
    Finset.add_sum_erase _ (fun j ↦ lagrangeEquilateralOrbit t j - lagrangeEquilateralOrbit t k)
      (Finset.mem_univ k),
    Finset.sum_sub_distrib, Fin.sum_univ_three]
  simp only [lagrangeEquilateralOrbit_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    Complex.real_smul]
  rw [← mul_add, ← mul_add, lagrangeEquilateralConfig_sum_eq_zero, mul_zero, zero_sub]
  push_cast
  ring

/-- `lagrangeEquilateralOrbit` is **not** $\theta$-rigid for any weight vector $\theta$, since all
three mutual distances remain equal to $\sqrt{3}$ for all $t \in \mathbb{R}$. -/
theorem not_isThetaRigid_lagrangeEquilateralOrbit : ¬ IsThetaRigid lagrangeEquilateralOrbit := by
  rw [isThetaRigid_iff]
  rintro ⟨θ, hrig⟩
  obtain ⟨_, _, t₀, ht₀⟩ := isThetaRigidWith_iff.mp hrig
  have h01 : invCubeDist (lagrangeEquilateralOrbit t₀) 0 =
      invCubeDist (lagrangeEquilateralOrbit t₀) 1 := by
    rw [invCubeDist_apply_zero, invCubeDist_apply_one,
      lagrangeEquilateralOrbit_norm_sub t₀ (by decide),
      lagrangeEquilateralOrbit_norm_sub t₀ (by decide)]
  have h12 : invCubeDist (lagrangeEquilateralOrbit t₀) 1 =
      invCubeDist (lagrangeEquilateralOrbit t₀) 2 := by
    rw [invCubeDist_apply_one, invCubeDist_apply_two,
      lagrangeEquilateralOrbit_norm_sub t₀ (by decide),
      lagrangeEquilateralOrbit_norm_sub t₀ (by decide)]
  rw [thetaRigiditySum_def, h01, h12] at ht₀
  simp at ht₀

private lemma complexAreaCLM_lagrangeEquilateralConfig :
    complexAreaCLM (lagrangeEquilateralConfig 0) (lagrangeEquilateralConfig 1) =
      Real.sqrt 3 / 2 := by
  simp [complexAreaCLM_apply]

/-- Zero linear momentum $\sum_k m_k z_k(t) = 0$ along `lagrangeEquilateralOrbit` with equal
masses $m_k = \sqrt{3}$. -/
theorem linearMomentum_lagrangeEquilateralOrbit (t : ℝ) :
    linearMomentum (fun _ ↦ Real.sqrt 3) (lagrangeEquilateralOrbit t) = 0 := by
  rw [linearMomentum_def, Fin.sum_univ_three]
  simp only [lagrangeEquilateralOrbit_apply, ← smul_add, ← mul_add,
    lagrangeEquilateralConfig_sum_eq_zero, mul_zero, smul_zero]

/-- Derivative formula $\dot z_k(t) = i z_k(t)$ along `lagrangeEquilateralOrbit`. -/
theorem deriv_lagrangeEquilateralOrbit (t : ℝ) (k : Fin 3) :
    deriv (fun u ↦ lagrangeEquilateralOrbit u k) t =
      Complex.I * lagrangeEquilateralOrbit t k := by
  have hd : HasDerivAt (fun u ↦ lagrangeEquilateralOrbit u k)
      ((Complex.I * Complex.exp (Complex.I * (t : ℂ))) * lagrangeEquilateralConfig k) t :=
    (hasDerivAt_cexp_I_mul t).mul_const (lagrangeEquilateralConfig k)
  rw [hd.deriv, mul_assoc, lagrangeEquilateralOrbit_apply]

/-- Zero velocity linear momentum $\sum_k m_k \dot z_k(t) = 0$ along `lagrangeEquilateralOrbit`
with equal masses $m_k = \sqrt{3}$. -/
theorem linearMomentum_deriv_lagrangeEquilateralOrbit (t : ℝ) :
    linearMomentum (fun _ ↦ Real.sqrt 3)
      (fun k ↦ deriv (fun u ↦ lagrangeEquilateralOrbit u k) t) = 0 := by
  rw [linearMomentum_def, Fin.sum_univ_three]
  simp_rw [deriv_lagrangeEquilateralOrbit, lagrangeEquilateralOrbit_apply]
  rw [← smul_add, ← smul_add, ← mul_add, ← mul_add, ← mul_add, ← mul_add,
    lagrangeEquilateralConfig_sum_eq_zero, mul_zero, mul_zero, smul_zero]

private lemma norm_lagrangeEquilateralOrbit (t : ℝ) (k : Fin 3) :
    ‖lagrangeEquilateralOrbit t k‖ = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm_c : ‖lagrangeEquilateralConfig k‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq]
    fin_cases k <;> simp [-Real.sq_sqrt] <;> ring_nf <;> norm_num [hsq]
  rw [lagrangeEquilateralOrbit_apply, norm_mul, norm_cexp_I_mul, one_mul, hnorm_c]

/-- Constant negative energy $H = -\frac{3\sqrt{3}}{2}$ along `lagrangeEquilateralOrbit` with equal
masses $m_k = \sqrt{3}$. -/
theorem newtonianEnergy_lagrangeEquilateralOrbit (t : ℝ) :
    newtonianEnergy (fun _ ↦ Real.sqrt 3) (lagrangeEquilateralOrbit t)
      (fun k ↦ deriv (fun u ↦ lagrangeEquilateralOrbit u k) t) = -(3 * Real.sqrt 3 / 2) := by
  have hkin : massNormSq (fun _ ↦ Real.sqrt 3)
      (fun k ↦ deriv (fun u ↦ lagrangeEquilateralOrbit u k) t) = 3 * Real.sqrt 3 := by
    rw [massNormSq_eq_sum]
    have hterm : ∀ k : Fin 3,
        Real.sqrt 3 * ‖deriv (fun u ↦ lagrangeEquilateralOrbit u k) t‖ ^ 2 = Real.sqrt 3 :=
      fun k ↦ by
        rw [deriv_lagrangeEquilateralOrbit, norm_mul, Complex.norm_I, one_mul,
          norm_lagrangeEquilateralOrbit t k, one_pow, mul_one]
    simp only [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  have hpot : newtonianPotential (fun _ ↦ Real.sqrt 3) (lagrangeEquilateralOrbit t) =
      3 * Real.sqrt 3 := by
    rw [newtonianPotential_def,
      show Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 < p.2) = {(0, 1), (0, 2), (1, 2)} by
        decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      lagrangeEquilateralOrbit_norm_sub t (by decide),
      lagrangeEquilateralOrbit_norm_sub t (by decide),
      lagrangeEquilateralOrbit_norm_sub t (by decide)]
    have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs]
    ring
  rw [newtonianEnergy_def, hkin, hpot]
  ring

/-- Constant nonzero planar angular momentum $J_{\mathbb{C}} = 3\sqrt{3}$ along
`lagrangeEquilateralOrbit` with equal masses $m_k = \sqrt{3}$. -/
theorem angularMomentumComplex_lagrangeEquilateralOrbit (t : ℝ) :
    angularMomentumComplex (fun _ ↦ Real.sqrt 3) (lagrangeEquilateralOrbit t)
      (fun k ↦ deriv (fun u ↦ lagrangeEquilateralOrbit u k) t) = 3 * Real.sqrt 3 := by
  rw [angularMomentumComplex_apply]
  have hterm : ∀ k : Fin 3,
      Real.sqrt 3 * complexAreaCLM (lagrangeEquilateralOrbit t k)
        (deriv (fun u ↦ lagrangeEquilateralOrbit u k) t) = Real.sqrt 3 := fun k ↦ by
    have hsq : (lagrangeEquilateralOrbit t k).re ^ 2 + (lagrangeEquilateralOrbit t k).im ^ 2 =
        1 := by
      have hnsq : Complex.normSq (lagrangeEquilateralOrbit t k) = 1 := by
        rw [← Complex.sq_norm, norm_lagrangeEquilateralOrbit t k, one_pow]
      rwa [Complex.normSq_apply, ← sq, ← sq] at hnsq
    rw [deriv_lagrangeEquilateralOrbit, complexAreaCLM_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, zero_add]
    rw [← sq, mul_neg, sub_neg_eq_add, ← sq, hsq, mul_one]
  simp only [complexAreaCLM_apply] at hterm
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

/-- Constant positive Wintner–Conley position area determinant $\Delta_1 = 3\sqrt{3}/2$ along
`lagrangeEquilateralOrbit` with equal masses $m_k = \sqrt{3}$. -/
theorem posAreaDet_lagrangeEquilateralOrbit (t : ℝ) :
    posAreaDet (fun _ ↦ Real.sqrt 3) (lagrangeEquilateralOrbit t) = 3 * (Real.sqrt 3 / 2) := by
  rw [posAreaDet_eq_complexAreaCLM]
  set u : ℂ := Complex.exp (Complex.I * (t : ℂ))
  have hu : u.re ^ 2 + u.im ^ 2 = 1 := by
    have hsq : Complex.normSq u = 1 := by rw [← Complex.sq_norm, norm_cexp_I_mul, one_pow]
    rwa [Complex.normSq_apply, ← sq, ← sq] at hsq
  have harea : complexAreaCLM (lagrangeEquilateralOrbit t 0) (lagrangeEquilateralOrbit t 1) =
      complexAreaCLM (lagrangeEquilateralConfig 0) (lagrangeEquilateralConfig 1) := by
    simp only [lagrangeEquilateralOrbit_apply, complexAreaCLM_apply, Complex.mul_re,
      Complex.mul_im]
    linear_combination
      ((lagrangeEquilateralConfig 0).re * (lagrangeEquilateralConfig 1).im -
        (lagrangeEquilateralConfig 0).im * (lagrangeEquilateralConfig 1).re) * hu
  rw [harea, complexAreaCLM_lagrangeEquilateralConfig, Real.mul_self_sqrt (by norm_num)]

/-- Constant positive Wintner–Conley velocity area determinant $\Delta_2 = 3\sqrt{3}/2$ along
`lagrangeEquilateralOrbit` with equal masses $m_k = \sqrt{3}$. -/
theorem posAreaDet_deriv_lagrangeEquilateralOrbit (t : ℝ) :
    posAreaDet (fun _ ↦ Real.sqrt 3)
      (fun k ↦ deriv (fun u ↦ lagrangeEquilateralOrbit u k) t) = 3 * (Real.sqrt 3 / 2) := by
  have harea : ∀ a b : ℂ, complexAreaCLM (Complex.I * a) (Complex.I * b) =
      complexAreaCLM a b := fun a b ↦ by
    simp only [complexAreaCLM_apply, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, zero_add]
    ring
  rw [posAreaDet_eq_complexAreaCLM, deriv_lagrangeEquilateralOrbit,
    deriv_lagrangeEquilateralOrbit, harea,
    ← posAreaDet_eq_complexAreaCLM (fun _ ↦ Real.sqrt 3) (lagrangeEquilateralOrbit t),
    posAreaDet_lagrangeEquilateralOrbit]

/-- `lagrangeEquilateralOrbit` never encounters a syzygy at any time $t \in \mathbb{R}$. -/
theorem not_isSyzygy_lagrangeEquilateralOrbit (t : ℝ) :
    ¬ IsSyzygy (lagrangeEquilateralOrbit t) := by
  let m : Fin 3 → ℝ := fun _ ↦ Real.sqrt 3
  have hm : ∀ k, m k ≠ 0 := fun _ ↦ (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hM : totalMass m ≠ 0 := by
    rw [totalMass_def, Fin.sum_univ_three]
    positivity
  rw [← posAreaDet_eq_zero_iff_isSyzygy hm hM (linearMomentum_lagrangeEquilateralOrbit t),
    posAreaDet_lagrangeEquilateralOrbit]
  positivity

end Witnesses

end Papers.arxiv_2211_02512
